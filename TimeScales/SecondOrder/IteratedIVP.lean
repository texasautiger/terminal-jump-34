module

public import TimeScales.SecondOrder.SecondOrder
public import TimeScales.Systems.Matrix.Systems
public import TimeScales.Taylor

/-! # The uniqueness part of Bohner and Peterson, Theorem 3.4
The second derivative uses the time scale of the first derivative.
The original Chapter 3 predicate remains available for compatibility.
-/

@[expose] public section

open Matrix Set Filter Topology
namespace TimeScale.SecondOrder

/-- The scalar solution predicate with iterated-domain derivatives (Definitions 1.27, 3.3). -/
def IsIteratedSolution (T : TimeScale) (p q f y : ℝ → ℂ) : Prop :=
  T.IsCrdDelta2 y ∧ ∀ t ∈ T.kappaN 2,
    T.iterDeltaDeriv 2 y t + p t * T.deltaDeriv y t + q t * y t = f t

variable {T : TimeScale} {p q f y z : ℝ → ℂ}

/-- Compatibility on the points covered by the original Chapter 3 equation. -/
theorem IsIteratedSolution.toIsSolution (hy : IsIteratedSolution T p q f y) :
    IsSolution T p q f y := by
  refine ⟨⟨hy.1.1.1, ?_⟩, ?_⟩
  · intro t ht
    have hk : t ∈ T.kappaN 1 := T.kappaN_one ▸ ht.1
    have ne : (T.kappaN 1).Nonempty := ⟨t,hk⟩
    have ht' : t ∈ (T.kappaScale 1 ne).kappa := by
      rw [T.kappaScale_kappa]; exact kappa2_subset_kappaN_two ht
    exact ((T.hasDeltaDerivAt_kappaScale_iff ne hk (T.kappaN_one ▸ ht.2)).mp
      ((hy.1.2 ne).1 t ht').hasDeltaDerivAt).deltaDifferentiableAt
  · intro t ht
    simpa [L2,T.iterDeltaDeriv_two_eq_of_mem_kappa2 y ht] using
      hy.2 t (kappa2_subset_kappaN_two ht)

open TimeScale.Systems
private noncomputable def companionMatrix (p q : ℝ → ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; -q t, -p t]

private theorem companion_regressive (h : IsRegressiveEq T p q f) :
    IsMRegressive T (companionMatrix p q) := by
  have hc : T.IsRdContinuous (companionMatrix p q) := by
    apply isRdContinuous_matrix_iff.mpr
    intro i j
    fin_cases i <;> fin_cases j
    · exact T.isRdContinuous_const 0
    · exact T.isRdContinuous_const 1
    · exact h.rdContinuous_q.neg
    · exact h.rdContinuous_p.neg
  refine isMRegressive_fin_two_iff.mpr ⟨hc, rdContinuous_trace_add_mu_det hc, ?_⟩
  intro t ht
  convert h.regressive t ht using 1
  simp [companionMatrix, trace_fin_two, det_fin_two, Complex.real_smul]
  ring

/-- Complete the velocity at an omitted maximum by the second companion jump.
Only values on the first kappa set are prescribed by the scalar derivative. -/
private noncomputable def velocity (T : TimeScale) (p q f y : ℝ → ℂ) (t : ℝ) : ℂ :=
  open scoped Classical in
  if t ∈ T.kappa then T.deltaDeriv y t else
    let r := T.ρ t
    T.deltaDeriv y r + T.μ r • (f r - p r * T.deltaDeriv y r - q r * y r)

private theorem velocity_deriv (hy : IsSolution T p q f y)
    (hc : ContinuousOn (T.deltaDeriv y) T.kappa)
    {t : ℝ} (ht : t ∈ T.kappa) :
    T.HasDeltaDerivAt (velocity T p q f y)
      (f t - p t * T.deltaDeriv y t - q t * y t) t := by
  have hk : t ∈ T.kappaN 1 := T.kappaN_one ▸ ht
  have ne : (T.kappaN 1).Nonempty := ⟨t,hk⟩
  have hev : T.deltaDeriv y =ᶠ[𝓝[(T : Set ℝ)] t] velocity T p q f y := by
    rw [← T.nhdsWithin_kappaScale ne hk]
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ∈ T.kappa := T.kappaN_one ▸ hs
    simp [velocity, hs']
  by_cases hs : T.σ t ∈ T.kappa
  · have h2 : t ∈ kappa2 T := ⟨ht,hs⟩
    have h := hy
    have he := h.2 t h2
    unfold L2 at he

    have val : T.deltaDeriv (T.deltaDeriv y) t =
        f t - p t * T.deltaDeriv y t - q t * y t := by linear_combination he
    rw [← val]
    exact ((h.1.2 t h2).hasDeltaDerivAt).congr_of_eventuallyEq hev (by simp [velocity,hs])
  · have hrs : T.IsRightScattered t := ⟨ht.1,lt_of_le_of_ne (T.le_sigma t)
        (fun e ↦ hs (e ▸ ht))⟩
    apply (T.hasDeltaDerivAt_iff_of_isRightScattered hrs).mpr
    constructor
    · have hc := hc t ht
      change Tendsto _ (𝓝[T.kappa] t) _ at hc
      have hn := T.nhdsWithin_kappaScale ne hk
      rw [coe_kappaScale, kappaN_one] at hn
      rw [hn] at hc
      change Tendsto _ _ (𝓝 (velocity T p q f y t))
      rw [show velocity T p q f y t = T.deltaDeriv y t by simp [velocity,ht]]
      exact hc.congr' hev
    · simp [velocity,hs,ht,T.rho_sigma_of_isRightScattered hrs, hrs.mu_pos.ne']

private noncomputable def state (T : TimeScale) (p q f y : ℝ → ℂ) (t : ℝ) : Fin 2 → ℂ :=
  ![y t, velocity T p q f y t]

private theorem state_solves (hy : IsSolution T p q f y)
    (hc : ContinuousOn (T.deltaDeriv y) T.kappa) :
    IsVSolution T (companionMatrix p q) (fun t ↦ ![0, f t]) (state T p q f y) := by
  intro t ht
  apply hasDeltaDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [companionMatrix, state, velocity, ht, mulVec, dotProduct, Fin.sum_univ_two] using
      (hy.1.1 t ht).hasDeltaDerivAt
  · change T.HasDeltaDerivAt (velocity T p q f y) _ t
    convert velocity_deriv hy hc ht using 1
    simp [companionMatrix, state, velocity, ht]
    ring

/-- Textbook uniqueness: initial data anywhere in the first kappa set
determine the value at every point of the original time scale. -/
theorem IsSolution.eqOn_of_initial_of_continuousVelocity (h : IsRegressiveEq T p q f)
    (hy : IsSolution T p q f y) (hz : IsSolution T p q f z)
    (cy : ContinuousOn (T.deltaDeriv y) T.kappa) (cz : ContinuousOn (T.deltaDeriv z) T.kappa)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T.kappa) (h₀ : y t₀ = z t₀)
    (h₁ : T.deltaDeriv y t₀ = T.deltaDeriv z t₀) : EqOn y z (T : Set ℝ) := by
  have hg : T.IsRdContinuous (fun t ↦ (![0, f t] : Fin 2 → ℂ)) :=
    h.rdContinuous_f.comp_continuous (h := fun c : ℂ ↦ (![0,c] : Fin 2 → ℂ)) (by
      apply continuous_pi; intro i; fin_cases i
      · exact continuous_const
      · exact continuous_id)
  have hi : state T p q f y t₀ = state T p q f z t₀ := by simp [state,velocity,ht₀,h₀,h₁]
  intro t ht
  exact congrFun (IsVSolution.eq_of_eq (companion_regressive h) hg
    (state_solves hy cy) (state_solves hz cz) ht₀.1 hi t ht) 0

/-- The endpoint continuity used in the lift is a consequence of the printed solution class. -/
theorem IsIteratedSolution.continuousVelocity (hy : IsIteratedSolution T p q f y) :
    ContinuousOn (T.deltaDeriv y) T.kappa := by
  intro t ht
  have hk : t ∈ T.kappaN 1 := T.kappaN_one ▸ ht
  have ne : (T.kappaN 1).Nonempty := ⟨t,hk⟩
  simpa only [coe_kappaScale,kappaN_one] using (hy.1.2 ne).continuousOn t hk

/-- The uniqueness conclusion of Theorem 3.4 for the iterated-domain scalar operator. -/
theorem IsIteratedSolution.eqOn_of_initial (h : IsRegressiveEq T p q f)
    (hy : IsIteratedSolution T p q f y) (hz : IsIteratedSolution T p q f z)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T.kappa) (h₀ : y t₀ = z t₀)
    (h₁ : T.deltaDeriv y t₀ = T.deltaDeriv z t₀) : EqOn y z (T : Set ℝ) :=
  IsSolution.eqOn_of_initial_of_continuousVelocity h hy.toIsSolution hz.toIsSolution
    hy.continuousVelocity hz.continuousVelocity ht₀ h₀ h₁

end TimeScale.SecondOrder
