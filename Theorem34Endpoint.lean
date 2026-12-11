import TimeScales.SecondOrder.IteratedIVP

/-! # Failure of uniqueness at a terminal jump

On [0,1] ∪ {2}, both zero and the function equal to t-1 on [0,1] and zero
at 2 solve the unforced free equation. Their value and delta derivative
agree at 1, but their values at 0 differ.
-/

open Set Filter Topology
namespace TimeScale.SecondOrder.TerminalJump

def scale : TimeScale :=
  ⟨Icc 0 1 ∪ {2}, isClosed_Icc.union isClosed_singleton, ⟨2, Or.inr rfl⟩⟩

private theorem mem_scale {t : ℝ} : t ∈ scale ↔ (0 ≤ t ∧ t ≤ 1) ∨ t = 2 := Iff.rfl
private theorem one_mem : (1 : ℝ) ∈ scale := Or.inl ⟨by norm_num, le_rfl⟩
private theorem two_mem : (2 : ℝ) ∈ scale := Or.inr rfl
private theorem before {t : ℝ} (ht : t ∈ scale) (h : t < 2) : t ∈ scale.kappa :=
  scale.mem_kappa_of_lt ht two_mem h

theorem sigma_one : scale.σ 1 = 2 := by
  rw [scale.sigma_eq_sInf ⟨2, two_mem, by norm_num⟩]
  have h : {s : ℝ | s ∈ scale ∧ 1 < s} = {2} := by
    ext s
    change (s ∈ scale ∧ 1 < s) ↔ s = 2
    rw [mem_scale]
    constructor
    · rintro ⟨h, hs⟩
      exact h.resolve_left fun hi ↦ hs.not_ge hi.2
    · rintro rfl; exact ⟨Or.inr rfl, by norm_num⟩
  simp [h]

private theorem two_excluded : (2 : ℝ) ∉ scale.kappa := by
  have hrs : scale.IsRightScattered 1 := ⟨one_mem, by rw [sigma_one]; norm_num⟩
  have hleft := scale.isLeftScattered_sigma_of_isRightScattered hrs
  rw [sigma_one] at hleft
  intro h
  apply h.2
  refine ⟨⟨two_mem, ?_⟩, fun hd ↦ hleft.2.ne hd.2.1⟩
  intro s hs
  rcases mem_scale.mp hs with hi | rfl
  · linarith [hi.2]
  · rfl

private theorem kappa_le {t : ℝ} (ht : t ∈ scale.kappa) : t ≤ 1 := by
  rcases mem_scale.mp ht.1 with hi | rfl
  · exact hi.2
  · exact (two_excluded ht).elim

private theorem kappa2_lt {t : ℝ} (ht : t ∈ kappa2 scale) : t < 1 := by
  refine lt_of_le_of_ne (kappa_le ht.1) ?_
  rintro rfl
  exact two_excluded (sigma_one ▸ ht.2)

private theorem sigma_lt_one {t : ℝ} (ht : t ∈ scale) (h : t < 1) : scale.σ t < 1 := by
  have ht0 : 0 ≤ t := by rcases mem_scale.mp ht with hi | rfl <;> grind
  have hmid : (t+1)/2 ∈ scale := Or.inl ⟨by linarith, by linarith⟩
  exact (scale.sigma_le_of_lt hmid (by linarith)).trans_lt (by linarith)

noncomputable def bent (t : ℝ) : ℂ := (min (t - 1) 0 : ℝ)

private theorem first_before {t : ℝ} (ht : t ∈ scale) (h : t < 1) :
    scale.HasDeltaDerivAt bent 1 t := by
  have affine : scale.HasDeltaDerivAt (fun s : ℝ ↦ (s : ℂ) - 1) 1 t := by
    simpa using scale.hasDeltaDerivAt_sub_const_pow (1 : ℂ) 1 ht
  have eqn (s : ℝ) (hs : s < 1) : (s : ℂ) - 1 = bent s := by
    simp [bent, min_eq_left (sub_nonpos.mpr hs.le)]
  apply affine.congr_of_eventuallyEq _ (eqn _ (sigma_lt_one ht h))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)]
    with s hs using eqn s hs

private theorem first_one : scale.HasDeltaDerivAt bent 0 1 := by
  have hrs : scale.IsRightScattered 1 := ⟨one_mem, by rw [sigma_one]; norm_num⟩
  apply (scale.hasDeltaDerivAt_iff_of_isRightScattered hrs).mpr
  constructor
  · apply Continuous.continuousWithinAt
    unfold bent
    fun_prop
  · simp [bent, sigma_one]

theorem bent_solution : IsSolution scale 0 0 0 bent := by
  have second {t : ℝ} (ht : t ∈ kappa2 scale) :
      scale.HasDeltaDerivAt (scale.deltaDeriv bent) 0 t := by
    have h := kappa2_lt ht
    have d (s : ℝ) (hs : s ∈ scale) (hs1 : s < 1) : (1 : ℂ) = scale.deltaDeriv bent s :=
      ((first_before hs hs1).deltaDeriv_eq (before hs (by linarith))).symm
    apply (scale.hasDeltaDerivAt_const (1 : ℂ) t).congr_of_eventuallyEq _
      (d _ (scale.sigma_mem ht.1.1) (sigma_lt_one ht.1.1 h))
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with s hs hlt
    exact d s hs hlt
  refine ⟨⟨?_, fun t ht ↦ (second ht).deltaDifferentiableAt⟩, ?_⟩
  · intro t ht
    rcases (kappa_le ht).lt_or_eq with h | rfl
    · exact (first_before ht.1 h).deltaDifferentiableAt
    · exact first_one.deltaDifferentiableAt
  · intro t ht
    simp [L2, (second ht).deltaDeriv_eq ht.1]

/-- Even for a regressive free equation, initial data at 1 fail to determine
the solution on the first kappa set. -/
theorem nonuniqueness :
    IsRegressiveEq scale 0 0 0 ∧ (1 : ℝ) ∈ scale.kappa ∧ (1 : ℝ) ∉ kappa2 scale ∧
    ∃ y z, IsSolution scale 0 0 0 y ∧ IsSolution scale 0 0 0 z ∧
      y 1 = z 1 ∧ scale.deltaDeriv y 1 = scale.deltaDeriv z 1 ∧ ¬ EqOn y z scale.kappa := by
  have hreg : IsRegressiveEq scale 0 0 0 :=
    ⟨scale.isRdContinuous_const 0, scale.isRdContinuous_const 0,
      scale.isRdContinuous_const 0, by simp⟩
  have h1 := before one_mem (by norm_num)
  have hzero : ∀ t ∈ scale.kappa, scale.deltaDeriv (fun _ ↦ (0 : ℂ)) t = 0 :=
    fun t ht ↦ (scale.hasDeltaDerivAt_const (0 : ℂ) t).deltaDeriv_eq ht
  have zero_sol : IsSolution scale 0 0 0 (fun _ ↦ 0) := by
    have hd {t : ℝ} (ht : t ∈ kappa2 scale) :=
      (scale.hasDeltaDerivAt_const (0 : ℂ) t).congr_kappa ht (fun s hs ↦ (hzero s hs).symm)
    exact ⟨⟨fun t _ ↦ (scale.hasDeltaDerivAt_const _ t).deltaDifferentiableAt,
      fun _ ht ↦ (hd ht).deltaDifferentiableAt⟩,
      fun _ ht ↦ by simp [L2, (hd ht).deltaDeriv_eq ht.1]⟩
  refine ⟨hreg, h1, fun h ↦ (kappa2_lt h).false, bent, _, bent_solution, zero_sol,
    by simp [bent], (first_one.deltaDeriv_eq h1).trans (hzero 1 h1).symm, ?_⟩
  intro heq
  have ht : (0 : ℝ) ∈ scale.kappa := before (Or.inl ⟨le_rfl, by norm_num⟩) (by norm_num)
  have := heq ht
  norm_num [bent] at this

end TimeScale.SecondOrder.TerminalJump

open Set
namespace TimeScale.SecondOrder.TerminalJump

/-- The old counterexample fails exactly the continuity condition used by the lift. -/
theorem bent_velocity_not_continuousOn :
    ¬ ContinuousOn (scale.deltaDeriv bent) scale.kappa := by
  intro hcont
  have hreg := nonuniqueness.1
  have h1 := nonuniqueness.2.1
  have hz (s : ℝ) (hs : s ∈ scale.kappa) :
      scale.deltaDeriv (fun _ ↦ (0 : ℂ)) s = 0 :=
    (scale.hasDeltaDerivAt_const (0 : ℂ) s).deltaDeriv_eq hs
  have cz : ContinuousOn (scale.deltaDeriv (fun _ ↦ (0 : ℂ))) scale.kappa :=
    continuousOn_const.congr hz
  have zero_sol : IsSolution scale 0 0 0 (fun _ ↦ 0) := by
    have hd {t : ℝ} (ht : t ∈ kappa2 scale) :=
      (scale.hasDeltaDerivAt_const (0 : ℂ) t).congr_kappa ht (fun s hs ↦ (hz s hs).symm)
    exact ⟨⟨fun t _ ↦ (scale.hasDeltaDerivAt_const _ t).deltaDifferentiableAt,
      fun _ ht ↦ (hd ht).deltaDifferentiableAt⟩, fun _ ht ↦ by simp [L2, (hd ht).deltaDeriv_eq ht.1]⟩
  have hrs : scale.IsRightScattered 1 := ⟨h1.1, by rw [sigma_one]; norm_num⟩
  have hb : scale.HasDeltaDerivAt bent 0 1 := by
    apply (scale.hasDeltaDerivAt_iff_of_isRightScattered hrs).mpr
    constructor
    · apply Continuous.continuousWithinAt
      unfold bent
      fun_prop
    · simp [bent, sigma_one]
  have eq := IsSolution.eqOn_of_initial_of_continuousVelocity hreg bent_solution zero_sol
    hcont cz h1 (by simp [bent]) ((hb.deltaDeriv_eq h1).trans (hz 1 h1).symm)
  have h := eq (show (0 : ℝ) ∈ scale from Or.inl ⟨le_rfl,by norm_num⟩)
  norm_num [bent] at h

theorem bent_not_iterated_solution : ¬ IsIteratedSolution scale 0 0 0 bent :=
  fun h ↦ bent_velocity_not_continuousOn h.continuousVelocity

#print axioms bent_not_iterated_solution
end TimeScale.SecondOrder.TerminalJump

#print axioms TimeScale.SecondOrder.IsIteratedSolution.toIsSolution
#print axioms TimeScale.SecondOrder.IsIteratedSolution.continuousVelocity
#print axioms TimeScale.SecondOrder.IsSolution.eqOn_of_initial_of_continuousVelocity
#print axioms TimeScale.SecondOrder.IsIteratedSolution.eqOn_of_initial
