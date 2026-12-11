# Second order initial data at a terminal jump on a time scale

John M. Davis · December 11, 2026

[Read the paper](paper/initial-data-terminal-jump.pdf) · [LaTeX source](paper/initial-data-terminal-jump.tex) · [Axiom audit](audit.txt)

Bohner and Peterson’s Theorem 3.4 allows initial data anywhere in the first derivative domain. The accompanying [Lean proof](TimeScales/SecondOrder/IteratedIVP.lean) takes the second derivative on the time scale of the first derivative and proves uniqueness on the whole original time scale. For the existing Chapter 3 scalar equation, continuity of the velocity on the first derivative domain already suffices. Existence for the corrected solution class remains open in this development.

[The terminal jump example](Theorem34Endpoint.lean) treats the free equation on [0,1] ∪ {2}. Two solutions in the original Chapter 3 formulation have identical data at 1 and different values at 0. The velocity of the nonzero solution is discontinuous at 1, which excludes it from the corrected solution class.

## Reproduce the verification

Use Lean 4.36.0 and run these commands from the repository root.

```sh
lake update
lake exe cache get
lake build
lake env lean Theorem34Endpoint.lean
```

The standalone package imports the proof file as `IteratedIVP`. Applying the patch to AFTS installs that same file as `TimeScales.SecondOrder.IteratedIVP`.

The final command checks the example and prints the axioms used by the audited declarations. The recorded audit reports only `propext`, `Classical.choice`, and `Quot.sound`.

## Apply the patch to AFTS

The [patch](patches/Theorem34-AFTS.patch) adds the proof module and imports it from the AFTS umbrella module. To integrate it into a separate checkout of [AFTS at revision 28a1f474](https://github.com/timescales-lean/TimeScales/tree/28a1f47482f58a00d91088b7914eacc8bb51e6c1), run the following commands in that checkout, substituting the path to your copy of the patch.

```sh
git apply --check /path/to/Theorem34-AFTS.patch
git apply /path/to/Theorem34-AFTS.patch
lake build TimeScales.SecondOrder.IteratedIVP
```

## Licenses

The Lean code and AFTS patch are licensed under [Apache-2.0](LICENSES/Apache-2.0.txt). The paper and its LaTeX source are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
