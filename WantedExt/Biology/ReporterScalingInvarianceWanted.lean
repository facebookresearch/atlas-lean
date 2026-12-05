/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Scaling invariance of the mRNA–protein reporter mean model

The reporter mean model (Finkenstädt et al. 2008, Eq. 1): mRNA abundance `M` and protein
abundance `P` with non-negative transcription function `τ`, translation rate `α > 0` and
degradation rates `δm, δp > 0` satisfy `M' = τ - δm * M` and `P' = α * M - δp * P`.

If only `M̃ = sM * M` and `P̃ = sP * P` are observed for unknown scales `sM, sP > 0`, the
rescaled pair solves the same system with `τ̃ = sM * τ`, `α̃ = (sP / sM) * α` and unchanged
`δm, δp`: the degradation rates are invariant under the rescaling, while `τ` and `α` are
determined only up to the measurement scales.

The source's Itô diffusion model (Eq. 2) and Euler-transition likelihood (Eq. 4) motivate
identifying the scales from the noise and are recorded here as context only; the stated
result is the scaling invariance of the mean model.

## References

* B. Finkenstädt, E. A. Heron, M. Komorowski, K. Edwards, S. Tang, C. V. Harper,
  J. R. E. Davis, M. R. H. White, A. J. Millar and D. A. Rand, "Reconstruction of
  transcriptional dynamics from gene reporter data using differential equations",
  Bioinformatics (2008), Section 2, Eqs. (1)–(5), https://doi.org/10.1093/bioinformatics/btn562.
-/

@[expose] public section

namespace WantedExt.Biology.ReporterScalingInvarianceWanted

/-- The reporter mean model (Eq. 1): `M` and `P` are the mRNA and protein abundances,
`τ` the non-negative transcription function, `α > 0` the translation rate and `δm, δp > 0`
the degradation rates, with `M' = τ - δm * M` and `P' = α * M - δp * P` everywhere. -/
def IsReporterSolution (τ M P : ℝ → ℝ) (α δm δp : ℝ) : Prop :=
  (∀ t, 0 ≤ τ t) ∧ 0 < α ∧ 0 < δm ∧ 0 < δp ∧
    ∀ t, HasDerivAt M (τ t - δm * M t) t ∧ HasDerivAt P (α * M t - δp * P t) t

/-- **Scaling invariance of the reporter mean model** (Finkenstädt et al. 2008, Section 2).
If `(M, P)` solves the mean model with transcription `τ`, translation rate `α` and
degradation rates `δm, δp`, then for scales `sM, sP > 0` the observed pair
`(sM * M, sP * P)` solves the same system with transcription `sM * τ`, translation rate
`(sP / sM) * α` and unchanged degradation rates `δm, δp`.

Source: B. Finkenstädt et al., "Reconstruction of transcriptional dynamics from gene
reporter data using differential equations", Bioinformatics (2008), Section 2, Eq. (1),
https://doi.org/10.1093/bioinformatics/btn562. -/
public theorem_wanted rescaled_isReporterSolution
    (τ M P : ℝ → ℝ) (α δm δp sM sP : ℝ)
    (h : IsReporterSolution τ M P α δm δp)
    (hsM : 0 < sM) (hsP : 0 < sP) :
    IsReporterSolution (fun t => sM * τ t) (fun t => sM * M t) (fun t => sP * P t)
      ((sP / sM) * α) δm δp

end WantedExt.Biology.ReporterScalingInvarianceWanted
