/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Scaling invariance of the mRNA–protein reporter mean model

The reporter mean model (Finkenstädt et al. 2008, Eq. 1): mRNA abundance `M` and protein
abundance `P` with non-negative transcription function `τ`, translation rate `α > 0` and
degradation rates `δm, δp > 0` satisfy `M' = τ - δm * M` and `P' = α * M - δp * P`.

If only `M̃ = sM * M` and `P̃ = sP * P` are observed for unknown scales `sM, sP > 0`, the
rescaled pair solves the same system with `τ̃ = sM * τ`, `α̃ = (sP / sM) * α` and unchanged
`δm, δp`: the degradation rates are invariant under the rescaling, while `τ` and `α` cannot
be identified beyond the measurement scales.

## Main results

* `WantedExt.Biology.ReporterScalingInvarianceWanted.IsReporterSolution`: the reporter mean
  model predicate, with `M' = τ - δm * M` and `P' = α * M - δp * P` everywhere.
* `WantedExt.Biology.ReporterScalingInvarianceWanted.rescaled_isReporterSolution`: scaling
  invariance of the mean model under positive measurement scales.

## References

* B. Finkenstädt, E. A. Heron, M. Komorowski, K. Edwards, S. Tang, C. V. Harper,
  J. R. E. Davis, M. R. H. White, A. J. Millar and D. A. Rand, "Reconstruction of
  transcriptional dynamics from gene reporter data using differential equations",
  Bioinformatics 24 (2008), no. 24, 2901–2907, Section 2, Eq. (1),
  https://doi.org/10.1093/bioinformatics/btn562.
-/

@[expose] public section

namespace WantedExt.Biology.ReporterScalingInvarianceWanted

/-- The reporter mean model (Eq. 1): $M$ and $P$ are the mRNA and protein abundances, $\tau$
the non-negative transcription function, $\alpha > 0$ the translation rate and
$\delta_m, \delta_p > 0$ the degradation rates, with $M' = \tau - \delta_m M$ and
$P' = \alpha M - \delta_p P$ everywhere. -/
def IsReporterSolution (τ M P : ℝ → ℝ) (α δm δp : ℝ) : Prop :=
  (∀ t, 0 ≤ τ t) ∧ 0 < α ∧ 0 < δm ∧ 0 < δp ∧
    ∀ t, HasDerivAt M (τ t - δm * M t) t ∧ HasDerivAt P (α * M t - δp * P t) t

/-- **Scaling invariance of the reporter mean model** (Finkenstädt et al. 2008, Section 2).
If `(M, P)` solves the mean model with transcription `τ`, translation rate `α` and
degradation rates `δm, δp`, then for scales `sM, sP > 0` the observed pair
`(sM * M, sP * P)` solves the same system with transcription `sM * τ`, translation rate
`(sP / sM) * α` and unchanged degradation rates `δm, δp`.

Source: B. Finkenstädt et al., "Reconstruction of transcriptional dynamics from gene
reporter data using differential equations", Bioinformatics 24 (2008), no. 24, 2901–2907,
Section 2, Eq. (1),
https://doi.org/10.1093/bioinformatics/btn562. -/
public theorem rescaled_isReporterSolution
    (τ M P : ℝ → ℝ) (α δm δp sM sP : ℝ)
    (h : IsReporterSolution τ M P α δm δp)
    (hsM : 0 < sM) (hsP : 0 < sP) :
    IsReporterSolution (fun t => sM * τ t) (fun t => sM * M t) (fun t => sP * P t)
      ((sP / sM) * α) δm δp := by
  obtain ⟨hτ, hα, hδm, hδp, hderiv⟩ := h
  have hsM_ne : sM ≠ 0 := ne_of_gt hsM
  refine ⟨?_, ?_, hδm, hδp, ?_⟩
  · intro t
    exact mul_nonneg hsM.le (hτ t)
  · exact mul_pos (div_pos hsP hsM) hα
  · intro t
    obtain ⟨hM, hP⟩ := hderiv t
    have hM' : HasDerivAt (fun t => sM * M t) (sM * (τ t - δm * M t)) t :=
      HasDerivAt.const_mul sM hM
    have hP' : HasDerivAt (fun t => sP * P t) (sP * (α * M t - δp * P t)) t :=
      HasDerivAt.const_mul sP hP
    have eM : sM * (τ t - δm * M t) = sM * τ t - δm * (sM * M t) := by ring
    have eP : sP * (α * M t - δp * P t)
        = ((sP / sM) * α) * (sM * M t) - δp * (sP * P t) := by
      field_simp
    exact ⟨eM ▸ hM', eP ▸ hP'⟩

end WantedExt.Biology.ReporterScalingInvarianceWanted
