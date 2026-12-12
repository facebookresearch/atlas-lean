/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Omics.NuSVRDeconvolution
public import MathlibExt.Probability.Statistics.Resampling.RefittedCorrelation
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Monte Carlo null for the goodness of fit of a deconvolution

The goodness-of-fit score of a ν-SVR deconvolution is the signed Pearson correlation of a marker
profile with its reconstruction, and its Monte Carlo `P` value is the proportion of refitted null
scores, from profiles sampled out of the whole-transcriptome profile, that are at least as large
as the observed score. Both reuse the refitted correlations and upper tails of
`MathlibExt.Probability.Statistics.Resampling.RefittedCorrelation`.

Source: A. M. Newman et al., "Robust enumeration of cell subsets from tissue expression
profiles", Nature Methods 12 (2015), 453–457, Online Methods, "P-value estimation",
https://doi.org/10.1038/nmeth.3337.
-/

@[expose] public section

namespace Domains.Biology.Omics.DeconvolutionMonteCarloNull

open Matrix
open Domains.Biology.Omics.NuSVRDeconvolution
open MathlibExt.Probability.Statistics.RefittedCorrelation
open scoped ENNReal

/-- **Reconstruction of a marker profile from its ν-SVR fractions.** The reconstruction of a raw
marker profile `m`: `some (B *ᵥ p)` when `deconvolve B m C hG hC = some p`, and `none` when
`deconvolve` returns `none`; the ν-SVR intercept is not used. Genes index the rows of `B` and cell
types index its columns. -/
noncomputable def reconstruction? {G K : ℕ} (B : Matrix (Fin G) (Fin K) ℝ) (C : ℝ)
    (hG : 0 < G) (hC : 0 < C) (m : Fin G → ℝ) : Option (Fin G → ℝ) :=
  (deconvolve B m C hG hC).map fun p => B *ᵥ p

/-- For `G > 0` genes, cost `C > 0` and `I > 0` draws, the score of a profile `x` is
`signedPearson? x (B *ᵥ p)` when `deconvolve B x C hG hC = some p`, and `none` when
`deconvolve` returns `none` or either vector is constant. With `R` the score of `M ∘ markers`
and `d i` the score of `M ∘ draw i`, return `some (#{i | R ≤ d i} / I)`, ties counted and no
pseudocount, and `none` when `R` or some `d i` is `none`. -/
noncomputable def monteCarloPValue? {G K T I : ℕ} (B : Matrix (Fin G) (Fin K) ℝ) (C : ℝ)
    (hG : 0 < G) (hC : 0 < C) (hI : 0 < I) (M : Fin T → ℝ)
    (markers : Fin G ↪ Fin T) (draw : Fin I → Fin G → Fin T) : Option ℝ :=
  refittedUpperTail? hI (reconstruction? B C hG hC) (M ∘ markers)
    (fun i => M ∘ draw i)

/-- **Monte Carlo null procedure for deconvolution goodness of fit.** For `G > 0` marker genes,
`I > 0` null draws and ν-SVR cost `C > 0`, restrict the finite whole-transcriptome profile `M`
along the distinct marker indices `markers`. Fit every profile separately with `deconvolve` and
reconstruct with `B *ᵥ p`. The score is the signed Pearson correlation of a profile with its
reconstruction; it exists exactly when fractions are returned and both vectors are nonconstant.
Otherwise there is no score.

A supplied joint probability mass function `sampling` on the `I` arrays of `G` parent-gene indices
describes the random draws. Each selected index has uniform marginal mass `1 / T`, so expression
values are sampled from the whole parent profile, retaining gene multiplicities. The statement
leaves replacement unspecified: no independence or distinctness of the selected indices is imposed,
within or between draws. This is a specification for such supplied sampling laws, not a choice of a
replacement convention.

For the realized batch `draw` in the support of `sampling`, assume every refitted null score
exists (`hNull`). Write `d i` for these scores. If the observed score `R` exists, the reported
value is `#{i | R ≤ d i} / I`. Ties and repeated draws count,
with no pseudocount; a missing observed or null score instead gives `none`. The original work uses
`I = 500`. This specifies the procedure used to test the null that none of the signature's cell
types is present; it asserts no calibration or deterministic implication of absence.

Source: A. M. Newman et al., "Robust enumeration of cell subsets from tissue expression
profiles", Nature Methods 12 (2015), 453–457, Online Methods, "P-value estimation",
https://doi.org/10.1038/nmeth.3337. -/
theorem deconvolution_monteCarlo_null {G K T I : ℕ}
    (B : Matrix (Fin G) (Fin K) ℝ) (C : ℝ) (hG : 0 < G) (hC : 0 < C) (hI : 0 < I)
    (M : Fin T → ℝ) (markers : Fin G ↪ Fin T)
    (sampling : PMF (Fin I → Fin G → Fin T))
    (_hSampling : ∀ (i : Fin I) (g : Fin G) (a : Fin T),
      (sampling.map (fun indices => indices i g)) a = (T : ℝ≥0∞)⁻¹)
    (draw : Fin I → Fin G → Fin T) (_hDraw : draw ∈ sampling.support)
    (hNull : ∀ i, (refittedScore? (reconstruction? B C hG hC) (M ∘ draw i)).isSome = true) :
    let score := refittedScore? (reconstruction? B C hG hC)
    let m := M ∘ markers
    let d := fun i => (score (M ∘ draw i)).get (hNull i)
    (∀ x : Fin G → ℝ, (score x).isSome = true ↔
      ∃ p : Fin K → ℝ, deconvolve B x C hG hC = some p ∧
        (∃ g h, x g ≠ x h) ∧ (∃ g h, (B *ᵥ p) g ≠ (B *ᵥ p) h)) ∧
    (∀ (x : Fin G → ℝ) (p : Fin K → ℝ),
      deconvolve B x C hG hC = some p → score x = signedPearson? x (B *ᵥ p)) ∧
    (∀ indices : Fin I → Fin G → Fin T,
      monteCarloPValue? B C hG hC hI M markers indices = none ↔
        score m = none ∨ ∃ i, score (M ∘ indices i) = none) ∧
    (∀ R : ℝ, score m = some R →
      monteCarloPValue? B C hG hC hI M markers draw =
        some (((Finset.univ.filter fun i => R ≤ d i).card : ℝ) / I)) := by
  dsimp only
  refine ⟨fun x => ?_, fun x p hp => ?_, fun indices => ?_, fun R hR => ?_⟩
  · rw [refittedScore_isSome_iff]
    constructor
    · rintro ⟨y, hy, hx, hy'⟩
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hy
      exact ⟨p, hp, hx, hy'⟩
    · rintro ⟨p, hp, hx, hy'⟩
      exact ⟨B *ᵥ p, by simp [reconstruction?, hp], hx, hy'⟩
  · simp [refittedScore?, reconstruction?, hp]
  · exact completeUpperTail_eq_none_iff hI _ _
  · have hd : ∀ i, refittedScore? (reconstruction? B C hG hC) (M ∘ draw i) =
        some ((refittedScore? (reconstruction? B C hG hC) (M ∘ draw i)).get (hNull i)) :=
      fun i => (Option.some_get (hNull i)).symm
    rw [show monteCarloPValue? B C hG hC hI M markers draw =
        refittedUpperTail? hI (reconstruction? B C hG hC) (M ∘ markers)
          (fun i => M ∘ draw i) from rfl,
      refittedUpperTail_of_scores hI hR hd, rawUpperTail_eq_count]

end Domains.Biology.Omics.DeconvolutionMonteCarloNull
