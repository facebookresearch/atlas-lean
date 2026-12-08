/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.NuSVRDeconvolution
public import Mathlib.Algebra.BigOperators.Balance
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Monte Carlo null for deconvolution goodness of fit -/

@[expose] public section

namespace WantedExt.Biology.DeconvolutionMonteCarloNullWanted

open Matrix
open Domains.Biology.Omics.NuSVRDeconvolution
open scoped ENNReal

/-- The signed Pearson correlation of finite profiles `x` and `y`: with
`u = x − mean x` and `v = y − mean y`, return `some ((u ⬝ᵥ v) / √((u ⬝ᵥ u) * (v ⬝ᵥ v)))`
when both profiles are nonconstant, and `none` otherwise. -/
noncomputable def signedPearson? {G : ℕ} (x y : Fin G → ℝ) : Option ℝ := by
  classical
  exact if (∃ g h, x g ≠ x h) ∧ (∃ g h, y g ≠ y h) then
    let u := Fintype.balance x
    let v := Fintype.balance y
    some ((u ⬝ᵥ v) / Real.sqrt ((u ⬝ᵥ u) * (v ⬝ᵥ v)))
  else none

/-- The reconstruction of a raw marker profile `m`: `some (B *ᵥ p)` when
`deconv m = some p`, and `none` when `deconv` returns `none`.
Genes index the rows of `B` and cell types index its columns. -/
noncomputable def reconstruction? {G K : ℕ} (B : Matrix (Fin G) (Fin K) ℝ)
    (deconv : (Fin G → ℝ) → Option (Fin K → ℝ)) (m : Fin G → ℝ) :
    Option (Fin G → ℝ) :=
  (deconv m).map fun p => B *ᵥ p

/-- Refit `x` and return `signedPearson? x (B *ᵥ p)` when its fractions are `some p`.
Return `none` on fit failure or if the profile or reconstruction is constant. -/
noncomputable def score? {G K : ℕ} (B : Matrix (Fin G) (Fin K) ℝ)
    (deconv : (Fin G → ℝ) → Option (Fin K → ℝ)) (x : Fin G → ℝ) : Option ℝ :=
  (reconstruction? B deconv x).bind (signedPearson? x)

/-- For `I > 0`, return `some (#{i | R ≤ d i} / I)` if the observed score is `some R`
and every null score is `some (d i)`. Ties count, with no pseudocount; any missing score
gives `none`. -/
noncomputable def empiricalUpperTail? {I : ℕ} (_hI : 0 < I)
    (observed : Option ℝ) (nullScores : Fin I → Option ℝ) : Option ℝ := by
  classical
  exact observed.bind fun R =>
    if ∀ i, (nullScores i).isSome = true then
      some (((Finset.univ.filter fun i => R ≤ (nullScores i).getD 0).card : ℝ) / I)
    else none

/-- **Monte Carlo null for the goodness of fit of a deconvolution.** For `G > 0` genes,
an arbitrary fraction estimator `deconv` and `I > 0` draws, the score of a profile `x` is
`signedPearson? x (B *ᵥ p)` when `deconv x = some p`, and `none` when
`deconv` returns `none` or either vector is constant. With `R` the score of `M ∘ markers`
and `d i` the score of `M ∘ draw i`, return `some (#{i | R ≤ d i} / I)`, ties counted and no
pseudocount, and `none` when `R` or some `d i` is `none`.

The wanted data are the function `P?` on realized batches and its probability mass function.
The supplied joint law `sampling` has uniform parent-index marginals (`hSampling`), so each
expression value is sampled from the finite whole-transcriptome profile `M`, retaining its
multiplicities. The law of the reported result is exactly `sampling.map P?`, including failures.
No independence or distinctness within or between draws is required: the source leaves replacement
unspecified. Every profile is refitted separately. Marker indices are distinct; genes index the
rows of `B` and cell types its columns. Positivity and finite indexing make the means, sampling
and empirical proportion well-defined. The original work uses `I = 500`.

The relative-mode CIBERSORT instance is `deconv := fun x => deconvolve B x C hG hC`,
with `C > 0`; its intercept is not used in reconstruction.
This defines the procedure for testing the null that none of the signature's cell types is
present; it states no calibration guarantee or deterministic implication of absence.

Source: A. M. Newman et al., "Robust enumeration of cell subsets from tissue expression
profiles", Nature Methods 12 (2015), 453–457, Online Methods, "P-value estimation",
https://doi.org/10.1038/nmeth.3337. -/
def_wanted monteCarloPValue? {G K T I : ℕ}
    (B : Matrix (Fin G) (Fin K) ℝ)
    (deconv : (Fin G → ℝ) → Option (Fin K → ℝ)) (hG : 0 < G) (hI : 0 < I)
    (M : Fin T → ℝ) (markers : Fin G ↪ Fin T)
    (sampling : PMF (Fin I → Fin G → Fin T))
    (hSampling : ∀ (i : Fin I) (g : Fin G) (a : Fin T),
      (sampling.map (fun indices => indices i g)) a = (T : ℝ≥0∞)⁻¹) :
    { procedure : ((Fin I → Fin G → Fin T) → Option ℝ) × PMF (Option ℝ) //
      (∀ draw : Fin I → Fin G → Fin T,
        procedure.1 draw = empiricalUpperTail? hI (score? B deconv (M ∘ markers))
          (fun i => score? B deconv (M ∘ draw i))) ∧
      procedure.2 = sampling.map procedure.1 }

end WantedExt.Biology.DeconvolutionMonteCarloNullWanted
