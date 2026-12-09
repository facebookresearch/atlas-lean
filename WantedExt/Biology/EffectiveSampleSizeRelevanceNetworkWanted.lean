/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import WantedExt.Biology.StatisticalGenetics.EffectiveNumbersCoincideWanted
public import MathlibExt.Probability.Statistics.MultipleTesting.BenjaminiHochberg

@[expose] public section

namespace WantedExt.Biology.EffectiveSampleSizeRelevanceNetworkWanted

open ProbabilityTheory (cdf gaussianReal)
open MathlibExt.Probability.Statistics.GaussianGraphicalModel (sampleCov)
open MathlibExt.Probability.Statistics.MultipleTesting (bhRejections)
open WantedExt.Biology.StatisticalGenetics.EffectiveNumbersCoincideWanted
  (DoublyStandardized nEff)

/-- Each unordered pair of distinct genes, represented once by its increasing order. -/
abbrev GenePair (p : ℕ) := {ij : Fin p × Fin p // ij.1 < ij.2}

/-- Two-sided Fisher-test p-value using variance `(nEff X - 3)⁻¹`. For a standardized
matrix the correlation lies in `[-1, 1]`; at either endpoint the infinite Fisher score
is represented by its limiting p-value `0`, without evaluating the real logarithm. -/
noncomputable def genePairPValue {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℝ)
    (hEff : 3 < nEff X) (ij : GenePair p) : ℝ :=
  let r := sampleCov (fun j i => X i j) ij.val.1 ij.val.2
  let v : NNReal := ⟨(nEff X - 3)⁻¹, (inv_pos.mpr (sub_pos.mpr hEff)).le⟩
  if |r| = 1 then 0 else
    let z := (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r))
    2 * (1 - cdf (gaussianReal 0 v) |z|)

/-- **Effective-sample-size-adjusted relevance network.** For a doubly standardized
expression compendium with `nEff X > 3` and `q ∈ [0, 1]`, compute Fisher transforms
`z = (1/2) log ((1+r)/(1-r))` for every unordered gene pair and their two-sided
p-values `2 (1 - F(|z|))`, where `F` is the CDF of `N(0, (nEff X - 3)⁻¹)`.
Perfect correlations use the limiting p-value zero. Apply Benjamini–Hochberg at
level `q` to the full family, then retain transcription-factor–gene edges.

The equivalence with `Fin (Fintype.card (GenePair p))` enumerates every pair exactly
once. An edge is oriented from a transcription factor to the other gene; a rejected
pair of transcription factors gives both orientations. No self-edges are reported,
and an empty pair family gives an empty network. The reference Gaussian is an
approximate calibration, not an asserted sampling law or an unconditional FDR bound.
It replaces the independent-experiment reference variance `(n - 3)⁻¹` by
`(nEff X - 3)⁻¹` to account for dependence between experiments.

Sources: E. J. Cosgrove, T. S. Gardner and E. D. Kolaczyk, "On the choice and number
of microarrays for transcriptional regulatory network inference", BMC Bioinformatics
11 (2010), 454, Eqs. (7)–(10) and algorithm step 5,
https://doi.org/10.1186/1471-2105-11-454; B. Efron, "Are a set of microarrays
independent of each other?", Annals of Applied Statistics 3(3) (2009), 922–942,
https://doi.org/10.1214/09-AOAS236. -/
public def_wanted effectiveSampleSizeAdjustedRelevanceNetwork (p n : ℕ)
    (X : Matrix (Fin p) (Fin n) ℝ) (hX : DoublyStandardized X) (hEff : 3 < nEff X)
    (TF : Finset (Fin p)) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    {E : Finset (Fin p × Fin p) //
      let e := (Fintype.equivFin (GenePair p)).symm
      let pv := fun k => genePairPValue X hEff (e k)
      ∀ i j, (i, j) ∈ E ↔ i ∈ TF ∧
        ∃ k ∈ bhRejections q pv, (e k).val = (i, j) ∨ (e k).val = (j, i)}

end WantedExt.Biology.EffectiveSampleSizeRelevanceNetworkWanted
