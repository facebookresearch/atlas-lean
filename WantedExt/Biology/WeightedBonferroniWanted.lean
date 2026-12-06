/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.MultipleTesting.Basic
public import MathlibExt.Probability.Statistics.MultipleTesting.WeightedBonferroni

/-! # Weighted Bonferroni procedure -/

@[expose] public section

namespace WantedExt.Biology.WeightedBonferroniWanted

open MeasureTheory MathlibExt.Probability.Statistics.MultipleTesting

/-- The weighted Bonferroni procedure for a finite family of measurable p-values on a
probability space controls the family-wise error rate. True-null p-values are super-uniform,
the fixed weights are nonnegative with mean one, and the level satisfies `0 < α < 1`.
Mean-one normalization implies `m > 0`. The weights do not depend on the outcome, and no
independence between p-values is required.

Reject `j` when `x j ≤ α * w j / m`. For positive weights this is equivalent to
`x j / w j ≤ α / m`. A zero weight gives threshold zero and a true-null rejection event of
probability zero. Since `IsValidPValue` specifies super-uniformity without a pointwise range,
the zero-weight rule is `x j ≤ 0`; for a nonnegative observation it is exactly `x j = 0`.
The family-wise error event is the union of true-null rejection events, whose probability is
at most `(α / m) * ∑ j ∈ H0, w j ≤ α`. Unit weights give ordinary Bonferroni.

Sources: C. R. Genovese, K. Roeder and L. Wasserman, "False discovery control with p-value
weighting", Biometrika 93 (2006), 509–524, §5, Lemma 2,
https://doi.org/10.1093/biomet/93.3.509; G. Kichaev, G. Bhatia, P.-R. Loh et al., "Leveraging
polygenic functional enrichment to improve GWAS power", American Journal of Human Genetics
104 (2019), 65–75, Material and Methods, Equations 1–3,
https://doi.org/10.1016/j.ajhg.2018.11.008. -/
public theorem_wanted weightedBonferroniRejections_spec {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (p : Fin m → Ω → ℝ)
    (hp : ∀ j, Measurable (p j)) (H0 : Finset (Fin m))
    (hnull : ∀ j ∈ H0, IsValidPValue μ (p j)) (w : Fin m → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hmean : (∑ j, w j) / m = 1)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1) :
    (∀ (x : Fin m → ℝ) (j : Fin m),
      j ∈ weightedBonferroniRejections α w x ↔ x j ≤ α * w j / m) ∧
    (∀ (x : Fin m → ℝ) (j : Fin m), 0 < w j →
      (j ∈ weightedBonferroniRejections α w x ↔ x j / w j ≤ α / m)) ∧
    (∀ (x : Fin m → ℝ) (j : Fin m), w j = 0 →
      (j ∈ weightedBonferroniRejections α w x ↔ x j ≤ 0)) ∧
    (∀ (x : Fin m → ℝ) (j : Fin m), 0 ≤ x j → w j = 0 →
      (j ∈ weightedBonferroniRejections α w x ↔ x j = 0)) ∧
    (∀ j ∈ H0, w j = 0 →
      μ {ω | j ∈ weightedBonferroniRejections α w (fun i => p i ω)} = 0) ∧
    ({ω | (weightedBonferroniRejections α w (fun i => p i ω) ∩ H0).Nonempty} =
      ⋃ j ∈ H0, {ω | p j ω ≤ α * w j / m}) ∧
    (μ (⋃ j ∈ H0, {ω | p j ω ≤ α * w j / m}) ≤
      ENNReal.ofReal (α / m * ∑ j ∈ H0, w j)) ∧
    (α / m * ∑ j ∈ H0, w j ≤ α) ∧
    (μ {ω | (weightedBonferroniRejections α w (fun i => p i ω) ∩ H0).Nonempty} ≤
      ENNReal.ofReal α) ∧
    weightedBonferroniRejections α (1 : Fin m → ℝ) = bonferroniRejections α

end WantedExt.Biology.WeightedBonferroniWanted
