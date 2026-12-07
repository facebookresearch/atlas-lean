/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Inequality.DissimilarityIndex

/-!
# The dissimilarity index is a total-variation distance

Source: ATLAS roadmap, “The dissimilarity index is a total-variation distance”,
opening paragraph.
-/

public section

namespace MathlibExt.Economics.Inequality.DissimilarityIndexWanted

open Finset MathlibExt.Probability

open Classical in
/-- For nonnegative counts on finitely many areas with positive group totals, the dissimilarity
index is half the sum of absolute differences of normalized shares and the maximum absolute
mass discrepancy over all subsets. The areas where the first share strictly exceeds the second
attain the maximum. The index lies in `[0, 1]`, is zero exactly when the share functions coincide,
and is one exactly when no area contains members of both groups.

Source: ATLAS roadmap, “The dissimilarity index is a total-variation distance”, opening paragraph.
Statement adapted from `MathlibExt.Economics.Inequality.dissimilarity_eq_totalVariation` and
`MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two`. -/
theorem_wanted dissimilarity_eq_totalVariation {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hA : 0 < ∑ i, a i) (hB : 0 < ∑ i, b i) :
    let p : ι → ℝ := fun i ↦ a i / ∑ j, a j
    let q : ι → ℝ := fun i ↦ b i / ∑ j, b j
    let D := MarkovMixing.tvDist p q
    let P := univ.filter (fun i ↦ q i < p i)
    D = (∑ i, |p i - q i|) / 2 ∧
      IsGreatest (Set.range (fun E : Finset ι ↦ |(∑ i ∈ E, p i) - ∑ i ∈ E, q i|)) D ∧
      |(∑ i ∈ P, p i) - ∑ i ∈ P, q i| = D ∧ 0 ≤ D ∧ D ≤ 1 ∧
      (D = 0 ↔ p = q) ∧ (D = 1 ↔ ∀ i, a i = 0 ∨ b i = 0)

end MathlibExt.Economics.Inequality.DissimilarityIndexWanted
