/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesAtLeastCoprimePairsCountAsymp

open Finset MetaMathlibExt

namespace MathlibExtTest.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesAtLeastCoprimePairsCountAsymp

#print axioms at_least_coprime_pairs_count_asymp

/-- For pairs, the only index pair `i < j` is `(0, 1)`. -/
private lemma edges_two :
    (univ.filter fun e : Fin 2 × Fin 2 => e.1 < e.2) = {((0 : Fin 2), (1 : Fin 2))} := by
  decide

/-- A pair has one coprime pair exactly when its two entries are coprime. -/
private lemma coprimePairCount_two (n : Fin 2 → ℕ) :
    coprimePairCount n = if Nat.Coprime (n 0) (n 1) then 1 else 0 := by
  unfold coprimePairCount
  rw [edges_two, filter_singleton]
  split_ifs <;> rfl

/-- Case `r = 1`, `k = 2`: the pairs in `{1, …, N}²` with at least one coprime pair are the
coprime pairs, and their number is `A N² + O(N log N)`, where `A` is the coprimality density of
the single-edge graph. -/
example : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    |((Fintype.piFinset (fun _ : Fin 2 => Icc 1 N)).filter
        fun n => Nat.Coprime (n 0) (n 1)).card -
      coprimalityDensity ({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)) * (N : ℝ) ^ 2|
      ≤ C * N * Real.log N := by
  obtain ⟨C, hC⟩ := at_least_coprime_pairs_count_asymp (k := 2) le_rfl 1 le_rfl
  refine ⟨C, fun N hN => ?_⟩
  have h := hC N hN
  have hfilter : ((Fintype.piFinset (fun _ : Fin 2 => Icc 1 N)).filter
      fun n => 1 ≤ coprimePairCount n) = (Fintype.piFinset (fun _ : Fin 2 => Icc 1 N)).filter
        fun n => Nat.Coprime (n 0) (n 1) := by
    apply filter_congr
    intro n _
    rw [coprimePairCount_two]
    split_ifs with hc
    · exact iff_of_true le_rfl hc
    · exact iff_of_false (by norm_num) hc
  rw [hfilter, edges_two, show 2 * (2 - 1) / 2 = 1 from rfl, Icc_self, sum_singleton,
    powersetCard_one, sum_map] at h
  simpa using h

end MathlibExtTest.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesAtLeastCoprimePairsCountAsymp
