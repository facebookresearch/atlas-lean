/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionCompProdSumEven

namespace MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionFourConsecutive

open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

-- Values from the recurrence in the paper, starting at index zero.
private abbrev fib (j : ℕ) : ℤ := ([0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144] : List ℤ).getD j 0
private abbrev trib (j : ℕ) : ℤ :=
  ([0, 1, 1, 2, 4, 7, 13, 24, 44, 81, 149, 274, 504] : List ℤ).getD j 0
private abbrev tetra (j : ℕ) : ℤ :=
  ([0, 1, 1, 2, 4, 8, 15, 29, 56, 108, 208, 401, 773] : List ℤ).getD j 0
private abbrev penta (j : ℕ) : ℤ :=
  ([0, 1, 1, 2, 4, 8, 16, 31, 61, 120, 236, 464, 912] : List ℤ).getD j 0

-- The public API has no evaluation rules for these inputs. Expose the recursive sequence
-- and the composition enumerator only in these private bridges.
private theorem step_values (j : Fin 13) :
    fibStep 2 j = fib j ∧ fibStep 3 j = trib j ∧
      fibStep 4 j = tetra j ∧ fibStep 5 j = penta j := by
  fin_cases j <;> simp only [fibStep, fibStepSeq, Nat.zero_add] <;> decide

private theorem composition_eq_table (t : ℕ) (ht : t ≤ 12) :
    compProdSum (fun i k => ![fibStep 2, fibStep 3, fibStep 4, fibStep 5] i k) t =
      ∑ k ∈ (Finset.univ : Finset (Fin 4 → Fin (t + 1))).filter (fun k => ∑ i, (k i).val = t),
        ∏ i, ![fib, trib, tetra, penta] i (k i).val := by
  unfold compProdSum
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.prod_congr rfl
  intro i _
  have hk := (k i).isLt
  have h := step_values ⟨(k i).val, by omega⟩
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

private theorem differences_eq_table (n : ℕ) (hn : n ≤ 12) :
    (∑ j ∈ Finset.range (n + 1), (fibStep 5 j - fibStep 4 j) *
      (fibStep 3 (n - j) - fibStep 2 (n - j))) =
    ∑ j ∈ Finset.range (n + 1), (penta j - tetra j) * (trib (n - j) - fib (n - j)) := by
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  obtain ⟨_, _, h4, h5⟩ := step_values ⟨j, by omega⟩
  obtain ⟨h2, h3, _, _⟩ := step_values ⟨n - j, by omega⟩
  rw [h2, h3, h4, h5]

-- At n = 10 the only nonzero composition is (1, 1, 1, 1); the difference sum uses j = 6.
example : compProdSum (fun i k => ![fibStep 2, fibStep 3, fibStep 4, fibStep 5] i k) 4 = 1 := by
  rw [composition_eq_table 4 (by decide)]
  decide

example : ∑ j ∈ Finset.range 11, (fibStep 5 j - fibStep 4 j) *
    (fibStep 3 (10 - j) - fibStep 2 (10 - j)) = 1 := by
  rw [differences_eq_table 10 (by decide)]
  decide

-- At n = 12 the composition sum contributes 8 + 6 and the difference sum contributes 5 + 4 + 5.
-- The enumerator filters all 7^4 tuples before summing the valid terms.
set_option maxRecDepth 8192 in
example : compProdSum (fun i k => ![fibStep 2, fibStep 3, fibStep 4, fibStep 5] i k) 6 = 14 := by
  rw [composition_eq_table 6 (by decide)]
  decide

example : ∑ j ∈ Finset.range 13, (fibStep 5 j - fibStep 4 j) *
    (fibStep 3 (12 - j) - fibStep 2 (12 - j)) = 14 := by
  rw [differences_eq_table 12 (by decide)]
  decide

example : compProdSum (fun i k => ![fibStep 2, fibStep 3, fibStep 4, fibStep 5] i k) 4 =
    ∑ j ∈ Finset.range 11, (fibStep 5 j - fibStep 4 j) *
      (fibStep 3 (10 - j) - fibStep 2 (10 - j)) :=
  compProdSum_four_consecutive 2 10 (by decide) (by decide)

end MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionFourConsecutive
