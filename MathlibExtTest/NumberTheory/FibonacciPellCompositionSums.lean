/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FibonacciPellCompositionSums
import MathlibExt.NumberTheory.PellNumberRecurrence
import Mathlib.Tactic.NormNum

/-!
# Tests of the Fibonacci and Pell composition sums

We enumerate the four compositions of $3$ and compute the three weighted sums separately
from the recurrence proof. The corresponding sequence values are $F_6 = 8$, $F_8 = 21$
and $P_2 = 2$.
-/

namespace MetaMathlibExt

open scoped BigOperators

private lemma sum_compositions_three (w : ℕ → ℚ) :
    (∑ c : Composition 3, ∏ i : Fin c.length, w (c.blocksFun i)) =
      w 3 + (w 2 * w 1 + (w 1 * w 2 + w 1 * (w 1 * w 1))) := by
  let a : Composition 3 := ⟨[3], by decide, by decide⟩
  let b : Composition 3 := ⟨[2, 1], by decide, by decide⟩
  let c : Composition 3 := ⟨[1, 2], by decide, by decide⟩
  let d : Composition 3 := ⟨[1, 1, 1], by decide, by decide⟩
  have ha : a ∉ ({b, c, d} : Finset (Composition 3)) := by decide
  have hb : b ∉ ({c, d} : Finset (Composition 3)) := by decide
  have hc : c ∉ ({d} : Finset (Composition 3)) := by decide
  have hu : (Finset.univ : Finset (Composition 3)) = {a, b, c, d} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    change ({a, b, c, d} : Finset (Composition 3)).card ≤ Fintype.card (Composition 3)
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb,
      Finset.card_insert_of_notMem hc, Finset.card_singleton, composition_card]
    decide
  have product (x : Composition 3) : (∏ i : Fin x.length, w (x.blocksFun i)) =
      (x.blocks.map w).prod := by
    rw [← x.ofFn_blocksFun, List.map_ofFn, List.prod_ofFn]
    rfl
  rw [hu, Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_insert hc, Finset.sum_singleton]
  simp [product, a, b, c, d]

example : (Nat.fib (2 * 3) : ℚ) = 8 ∧
    (∑ c : Composition 3, ∏ i : Fin c.length, (c.blocksFun i : ℚ)) = 8 := by
  constructor
  · decide
  · rw [sum_compositions_three]
    norm_num

example : (Nat.fib (3 * 3 - 1) : ℚ) = 21 ∧
    (2 ^ (3 - 1) * ∑ c : Composition 3, ∏ i : Fin c.length,
      (2 * (c.blocksFun i : ℚ) - 1) / 2 ^ (c.blocksFun i - 1)) = 21 := by
  constructor
  · decide
  · rw [sum_compositions_three (fun j : ℕ => (2 * (j : ℚ) - 1) / 2 ^ (j - 1))]
    norm_num

example : (pellNumber (3 - 1) : ℚ) = 2 ∧
    (2 ^ (3 - 1) * ∑ c : Composition 3, ∏ i : Fin c.length,
      ((c.blocksFun i : ℚ) - 1) / 2 ^ (c.blocksFun i - 1)) = 2 := by
  constructor
  · change (pellNumber (0 + 2) : ℚ) = 2
    rw [pellNumber_succ_succ, pellNumber_initial.1, pellNumber_initial.2]
    norm_num
  · rw [sum_compositions_three (fun j : ℕ => ((j : ℚ) - 1) / 2 ^ (j - 1))]
    norm_num

example : (pellNumber 0 : ℚ) =
    ∑ c : Composition 1, ∏ i : Fin c.length, ((c.blocksFun i : ℚ) - 1) / 2 ^ (c.blocksFun i - 1) := by
  simpa using (fib_pell_composition_sums 1 (by decide)).2.2

end MetaMathlibExt
