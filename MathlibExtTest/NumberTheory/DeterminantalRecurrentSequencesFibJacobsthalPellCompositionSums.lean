/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DeterminantalRecurrentSequencesFibJacobsthalPellCompositionSums
import Mathlib.Tactic.NormNum

/-!
# Tests of the Fibonacci, Jacobsthal and Pell composition sums

We enumerate the four compositions of $3$ and compute the five weighted sums separately
from the recurrence proof. The corresponding sequence values are $F_6 = 8$,
$2 F_{10} = 110$, $J_6 = 21$ (twice) and $2 P_6 = 140$.
-/

namespace MathlibExtTest.NumberTheory.DeterminantalRecurrentSequencesFibJacobsthalPellCompositionSums

open scoped BigOperators

open MetaMathlibExt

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

example : (Nat.fib (3 + 3) : ℚ) = 8 := by
  have hsum : (∑ c : Composition 3, ∏ i : Fin c.length,
      (-1 : ℚ) ^ (c.blocksFun i - 1) * ((c.blocksFun i : ℚ) + 2)) = 8 := by
    rw [sum_compositions_three (fun j : ℕ => (-1 : ℚ) ^ (j - 1) * ((j : ℚ) + 2))]
    norm_num
  have h := (fib_jacobsthal_pell_composition_sums 3 (by decide)).1
  rw [hsum] at h
  exact h.symm

example : (2 * Nat.fib (3 * 3 + 1) : ℚ) = 110 := by
  have hsum : (∑ c : Composition 3, ∏ i : Fin c.length,
      (-1 : ℚ) ^ (c.blocksFun i - 1) * (4 * (c.blocksFun i : ℚ) + 2)) = 110 := by
    rw [sum_compositions_three (fun j : ℕ => (-1 : ℚ) ^ (j - 1) * (4 * (j : ℚ) + 2))]
    norm_num
  have h := (fib_jacobsthal_pell_composition_sums 3 (by decide)).2.1
  rw [hsum] at h
  exact h.symm

example : (lucasU ⟨1, -2, by decide⟩ (3 + 3) : ℚ) = 21 := by
  have hsum : (∑ c : Composition 3, ∏ i : Fin c.length,
      (-2 : ℚ) ^ (c.blocksFun i - 1) * (2 * (c.blocksFun i : ℚ) + 3)) = 21 := by
    rw [sum_compositions_three (fun j : ℕ => (-2 : ℚ) ^ (j - 1) * (2 * (j : ℚ) + 3))]
    norm_num
  have h := (fib_jacobsthal_pell_composition_sums 3 (by decide)).2.2.1
  rw [hsum] at h
  exact h.symm

example : (lucasU ⟨1, -2, by decide⟩ (2 * 3) : ℚ) = 21 := by
  have hsum : (∑ c : Composition 3, ∏ i : Fin c.length,
      (c.blocksFun i : ℚ) * 2 ^ (c.blocksFun i - 1)) = 21 := by
    rw [sum_compositions_three (fun j : ℕ => (j : ℚ) * 2 ^ (j - 1))]
    norm_num
  have h := (fib_jacobsthal_pell_composition_sums 3 (by decide)).2.2.2.1
  rw [hsum] at h
  exact h.symm

example : (2 * (pellNumber (2 * 3) : ℚ)) = 140 := by
  have hsum : (∑ c : Composition 3, ∏ i : Fin c.length, 4 * (c.blocksFun i : ℚ)) = 140 := by
    rw [sum_compositions_three (fun j : ℕ => 4 * (j : ℚ))]
    norm_num
  have h := (fib_jacobsthal_pell_composition_sums 3 (by decide)).2.2.2.2
  rw [hsum] at h
  exact h.symm

end MathlibExtTest.NumberTheory.DeterminantalRecurrentSequencesFibJacobsthalPellCompositionSums
