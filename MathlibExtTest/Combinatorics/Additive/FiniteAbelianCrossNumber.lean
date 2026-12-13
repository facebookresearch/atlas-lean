/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.FiniteAbelianCrossNumber
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Cross-number tests beyond the cyclic case -/

namespace MathlibExtTest.FiniteAbelianCrossNumber

open MetaMathlibExt Finset

-- Both 2-primary coordinates and a 3-primary coordinate are present. For the
-- constant sequence of this element of order six, every good witness uses exactly six terms.
private def x : ZMod 4 × ZMod 6 := (2, 2)

private lemma order_x : addOrderOf x = 6 := by
  apply (addOrderOf_eq_iff (by decide)).mpr
  exact ⟨by decide, fun m hm hp => by interval_cases m <;> decide⟩

example : ∃ s : Finset (Fin (Fintype.card (ZMod 4 × ZMod 6))),
    s.card = 6 ∧ ∑ _i ∈ s, x = 0 := by
  obtain ⟨s, ne, zero, cost⟩ := exists_zero_sum_cross_number_le_one
    (fun _ : Fin (Fintype.card (ZMod 4 × ZMod 6)) => x)
  have dvd : addOrderOf x ∣ s.card := addOrderOf_dvd_of_nsmul_eq_zero (by simpa using zero)
  rw [order_x] at dvd
  have pos := card_pos.mpr ne
  simp only [order_x, Nat.cast_ofNat, sum_const, nsmul_eq_mul] at cost
  have le : (s.card : ℚ) ≤ 6 := by linarith
  exact ⟨s, Nat.le_antisymm (by exact_mod_cast le) (Nat.le_of_dvd pos dvd), zero⟩

-- In this noncyclic 2-group, terms of two different orders make a zero sum, with cost exactly one.
example :
    let a : ZMod 2 × ZMod 4 := (1, 2)
    let b : ZMod 2 × ZMod 4 := (0, 1)
    let c : ZMod 2 × ZMod 4 := (1, 1)
    a + b + c = 0 ∧ (1 : ℚ) / addOrderOf a + 1 / addOrderOf b + 1 / addOrderOf c = 1 := by
  intro a b c
  have ha : addOrderOf a = 2 := (addOrderOf_eq_iff (by decide)).mpr
    ⟨by decide +revert, fun m hm hp => by interval_cases m; decide +revert⟩
  have hb : addOrderOf b = 4 := (addOrderOf_eq_iff (by decide)).mpr
    ⟨by decide +revert, fun m hm hp => by interval_cases m <;> decide +revert⟩
  have hc : addOrderOf c = 4 := (addOrderOf_eq_iff (by decide)).mpr
    ⟨by decide +revert, fun m hm hp => by interval_cases m <;> decide +revert⟩
  exact ⟨by dsimp only [a, b, c]; decide, by rw [ha, hb, hc]; norm_num⟩

-- With no zero term in a rank-three elementary 3-group the good subsequence is short,
-- even though the input has 27 positions.
example (f : Fin (Fintype.card (Fin 3 → ZMod 3)) → (Fin 3 → ZMod 3)) (hf : ∀ i, f i ≠ 0) :
    ∃ s : Finset (Fin (Fintype.card (Fin 3 → ZMod 3))), s.Nonempty ∧ s.card ≤ 3 ∧
      ∑ i ∈ s, f i = 0 := by
  have ord (i) : addOrderOf (f i) = 3 := addOrderOf_eq_prime (by
    funext j; change (3 : ℕ) • f i j = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]) (hf i)
  obtain ⟨s, ne, zero, cost⟩ := exists_zero_sum_cross_number_le_one f
  simp only [ord, Nat.cast_ofNat, sum_const, nsmul_eq_mul] at cost
  have bound : (s.card : ℚ) ≤ 3 := by linarith
  exact ⟨s, ne, by exact_mod_cast bound, zero⟩

end MathlibExtTest.FiniteAbelianCrossNumber
