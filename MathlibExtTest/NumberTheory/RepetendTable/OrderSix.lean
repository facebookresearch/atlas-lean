/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RepetendTable.OrderSix

/-! # Tests for small residues excluded by order six -/

open MetaMathlibExt

-- Modulo 7, both 2 and 3 have sixth power one, but only 3 has order six.
example : orderOf (2 : ZMod 7) = 3 := by
  rw [orderOf_eq_iff (by decide : 0 < 3)]
  decide

example : let b : ZMod 7 := 3
    b ≠ 0 ∧ 2 * b ≠ 1 ∧ b ≠ 1 ∧ b ≠ -1 ∧ b ≠ 2 := by
  apply orderOf_eq_six_ne_small_residues 7 1 (by decide) (by decide) (by decide)
  rw [orderOf_eq_iff (by decide : 0 < 6)]
  decide

-- The exclusions also apply to an order-six residue in the non-field case.
example : let b : ZMod 49 := 19
    b ≠ 0 ∧ 2 * b ≠ 1 ∧ b ≠ 1 ∧ b ≠ -1 ∧ b ≠ 2 := by
  apply orderOf_eq_six_ne_small_residues 7 2 (by decide) (by decide) (by decide)
  rw [orderOf_eq_iff (by decide : 0 < 6)]
  decide

-- At the excluded prime 3, the residue 2 itself has order six modulo 9.
example : orderOf (2 : ZMod 9) = 6 := by
  rw [orderOf_eq_iff (by decide : 0 < 6)]
  decide

-- The order-six rows use bases 3 and 5 at both moduli. Compute both columns from the digits.
example :
    let B := (Finset.Ico 1 7).filter fun b => Nat.Coprime b 7 ∧ orderOf (b : ZMod 7) = 6
    (B.val.map fun b => b ^ (0 + 1) / 7 % b) = ({0, 0} : Multiset ℕ) ∧
    (B.val.map fun b => b ^ (5 + 1) / 7 % b) = ({2, 2} : Multiset ℕ) := by
  simp only [orderOf_eq_iff (by decide : 0 < 6)]
  decide

example :
    let B := (Finset.Ico 1 14).filter fun b => Nat.Coprime b 14 ∧ orderOf (b : ZMod 14) = 6
    (B.val.map fun b => b ^ (0 + 1) / 14 % b) = ({0, 0} : Multiset ℕ) ∧
    (B.val.map fun b => b ^ (5 + 1) / 14 % b) = ({1, 1} : Multiset ℕ) := by
  simp only [orderOf_eq_iff (by decide : 0 < 6)]
  decide

example :
    let B := (Finset.Ico 1 14).filter fun b => Nat.Coprime b 14 ∧ orderOf (b : ZMod 14) = 6
    (B.val.map fun b => b ^ (0 + 1) / 14 % b) ≠ B.val.map (fun b => b ^ (5 + 1) / 14 % b) :=
  repetend_column_zero_ne_five 7 1 2 (by decide) (by decide) (by decide) (Or.inr rfl)

-- Modulo 49 the residues are 18, 48, 30, 31, with H = 0 and u = 7.
example :
    19 ^ 2 % 49 = 18 ∧ 19 ^ 3 % 49 = 48 ∧ 19 ^ 4 % 49 = 30 ∧ 19 ^ 5 % 49 = 31 ∧
      (19 : ℤ) ^ 2 = 7 * 49 + 18 ∧ (18 : ℤ) ^ 2 = 7 * 49 - 19 ∧
      (19 : ℤ) * 18 = 7 * 49 - 1 := by decide

-- Below the midpoint of the doubled modulus 14, H = 7 and u = 0.
example :
    3 ^ 2 % 14 = 9 ∧ 3 ^ 3 % 14 = 13 ∧ 3 ^ 4 % 14 = 11 ∧ 3 ^ 5 % 14 = 5 ∧
      (3 : ℤ) ^ 2 = 3 - 1 + 7 ∧ (9 : ℤ) ^ 2 = -3 + (7 + 2 * 3 - 1) * 7 ∧
      (3 : ℤ) * 9 = -1 + (3 + 1) * 7 := by decide

-- Above the midpoint of the doubled modulus 26, H = -13 and u = 11.
example :
    17 ^ 2 % 26 = 3 ∧ 17 ^ 3 % 26 = 25 ∧ 17 ^ 4 % 26 = 9 ∧ 17 ^ 5 % 26 = 23 ∧
      (17 : ℤ) ^ 2 = 11 * 26 + 17 - 1 - 13 ∧
      (3 : ℤ) ^ 2 = 11 * 26 - 17 + (-13 + 2 * 17 - 1) * (-13) ∧
      (17 : ℤ) * 3 = 11 * 26 - 1 + (17 + 1) * (-13) := by decide

example : (17 : ℕ) ^ 2 % 26 = 3 := by
  have horder : orderOf ((17 : ℕ) : ZMod (2 * 13 ^ 1)) = 6 := by
    rw [orderOf_eq_iff (by decide : 0 < 6)]
    decide
  obtain ⟨_, h, _⟩ := pow_mod_eqs_of_orderOf_eq_six 13 1 2 17
    (by decide) (by decide) (by decide) (Or.inr rfl) (by decide) horder
  exact_mod_cast (show ((17 ^ 2 % 26 : ℕ) : ℤ) = 3 from h)

-- Base three has order 6 modulo 7, so this exercises the Q = 1 case.
example : 3 ^ 2 % 7 = 2 ∧ 3 ^ 4 % 7 = 4 ∧ 3 ^ 5 % 7 = 5 ∧ 3 ^ 3 % 7 = 6 := by
  have horder : orderOf ((3 : ℕ) : ZMod (7 ^ 1)) = 6 * 7 ^ 0 := by
    rw [show 6 * 7 ^ 0 = 6 by decide, orderOf_eq_iff (by decide : 0 < 6)]
    decide
  have h := pow_mod_relations_of_orderOf_eq_six_mul 7 1 0 3 (by decide) (by decide) horder
  exact ⟨h.1, h.2.1, by decide, h.2.2.2.1⟩

-- Modulo 49 the same base has order 42, giving Q = 7 and different residues.
example : 3 ^ 14 % 49 = 30 ∧ 3 ^ 28 % 49 = 18 ∧
    3 ^ 7 % 49 + 3 ^ 35 % 49 = 50 ∧ 3 ^ 21 % 49 = 48 ∧ 49 ≡ 7 [MOD 42] := by
  have horder : orderOf ((3 : ℕ) : ZMod (7 ^ 2)) = 6 * 7 ^ 1 := by
    rw [show 6 * 7 ^ 1 = 42 by decide, orderOf_eq_iff (by decide : 0 < 42)]
    decide
  exact pow_mod_relations_of_orderOf_eq_six_mul 7 2 1 3 (by decide) (by decide) horder
