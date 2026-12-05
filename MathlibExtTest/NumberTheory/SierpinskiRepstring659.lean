/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Ring.Finset
import MathlibExt.NumberTheory.SierpinskiRepstring659

/-! # Tests for Sierpiński and Riesel repstrings of 659 and Sierpiński repdigits of 41 -/

open MetaMathlibExt

-- Append a block to the current residue instead of using the quotient of two powers.
private def blockResidue : ℕ → ℕ
  | 0 => 0
  | n + 1 => (blockResidue n * 4096 + 659) % 11184810

private theorem repstring_modEq_blockResidue (t : ℕ) :
    repstring 2 659 2 t ≡ blockResidue t [MOD 11184810] := by
  rw [repstring_eq_mul_geomSum (by decide)]
  change 659 * ∑ i ∈ Finset.range t, 4096 ^ i ≡ blockResidue t [MOD 11184810]
  induction t with
  | zero => simp [blockResidue, Nat.ModEq]
  | succ t ih =>
    rw [Finset.sum_range_succ', pow_zero]
    simp only [pow_succ, ← Finset.sum_mul, mul_add, mul_one, ← mul_assoc, blockResidue]
    exact ((ih.mul_right 4096).add_right 659).trans (Nat.mod_modEq _ _).symm

private theorem residue131 : repstring 2 659 2 131 % 11184810 = 2131099 :=
  (show _ = blockResidue 131 % 11184810 from repstring_modEq_blockResidue 131).trans
    (by decide +kernel)

private theorem residue1361 : repstring 2 659 2 1361 % 11184810 = 1639459 :=
  (show _ = blockResidue 1361 % 11184810 from repstring_modEq_blockResidue 1361).trans
    (by decide +kernel)

example : repstring 2 659 2 (131 + 2730) % 11184810 = 2131099 :=
  (show _ = blockResidue (131 + 2730) % 11184810 from repstring_modEq_blockResidue _).trans
    (by decide +kernel)

example : repstring 2 659 2 (1361 + 2730) % 11184810 = 1639459 :=
  (show _ = blockResidue (1361 + 2730) % 11184810 from repstring_modEq_blockResidue _).trans
    (by decide +kernel)

-- Check every exponent class against the triples (residue, period, prime) printed in the paper.
example : ∀ n : Fin 24, ∃ row : ℕ × ℕ × ℕ,
    row ∈ [(1, 2, 3), (2, 3, 7), (0, 4, 5), (6, 8, 17), (10, 12, 13), (18, 24, 241)] ∧
      n.val % row.2.1 = row.1 ∧ row.2.2.Prime ∧ row.2.2 ∣ 11184810 ∧
      2 ^ row.2.1 % row.2.2 = 1 ∧
      ((repstring 2 659 2 131 % 11184810) * 2 ^ n.val + 1) % row.2.2 = 0 := by
  rw [residue131]
  decide +kernel

example : ∀ n : Fin 24, ∃ row : ℕ × ℕ × ℕ,
    row ∈ [(1, 2, 3), (1, 3, 7), (0, 4, 5), (6, 8, 17), (2, 12, 13), (18, 24, 241)] ∧
      n.val % row.2.1 = row.1 ∧ row.2.2.Prime ∧ row.2.2 ∣ 11184810 ∧
      2 ^ row.2.1 % row.2.2 = 1 ∧
      ((repstring 2 659 2 1361 % 11184810) * 2 ^ n.val + 1) % row.2.2 = 0 := by
  rw [residue1361]
  decide +kernel

example : IsSierpinskiNumber (repstring 2 659 2 (131 + 2730)) :=
  isSierpinskiNumber_repstring_659 (Or.inl (by decide))

example : IsSierpinskiNumber (repstring 2 659 2 (1361 + 2730)) :=
  isSierpinskiNumber_repstring_659 (Or.inr (by decide))

-- Compute at the least base and length, without the periodicity argument.
private theorem repdigit41_residue : repstring 87 41 0 59 % 11184810 = 10675607 := by
  rw [repstring_eq_mul_geomSum (by decide)]
  decide +kernel

-- Change both parameters by one full period and compute the residue directly again.
example : repstring 11184897 41 0 179 % 11184810 = 10675607 := by
  rw [repstring_eq_mul_geomSum (by decide)]
  decide +kernel

-- Check the original covering triples against the independently computed residue.
example : ∀ n : Fin 24, ∃ row : ℕ × ℕ × ℕ,
    row ∈ [(0, 2, 3), (2, 3, 7), (1, 4, 5), (7, 8, 17), (7, 12, 13), (3, 24, 241)] ∧
      n.val % row.2.1 = row.1 ∧ row.2.2.Prime ∧ row.2.2 ∣ 11184810 ∧
      2 ^ row.2.1 % row.2.2 = 1 ∧
      ((repstring 87 41 0 59 % 11184810) * 2 ^ n.val + 1) % row.2.2 = 0 := by
  rw [repdigit41_residue]
  decide +kernel

-- Check a proper divisor of an actual term, not just of the residue representative.
example : 241 < repstring 87 41 0 59 * 2 ^ 3 + 1 ∧
    241 ∣ repstring 87 41 0 59 * 2 ^ 3 + 1 := by
  rw [repstring_eq_mul_geomSum (by decide)]
  decide +kernel

example : IsSierpinskiNumber (repstring 11184897 41 0 179) :=
  isSierpinskiNumber_repstring_41 (by decide) (by decide)

-- Table 1 gives the expected residues. The block recurrence also checks one repetition period.
private theorem residue1369 : repstring 2 659 2 (1369 + 2730) % 11184810 = 1254341 :=
  (show _ = blockResidue (1369 + 2730) % 11184810 from repstring_modEq_blockResidue _).trans
    (by decide +kernel)

private theorem residue2599 : repstring 2 659 2 (2599 + 2730) % 11184810 = 762701 :=
  (show _ = blockResidue (2599 + 2730) % 11184810 from repstring_modEq_blockResidue _).trans
    (by decide +kernel)

-- Check the shifted covering triples directly, not the proof's search over the six primes.
example : ∀ n : Fin 24, ∃ row : ℕ × ℕ × ℕ,
    row ∈ [(1, 2, 3), (1, 3, 7), (0, 4, 5), (2, 8, 17), (2, 12, 13), (6, 24, 241)] ∧
      n.val % row.2.1 = row.1 ∧ row.2.2.Prime ∧ row.2.2 ∣ 11184810 ∧
      2 ^ row.2.1 % row.2.2 = 1 ∧
      ((repstring 2 659 2 (1369 + 2730) % 11184810) * 2 ^ n.val - 1) % row.2.2 = 0 := by
  rw [residue1369]
  decide +kernel

example : ∀ n : Fin 24, ∃ row : ℕ × ℕ × ℕ,
    row ∈ [(1, 2, 3), (2, 3, 7), (0, 4, 5), (2, 8, 17), (10, 12, 13), (6, 24, 241)] ∧
      n.val % row.2.1 = row.1 ∧ row.2.2.Prime ∧ row.2.2 ∣ 11184810 ∧
      2 ^ row.2.1 % row.2.2 = 1 ∧
      ((repstring 2 659 2 (2599 + 2730) % 11184810) * 2 ^ n.val - 1) % row.2.2 = 0 := by
  rw [residue2599]
  decide +kernel

example : IsRieselNumber (repstring 2 659 2 (1369 + 2730)) :=
  isRieselNumber_repstring_659 (Or.inl (by decide))

example : IsRieselNumber (repstring 2 659 2 (2599 + 2730)) :=
  isRieselNumber_repstring_659 (Or.inr (by decide))
