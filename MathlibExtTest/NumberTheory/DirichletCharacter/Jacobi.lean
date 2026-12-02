/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletCharacter.Jacobi
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime

/-! Tests for `MathlibExt.NumberTheory.DirichletCharacter.Jacobi`. -/

namespace JacobiCharTest

#check @jacobiChar
#check @jacobiChar_natCast
#check @jacobiChar_odd_prime
#check @jacobiChar_neg_one
#check @jacobiChar_even_of_pos
#check @jacobiChar_odd_of_neg
#check @jacobiChar_isQuadratic
#check @jacobiSym.four_mul_natAbs_sub_one_right

-- `(5/·)` modulo `20` at odd numbers: `(5/3) = -1`, `(5/11) = 1`, and `(3/9) = 0` modulo `12`.
example : jacobiChar 5 (3 : ℕ) = -1 := by
  rw [jacobiChar_natCast 5 (show Odd 3 by decide)]
  norm_num

example : jacobiChar 5 (11 : ℕ) = 1 := by
  rw [jacobiChar_natCast 5 (show Odd 11 by decide)]
  norm_num

example : jacobiChar 3 (9 : ℕ) = 0 := by
  rw [jacobiChar_natCast 3 (show Odd 9 by decide)]
  norm_num

-- The agreement needs `n` odd: the class of `2` modulo `20` is not a unit, so
-- `jacobiChar 5 2 = 0`, while `jacobiSym 5 2 = 1`.
example : jacobiChar 5 (2 : ℕ) = 0 ∧ jacobiSym 5 2 = 1 := by
  refine ⟨MulChar.map_nonunit _ ?_, by norm_num⟩
  rw [ZMod.isUnit_iff_coprime]
  decide

-- Negative `a`: `(-3/7) = 1` and `(-3/5) = -1`, modulo `12`.
example : jacobiChar (-3) (7 : ℕ) = 1 := by
  rw [jacobiChar_natCast (-3) (show Odd 7 by decide)]
  norm_num

example : jacobiChar (-3) (5 : ℕ) = -1 := by
  rw [jacobiChar_natCast (-3) (show Odd 5 by decide)]
  norm_num

-- Values at odd primes are Legendre symbols: `jacobiChar 5 7 = legendreSym 7 5 = -1`.
example : jacobiChar 5 (7 : ℕ) = -1 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  rw [jacobiChar_odd_prime 5 (show 7 ≠ 2 by norm_num)]
  norm_num

-- Parity: `jacobiChar 5` is even and `jacobiChar (-3)` is odd.
example : (jacobiChar 5).Even := jacobiChar_even_of_pos (by norm_num)

example : (jacobiChar (-3)).Odd := jacobiChar_odd_of_neg (by norm_num)

example : jacobiChar 5 (-1) = 1 := by
  rw [jacobiChar_neg_one (by norm_num)]
  rfl

example : jacobiChar (-3) (-1) = -1 := by
  rw [jacobiChar_neg_one (by norm_num)]
  rfl

-- The value at `4|a| - 1`, checked against `norm_num`: `(-3/11) = -1` and `(6/23) = 1`.
example : jacobiSym (-3) (4 * (-3 : ℤ).natAbs - 1) = (-3 : ℤ).sign :=
  jacobiSym.four_mul_natAbs_sub_one_right (by norm_num)

example : jacobiSym (-3) 11 = -1 ∧ jacobiSym 6 23 = 1 := by
  constructor <;> norm_num

-- Boundary case `a = 0`: `jacobiSym.four_mul_natAbs_sub_one_right` needs `a ≠ 0`, since
-- `jacobiSym 0 (4 * 0 - 1) = jacobiSym 0 0 = 1` while `Int.sign 0 = 0`.
example : jacobiSym 0 (4 * (0 : ℤ).natAbs - 1) = 1 ∧ (0 : ℤ).sign = 0 :=
  ⟨by simp, rfl⟩

-- For `a = 0` the modulus is `0`, and the agreement at odd numbers still holds.
example : jacobiChar 0 (1 : ℕ) = 1 ∧ jacobiChar 0 (3 : ℕ) = 0 := by
  rw [jacobiChar_natCast 0 (show Odd 1 by decide), jacobiChar_natCast 0 (show Odd 3 by decide)]
  constructor <;> norm_num

-- The units of `ZMod 0 = ℤ` are `1` and `-1`, and `jacobiChar 0` sends both to `1`, although `-1`
-- is the class of no natural number; every other integer, such as `2`, goes to `0`. At `-1` the
-- value is `jacobiSym 0 (-1 : ZMod 0).val`, and `ZMod.val` is `Int.natAbs` at modulus `0`.
example : jacobiChar 0 (-1) = 1 := by
  rw [← Units.coe_neg_one, jacobiChar, MulChar.ofUnitHom_coe]
  exact jacobiSym.one_right 0

example : jacobiChar 0 1 = 1 :=
  MulChar.map_one _

example : jacobiChar 0 2 = 0 := by
  refine MulChar.map_nonunit _ ?_
  change ¬IsUnit (2 : ℤ)
  rw [Int.isUnit_iff]
  decide

-- `a = -1`, `2` and `-2`: characters modulo `4`, `8` and `8` that agree with `ZMod.χ₄`, `ZMod.χ₈`
-- and `ZMod.χ₈'` at odd numbers.
example {n : ℕ} (hn : Odd n) : jacobiChar (-1) n = ZMod.χ₄ n := by
  rw [jacobiChar_natCast _ hn, jacobiSym.at_neg_one hn]

example {n : ℕ} (hn : Odd n) : jacobiChar 2 n = ZMod.χ₈ n := by
  rw [jacobiChar_natCast _ hn, jacobiSym.at_two hn]

example {n : ℕ} (hn : Odd n) : jacobiChar (-2) n = ZMod.χ₈' n := by
  rw [jacobiChar_natCast _ hn, jacobiSym.at_neg_two hn]

-- `jacobiChar a` is quadratic, hence its own inverse.
example (a : ℤ) : (jacobiChar a)⁻¹ = jacobiChar a :=
  (jacobiChar_isQuadratic a).inv

-- Complex values, as in the adapted source: compose with `Int.castRingHom ℂ`.
example (a : ℤ) {n : ℕ} (hn : Odd n) :
    (jacobiChar a).ringHomComp (Int.castRingHom ℂ) n = ((jacobiSym a n : ℤ) : ℂ) := by
  rw [MulChar.ringHomComp_apply, jacobiChar_natCast a hn, eq_intCast]

-- The adapted source's statement for a natural number `a` and `n` prime to `4a`.
example (a : ℕ) {n : ℕ} (hn : n.Coprime (4 * a)) :
    (jacobiChar a).ringHomComp (Int.castRingHom ℂ) n = ((jacobiSym a n : ℤ) : ℂ) := by
  have hodd : Odd n := Nat.coprime_two_right.mp
    (Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_left (by norm_num) a) hn)
  rw [MulChar.ringHomComp_apply, jacobiChar_natCast _ hodd, eq_intCast]

end JacobiCharTest
