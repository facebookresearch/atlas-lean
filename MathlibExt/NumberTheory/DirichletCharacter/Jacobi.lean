/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`ZInQKernel/Contrib/OneProof/Ms3HalfWeight/Ternary/JacobiChar.lean`
(https://github.com/Deicyde/diophantine-z-q, commit d62a5085fb55109cf4bf450e099c647616451824):
Copyright 2026 the contributors to Deicyde/diophantine-z-q.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Deicyde

Changes from the source file:
* `a` is an integer instead of a natural number with `[NeZero a]`: the modulus is `4 * a.natAbs`
  instead of `4 * a`, `jacobiChar 0` is defined too, and the values are in `ℤ` (as for
  `ZMod.χ₄`) instead of `ℂ`.
* `jacobiSym_four_mul_sub_one` (`a : ℕ`, `0 < a`, value `1`) becomes the private
  `jacobiSym_natCast_four_mul_sub_one` and the new `jacobiSym.four_mul_natAbs_sub_one_right`
  (`a : ℤ`, `a ≠ 0`, value `a.sign`), whose case `a < 0` is new.
* `jacobiChar_neg_one` (`jacobiChar a (-1) = 1` for `a ≥ 1`) becomes `jacobiChar a (-1) = a.sign`
  for `a ≠ 0`, with `jacobiChar_even_of_pos` and `jacobiChar_odd_of_neg` stating the parity
  through `DirichletCharacter.Even` and `DirichletCharacter.Odd`.
* `jacobiChar_natCast` holds for every odd `n`, not only for `n` prime to `4a`.
* `jacobiUnitChar` is inlined into `jacobiChar`; `odd_of_coprime_four_mul` is private;
  `jacobiSym_ne_zero_of_coprime` and `coprime_val_of_unit` are replaced by a private gcd lemma,
  `jacobiSym.sq_one` and `ZMod.val_coe_unit_coprime`.
* New: `jacobiChar_odd_prime` and `jacobiChar_isQuadratic`.
* The source namespace is replaced by the root and `jacobiSym` namespaces; `import Mathlib` is
  replaced by two imports in the module system; docstrings and references are added.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# The Jacobi symbol `(a/·)` as a Dirichlet character modulo `4|a|`

For an integer `a`, the Jacobi symbol `n ↦ (a/n)` on odd natural numbers `n` is multiplicative in
`n` and depends only on `n` modulo `4|a|` (`jacobiSym.mod_right`). This file packages it as a
Dirichlet character `jacobiChar a` modulo `4 * a.natAbs` with values in `ℤ`, like `ZMod.χ₄` and
`ZMod.χ₈`, and computes its parity: for `a ≠ 0`, `jacobiChar a (-1) = a.sign`, so `jacobiChar a`
is even for `0 < a` and odd for `a < 0`.

## Main definitions

* `jacobiChar a`: the Dirichlet character modulo `4 * a.natAbs` that sends the class of a natural
  number `n` prime to `4|a|` to `jacobiSym a n`, and every class not prime to `4|a|` to `0`.
  For `a = 0` the modulus is `0`, and `jacobiChar 0` sends `1` and `-1` to `1` and every other
  integer to `0`.

## Main statements

* `jacobiChar_natCast`: `jacobiChar a n = jacobiSym a n` for every odd natural number `n`.
* `jacobiChar_odd_prime`: `jacobiChar a p = legendreSym p a` for every prime `p ≠ 2`.
* `jacobiSym.four_mul_natAbs_sub_one_right`: `jacobiSym a (4 * a.natAbs - 1) = a.sign` for
  `a ≠ 0`.
* `jacobiChar_neg_one`: `jacobiChar a (-1) = a.sign` for `a ≠ 0`. Hence `jacobiChar a` is even,
  `jacobiChar a (-1) = 1`, for `0 < a` (`jacobiChar_even_of_pos`), and odd,
  `jacobiChar a (-1) = -1`, for `a < 0` (`jacobiChar_odd_of_neg`).
* `jacobiChar_isQuadratic`: every value of `jacobiChar a` is `0`, `1` or `-1`.

## Implementation notes

The modulus `4|a|` is the period of `jacobiSym.mod_right`; it is not claimed to be the conductor of
`jacobiChar a`. For `a = 0` the modulus is `0`, and `jacobiChar_natCast` still holds.

## References

* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate
  Texts in Mathematics 84, Springer, 1990, Chapter 5.
* H. Davenport, *Multiplicative Number Theory*, 3rd ed., revised by H. L. Montgomery, Graduate
  Texts in Mathematics 74, Springer, 2000, Chapter 5.
-/

@[expose] public section

/-- A natural number prime to `4 * m` is odd. -/
private theorem odd_of_coprime_four_mul {m n : ℕ} (h : n.Coprime (4 * m)) : Odd n :=
  Nat.coprime_two_right.mp
    (Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_left (by norm_num) m) h)

/-- A natural number `n` prime to `4 * a.natAbs` is prime to `a`. -/
private theorem gcd_eq_one_of_coprime_four_mul {a : ℤ} {n : ℕ} (h : n.Coprime (4 * a.natAbs)) :
    a.gcd n = 1 := by
  have h' : n.Coprime a.natAbs := Nat.Coprime.coprime_dvd_right (dvd_mul_left _ 4) h
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
  exact h'.symm

/-- `(a / 4a - 1) = 1` for a natural number `a ≥ 1`, by the supplementary law at `2` and
quadratic reciprocity. -/
private theorem jacobiSym_natCast_four_mul_sub_one {a : ℕ} (ha : 0 < a) :
    jacobiSym a (4 * a - 1) = 1 := by
  obtain ⟨k, a', ha', rfl⟩ := Nat.exists_eq_two_pow_mul_odd ha.ne'
  have hpos : 0 < 2 ^ k * a' := ha
  set b := 4 * (2 ^ k * a') - 1 with hbdef
  have hb : Odd b := by rw [Nat.odd_iff]; omega
  have hb4 : b % 4 = 3 := by omega
  push_cast
  rw [jacobiSym.mul_left, jacobiSym.pow_left]
  have h2 : jacobiSym 2 b ^ k = 1 := by
    rcases k with _ | k
    · rw [pow_zero]
    · rw [jacobiSym.at_two hb, ZMod.χ₈_nat_eq_if_mod_eight]
      have hc : 0 < 2 ^ k * a' := by
        have : 2 ^ (k + 1) * a' = 2 * (2 ^ k * a') := by ring
        omega
      have h8 : b % 8 = 7 := by
        have : 4 * (2 ^ (k + 1) * a') = 8 * (2 ^ k * a') := by ring
        omega
      have h2' : b % 2 ≠ 0 := by omega
      simp [h8, h2']
  have h3 : jacobiSym a' b = 1 := by
    rw [jacobiSym.quadratic_reciprocity' ha' hb]
    have hq : qrSign b a' = ZMod.χ₄ a' := by
      unfold qrSign
      rw [ZMod.χ₄_nat_three_mod_four hb4]
      exact jacobiSym.at_neg_one ha'
    have hJ : jacobiSym b a' = ZMod.χ₄ a' := by
      rw [← jacobiSym.at_neg_one ha']
      apply jacobiSym.mod_left'
      apply Int.ModEq.eq
      apply (Int.modEq_iff_dvd).2
      refine ⟨-(4 * 2 ^ k), ?_⟩
      have : ((b : ℕ) : ℤ) = 4 * (2 ^ k * a') - 1 := by
        rw [hbdef]; push_cast [Nat.one_le_iff_ne_zero.2 (by omega : 4 * (2 ^ k * a') ≠ 0)]; ring
      rw [this]; ring
    rw [hq, hJ]
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    have ho : a' % 2 = 1 := Nat.odd_iff.1 ha'
    simp only [ho, one_ne_zero, ↓reduceIte]
    split_ifs <;> norm_num
  rw [h2, h3, one_mul]

/-- **The Jacobi symbol `(a / 4|a| - 1)`.** For a nonzero integer `a`,
`jacobiSym a (4 * a.natAbs - 1) = a.sign`: it is `1` for `0 < a` and `-1` for `a < 0`. The
hypothesis `a ≠ 0` is needed: for `a = 0` the left side is `jacobiSym 0 0 = 1`, while
`Int.sign 0 = 0`. -/
theorem jacobiSym.four_mul_natAbs_sub_one_right {a : ℤ} (ha : a ≠ 0) :
    jacobiSym a (4 * a.natAbs - 1) = a.sign := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · have hm : 0 < m := by omega
    rw [Int.natAbs_natCast, jacobiSym_natCast_four_mul_sub_one hm,
      Int.sign_natCast_of_ne_zero hm.ne']
  · have hm : 0 < m := by omega
    have hb : Odd (4 * m - 1) := by rw [Nat.odd_iff]; omega
    rw [Int.natAbs_neg, Int.natAbs_natCast, jacobiSym.neg _ hb,
      jacobiSym_natCast_four_mul_sub_one hm, ZMod.χ₄_nat_three_mod_four (by omega), Int.sign_neg,
      Int.sign_natCast_of_ne_zero hm.ne', mul_one]

/-- **The Jacobi symbol `(a/·)` as a Dirichlet character modulo `4|a|`.** For an integer `a`,
`jacobiChar a` is the Dirichlet character modulo `4 * a.natAbs`, with values in `ℤ`, that sends
the class of a natural number `n` prime to `4|a|` to the Jacobi symbol `jacobiSym a n` (well
defined by `jacobiSym.mod_right`) and every class not prime to `4|a|` to `0`. Its value at every
odd natural number `n` is `jacobiSym a n` (`jacobiChar_natCast`). For `a ≠ 0` it is even,
`jacobiChar a (-1) = 1`, when `0 < a`, and odd, `jacobiChar a (-1) = -1`, when `a < 0`
(`jacobiChar_neg_one`). For `a = 0` the modulus is `0`, and `jacobiChar 0` sends `1` and `-1` to
`1` and every other integer to `0`. -/
noncomputable def jacobiChar (a : ℤ) : DirichletCharacter ℤ (4 * a.natAbs) :=
  MulChar.ofUnitHom
    { toFun u := Units.mkOfMulEqOne (jacobiSym a (u : ZMod (4 * a.natAbs)).val)
        (jacobiSym a (u : ZMod (4 * a.natAbs)).val) (by
          rw [← sq]
          exact jacobiSym.sq_one (gcd_eq_one_of_coprime_four_mul (ZMod.val_coe_unit_coprime u)))
      map_one' := by
        ext
        simp [ZMod.val_one'' (show 4 * a.natAbs ≠ 1 by omega)]
      map_mul' u v := by
        ext
        have hu := odd_of_coprime_four_mul (ZMod.val_coe_unit_coprime u)
        have hv := odd_of_coprime_four_mul (ZMod.val_coe_unit_coprime v)
        have : NeZero (u : ZMod (4 * a.natAbs)).val := ⟨hu.pos.ne'⟩
        have : NeZero (v : ZMod (4 * a.natAbs)).val := ⟨hv.pos.ne'⟩
        simp only [Units.val_mul, Units.val_mkOfMulEqOne, ZMod.val_mul]
        rw [← jacobiSym.mod_right a (hu.mul hv), jacobiSym.mul_right] }

/-- The value of `jacobiChar a` at a unit `u` of `ZMod (4 * a.natAbs)`. -/
private theorem jacobiChar_coe_unit (a : ℤ) (u : (ZMod (4 * a.natAbs))ˣ) :
    jacobiChar a u = jacobiSym a (u : ZMod (4 * a.natAbs)).val := by
  rw [jacobiChar, MulChar.ofUnitHom_coe]
  rfl

/-- **The values of `jacobiChar a` at odd numbers.** For every integer `a` and every odd natural
number `n`, `jacobiChar a n = jacobiSym a n`. Both sides are `0` when `n` is not prime to `a`;
`n` must be odd: `jacobiChar 5 2 = 0`, while `jacobiSym 5 2 = 1`. -/
theorem jacobiChar_natCast (a : ℤ) {n : ℕ} (hn : Odd n) : jacobiChar a n = jacobiSym a n := by
  by_cases h : n.Coprime (4 * a.natAbs)
  · rw [← ZMod.coe_unitOfCoprime n h, jacobiChar_coe_unit, ZMod.coe_unitOfCoprime,
      ZMod.val_natCast, ← jacobiSym.mod_right a hn]
  · have hnu : ¬IsUnit (n : ZMod (4 * a.natAbs)) := by rwa [ZMod.isUnit_iff_coprime]
    rw [MulChar.map_nonunit _ hnu, eq_comm, jacobiSym.eq_zero_iff]
    refine ⟨hn.pos.ne', fun hg => h ?_⟩
    have h4 : n.Coprime 4 := by
      simpa using (Nat.coprime_two_right.mpr hn).pow_right 2
    have ha : n.Coprime a.natAbs := by
      rw [Int.gcd_eq_natAbs, Int.natAbs_natCast] at hg
      exact Nat.Coprime.symm hg
    exact Nat.Coprime.mul_right h4 ha

/-- **Values at odd primes.** For every integer `a` and every prime `p ≠ 2`,
`jacobiChar a p = legendreSym p a`. -/
theorem jacobiChar_odd_prime (a : ℤ) {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    jacobiChar a p = legendreSym p a := by
  rw [jacobiChar_natCast a ((Fact.out : p.Prime).odd_of_ne_two hp),
    jacobiSym.legendreSym.to_jacobiSym]

/-- **The value of `jacobiChar a` at `-1`.** For a nonzero integer `a`,
`jacobiChar a (-1) = a.sign`. The hypothesis `a ≠ 0` is needed, as `Int.sign 0 = 0` while the
value of a Dirichlet character at `-1` is never `0`. -/
theorem jacobiChar_neg_one {a : ℤ} (ha : a ≠ 0) : jacobiChar a (-1) = a.sign := by
  have hpos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  have h : ((4 * a.natAbs - 1 : ℕ) : ZMod (4 * a.natAbs)) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [← h, jacobiChar_natCast a (by rw [Nat.odd_iff]; omega),
    jacobiSym.four_mul_natAbs_sub_one_right ha]

/-- **`jacobiChar a` is even for `0 < a`:** for a positive integer `a`, `jacobiChar a (-1) = 1`. -/
theorem jacobiChar_even_of_pos {a : ℤ} (ha : 0 < a) : (jacobiChar a).Even := by
  rw [DirichletCharacter.Even, jacobiChar_neg_one ha.ne', Int.sign_eq_one_of_pos ha]

/-- **`jacobiChar a` is odd for `a < 0`:** for a negative integer `a`, `jacobiChar a (-1) = -1`. -/
theorem jacobiChar_odd_of_neg {a : ℤ} (ha : a < 0) : (jacobiChar a).Odd := by
  rw [DirichletCharacter.Odd, jacobiChar_neg_one ha.ne, Int.sign_eq_neg_one_of_neg ha]

/-- **`jacobiChar a` is quadratic:** for every integer `a`, each value of `jacobiChar a` is `0`,
`1` or `-1`. -/
theorem jacobiChar_isQuadratic (a : ℤ) : (jacobiChar a).IsQuadratic := by
  intro x
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    rw [jacobiChar_coe_unit]
    exact Or.inr (jacobiSym.eq_one_or_neg_one
      (gcd_eq_one_of_coprime_four_mul (ZMod.val_coe_unit_coprime u)))
  · exact Or.inl (MulChar.map_nonunit _ hx)
