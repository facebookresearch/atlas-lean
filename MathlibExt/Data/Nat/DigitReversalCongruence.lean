/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.ZMod.Basic
public import MathlibExt.Data.Nat.BitEncodingLaws
import Mathlib.Tactic.Ring

/-! # Reversal of positional numerals modulo an integer -/

public section

namespace Nat

private theorem reversed_digits_residue {b m : ℕ} (h : (b : ZMod m) ^ 2 = 1) (w : List ℕ) :
    ((ofDigits b w.reverse : ℕ) : ZMod m) =
      (b : ZMod m) ^ (w.length - 1) * ((ofDigits b w : ℕ) : ZMod m) := by
  induction w with
  | nil => simp
  | cons d t ih =>
    cases t with
    | nil => simp
    | cons e ds =>
      let t := e :: ds
      have hpower : (b : ZMod m) ^ t.length * b = (b : ZMod m) ^ (t.length - 1) := by
        change (b : ZMod m) ^ (ds.length + 1) * b = (b : ZMod m) ^ ds.length
        rw [pow_succ, mul_assoc, ← sq, h, mul_one]
      change ((ofDigits b (d :: t).reverse : ℕ) : ZMod m) = _
      rw [ofDigits_reverse_cons]
      simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul]
      change ((ofDigits b t.reverse : ℕ) : ZMod m) + (b : ZMod m) ^ t.length * d =
        (b : ZMod m) ^ t.length * ((ofDigits b (d :: t) : ℕ) : ZMod m)
      rw [show ((ofDigits b t.reverse : ℕ) : ZMod m) = _ from ih, ofDigits_cons (hd := d) (tl := t)]
      simp only [Nat.cast_add, Nat.cast_mul]
      rw [mul_add, ← mul_assoc, hpower, add_comm]

/-- **Digit reversal modulo an integer.** Let $b\ge2$ be the radix and $m$ the modulus. Reversing
any digit word of length $n$ multiplies its residue by $b^{n-1}$ exactly when $b^2\equiv1$
modulo $m$. Here the unreversed numeral is read least-significant digit first, the entries lie
below $b$, and the exponent is zero for an empty word.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 1, Exercise 20(c), printed
p. 13, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>, which asks about
binary divisibility by three; the radix criterion and residue formula are proved here. -/
theorem ofDigits_reverse_modEq_iff (b m : ℕ) (hb : 2 ≤ b) :
    (∀ w : List ℕ, (∀ d ∈ w, d < b) →
      ofDigits b w.reverse ≡ b ^ (w.length - 1) * ofDigits b w [MOD m]) ↔
      b ^ 2 ≡ 1 [MOD m] := by
  constructor
  · intro h
    have hw := h [0, 1] (by simp; omega)
    simpa [ofDigits, sq] using hw.symm
  · intro h w _
    have hb' : (b : ZMod m) ^ 2 = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_mul, Nat.cast_pow] using reversed_digits_residue hb' w

/-- **Reversal preserves divisibility at involutive radices.** If the square of the base $b$
is congruent to one modulo $m$, the value of a digit word is a multiple of $m$ precisely when
the reversed word also represents a multiple. Zero digits at either end do not need trimming.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 1, Exercise 20(c), printed
p. 13, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>,
which poses the case $b=2$, $m=3$ with binary digits as an exercise; the other radices and
moduli satisfying the stated congruence, and arbitrary natural-number digits, are covered here. -/
theorem dvd_ofDigits_reverse_iff_of_sq_modEq_one {b m : ℕ} (h : b ^ 2 ≡ 1 [MOD m])
    (w : List ℕ) : m ∣ ofDigits b w.reverse ↔ m ∣ ofDigits b w := by
  have hb : (b : ZMod m) ^ 2 = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have rev (v : List ℕ) (hv : m ∣ ofDigits b v) : m ∣ ofDigits b v.reverse := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [reversed_digits_residue hb, (ZMod.natCast_eq_zero_iff _ _).mpr hv, mul_zero]
  exact ⟨fun hw => by simpa using rev w.reverse hw, rev w⟩

private theorem ofBitsBE_eq_ofDigits_reverse (w : List Bool) :
    ofBitsBE w = ofDigits 2 (w.map Bool.toNat).reverse := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [ofBitsBE_cons, ih, List.map_cons, ofDigits_reverse_cons, List.length_map,
                        add_comm, mul_comm]

/-- **Binary divisibility by three survives reversal.** For a big-endian word of bits $w$,
three divides its numerical value if and only if it divides the value read in the opposite order.
The empty input represents zero, and leading zeros are allowed.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 1, Exercise 20(c), printed
p. 13, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>, which asks to
prove this; the proof is given here. -/
theorem three_dvd_ofBitsBE_reverse_iff (w : List Bool) :
    3 ∣ ofBitsBE w.reverse ↔ 3 ∣ ofBitsBE w := by
  rw [ofBitsBE_eq_ofDigits_reverse, ofBitsBE_eq_ofDigits_reverse, List.map_reverse,
    List.reverse_reverse]
  exact (dvd_ofDigits_reverse_iff_of_sq_modEq_one (b := 2) (m := 3) (by decide) _).symm

end Nat
