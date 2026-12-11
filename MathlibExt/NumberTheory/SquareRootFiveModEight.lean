/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Ring

/-!
# Two power formulas for square roots modulo primes congruent to five modulo eight

The trial value squares to the input up to a sign. The supplementary law at two supplies
an explicit square root of minus one, so a single multiplication corrects the wrong sign.

## References

* V. Shoup, *A Computational Introduction to Number Theory and Algebra*, Version 2,
  §12.5, Exercise 12.8, p. 354, and §2.8, Theorem 2.21, p. 38, <https://shoup.net/ntb/ntb-v2.pdf>.
-/

namespace MathlibExt.NumberTheory

/-- **Square roots at primes congruent to five modulo eight.** For a prime $p\equiv5\pmod8$
and a nonzero square $a$ modulo $p$, put $u=a^{(p+3)/8}$. Take $r=u$ if $u^2=a$, and otherwise take
$r=2^{(p-1)/4}u$. Then $r^2=a$, and every square root is $r$ or $-r$.

Source: posed as an exercise in Victor Shoup, *A Computational Introduction to Number Theory
and Algebra*, Version 2, §12.5, Exercise 12.8, p. 354, <https://shoup.net/ntb/ntb-v2.pdf>. The
explicit two-branch formula and both conclusions about it are derived here. -/
public theorem square_root_five_mod_eight {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    (a : ZMod p) (ha : a ≠ 0) (hs : IsSquare a) :
    let u := a ^ ((p + 3) / 8)
    let r := if u ^ 2 = a then u else 2 ^ ((p - 1) / 4) * u
    r ^ 2 = a ∧ ∀ z : ZMod p, z ^ 2 = a ↔ z = r ∨ z = -r := by
  let u := a ^ ((p + 3) / 8)
  let t := (2 : ZMod p) ^ ((p - 1) / 4)
  have two_ne : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_cast, Ne, ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hns : ¬ IsSquare (2 : ZMod p) := fun H ↦ by
    have := (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mp H; omega
  have hc : t^2 = -1 := by
    dsimp [t]; rw [← pow_mul, show (p-1)/4*2 = p/2 by omega]
    exact (ZMod.pow_div_two_eq_neg_one_or_one p two_ne).resolve_left
      (fun h ↦ hns ((ZMod.euler_criterion p two_ne).mpr h))
  have H : (u^2)^2 = a^2 := by
    dsimp [u]; rw [← pow_mul, ← pow_mul, show (p+3)/8*(2*2) = p/2+2 by omega,
      pow_add, (ZMod.euler_criterion p ha).mp hs, one_mul]
  let r := if u^2 = a then u else t*u
  have hr : r^2 = a := by
    dsimp only [r]; split_ifs with he
    · exact he
    · have hneg := (eq_or_eq_neg_of_sq_eq_sq _ _ H).resolve_left he
      rw [mul_pow, hc, hneg, neg_mul, one_mul, neg_neg]
  refine ⟨hr, ?_⟩
  change ∀ z : ZMod p, z^2 = a ↔ z = r ∨ z = -r
  intro z; rw [← hr]; exact sq_eq_sq_iff_eq_or_eq_neg

end MathlibExt.NumberTheory
