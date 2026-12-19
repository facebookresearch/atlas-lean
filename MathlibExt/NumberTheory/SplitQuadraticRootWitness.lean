/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Extracting square roots from a split quadratic algebra

Evaluation at a square root sends the half-power to zero or to a square root of unity.
When the linear coefficient is nonzero, these three values give three field candidates.

## References

* William Stein, *Elementary Number Theory: Primes, Congruences, and Secrets*, §4.5,
  pp. 87–88, <https://wstein.org/ent/ent.pdf>.
-/

namespace MathlibExt.NumberTheory

open QuadraticAlgebra

/-- **Every square root is one of the three half-power candidates in a split quadratic algebra.**
Let $p \equiv 1 \pmod 4$ be prime, let $a$ be nonzero modulo $p$, and let $z$ be any residue
modulo $p$. In the quadratic algebra over $\mathbb{Z}/p\mathbb{Z}$ with $\alpha^2=a$, write
$(1+z\alpha)^{(p-1)/2}=u+v\alpha$. If $v\ne0$, then every $r$ with $r^2=a$ modulo $p$ is one of
$-u/v$, $(1-u)/v$ and $(-1-u)/v$. The source assumes $a\ne0$; the proof does not use it.

Source: William Stein, *Elementary Number Theory: Primes, Congruences, and Secrets*, §4.5,
pp. 87–88, <https://wstein.org/ent/ent.pdf>. -/
public theorem split_quadratic_root_witness (p : ℕ) [hp : Fact p.Prime] (hp4 : p % 4 = 1)
    (a z : ZMod p) (_ha0 : a ≠ 0)
    (hv : ((⟨1, z⟩ : QuadraticAlgebra (ZMod p) a 0) ^ ((p - 1) / 2)).im ≠ 0)
    (r : ZMod p) (hr : r ^ 2 = a) :
    let w := (⟨1, z⟩ : QuadraticAlgebra (ZMod p) a 0) ^ ((p - 1) / 2)
    r ∈ ({-w.re / w.im, (1 - w.re) / w.im, (-1 - w.re) / w.im} : Set (ZMod p)) := by
  intro w
  let φ : QuadraticAlgebra (ZMod p) a 0 →ₐ[ZMod p] ZMod p :=
    lift ⟨r, by simp [← hr, sq]⟩
  have ev : φ w = w.re + w.im * r := by
    change w.re * 1 + w.im * r = _
    rw [mul_one]
  have tr : φ w = 0 ∨ φ w = 1 ∨ φ w = -1 := by
    let u := φ (⟨1, z⟩ : QuadraticAlgebra (ZMod p) a 0)
    have hw : φ w = u ^ ((p - 1) / 2) := map_pow ..
    rw [hw]
    by_cases h : u = 0
    · left
      rw [h, zero_pow (by have := hp.out.two_le; omega)]
    right
    apply eq_or_eq_neg_of_sq_eq_sq _ (1 : ZMod p)
    rw [one_pow, ← pow_mul, show (p - 1) / 2 * 2 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one h
  rw [ev] at tr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases tr with h | h | h
  · left
    apply (eq_div_iff hv).mpr
    linear_combination h
  · right; left
    apply (eq_div_iff hv).mpr
    linear_combination h
  · right; right
    apply (eq_div_iff hv).mpr
    linear_combination h

end MathlibExt.NumberTheory
