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

private lemma candidates (p : ℕ) [hp : Fact p.Prime] (hp4 : p % 4 = 1)
    (a z : ZMod p) (ha : IsSquare a) :
    let w := (⟨1,z⟩ : QuadraticAlgebra (ZMod p) a 0) ^ ((p-1)/2)
    w.im ≠ 0 → ∃ r : ZMod p, r^2=a ∧
      r ∈ ({-w.re/w.im,(1-w.re)/w.im,(-1-w.re)/w.im} : Set (ZMod p)) := by
  intro w hv; obtain ⟨r,hr⟩ := ha
  let φ : QuadraticAlgebra (ZMod p) a 0 →ₐ[ZMod p] ZMod p :=
    lift ⟨r,by simpa using hr.symm⟩
  have ev : φ w = w.re+w.im*r := by change w.re * 1 + w.im * r = _; rw [mul_one]
  have tr : φ w=0 ∨ φ w=1 ∨ φ w= -1 := by
    let u := φ (⟨1,z⟩ : QuadraticAlgebra (ZMod p) a 0)
    have hw : φ w=u^((p-1)/2) := map_pow ..
    rw [hw]; by_cases h : u=0
    · left; rw [h,zero_pow (by have := hp.out.two_le; omega)]
    right; apply eq_or_eq_neg_of_sq_eq_sq _ (1:ZMod p); rw [one_pow]
    rw [← pow_mul,show (p-1)/2*2=p-1 by omega]; exact ZMod.pow_card_sub_one_eq_one h
  refine ⟨r,by simpa [sq] using hr.symm,?_⟩; rw [ev] at tr
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  rcases tr with h|h|h
  · left; apply (eq_div_iff hv).mpr; linear_combination h
  · right; left; apply (eq_div_iff hv).mpr; linear_combination h
  · right; right; apply (eq_div_iff hv).mpr; linear_combination h

/-- **A square root from the three half-power candidates in a split quadratic algebra.**
For $p=1\bmod 4$ prime and $a$ a nonzero square, write $(1+z\alpha)^{(p-1)/2}=u+v\alpha$
with $\alpha^2=a$. If $v\ne0$, one of $-u/v,(1-u)/v,(-1-u)/v$ squares to $a$.
For $a=69$ modulo $389$, the choices $z=24,51$ give $-1$ and $239\alpha$ respectively;
the square roots are exactly $153$ and $-153$.

Source: William Stein, *Elementary Number Theory: Primes, Congruences, and Secrets*, §4.5
and Example 4.5.4, pp. 87–88, <https://wstein.org/ent/ent.pdf>. No success probability or
running-time assertion is needed. -/
public theorem split_quadratic_root_witness :
    (∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 → ∀ a z : ZMod p, a ≠ 0 → IsSquare a →
      let w := (⟨1,z⟩ : QuadraticAlgebra (ZMod p) a 0) ^ ((p-1)/2)
      w.im ≠ 0 → ∃ r : ZMod p, r ^ 2 = a ∧
        r ∈ ({-w.re/w.im,(1-w.re)/w.im,(-1-w.re)/w.im} : Set (ZMod p))) ∧
    let R := QuadraticAlgebra (ZMod 389) 69 0
    (⟨1,24⟩ : R)^194 = -1 ∧ (⟨1,51⟩ : R)^194 = ⟨0,239⟩ ∧ (239 : ZMod 389)*153=1 ∧
      ∀ r : ZMod 389, r^2=69 ↔ r=153 ∨ r= -153 := by
  refine ⟨fun p _ h a z _ ha ↦ candidates p h a z ha,?_⟩
  decide +kernel

end MathlibExt.NumberTheory
