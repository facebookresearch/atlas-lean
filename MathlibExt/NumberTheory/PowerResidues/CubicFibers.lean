/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Cubic roots in prime fields

## References

* M. C. Relyea, [*On finite fields and higher reciprocity*](https://arxiv.org/pdf/2407.03559), v3, §3, Proposition 3.9 pp. 34–35 and Proposition 3.23 p. 43.
-/

namespace ZMod

private lemma cube_criterion {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : p - 1 = 3 * m) (hm₀ : 0 < m)
    (a : (ZMod p)ˣ) : (∃ x : (ZMod p)ˣ, x^3 = a) ↔ a^m = 1 := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have ho := orderOf_eq_card_of_forall_mem_zpowers hg
  rw [Nat.card_eq_fintype_card, ZMod.card_units, hm] at ho
  obtain ⟨i,hi⟩ : a ∈ Submonoid.powers g := mem_powers_iff_mem_zpowers.mpr (hg a)
  constructor
  · rintro ⟨x,rfl⟩; rw [← pow_mul, ← hm]
    apply Units.ext; exact ZMod.pow_card_sub_one_eq_one x.ne_zero
  · intro h; rw [← hi, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, ho] at h
    obtain ⟨j,hj⟩ := (Nat.mul_dvd_mul_iff_right hm₀).mp h
    exact ⟨g^j, by rw [← pow_mul, mul_comm j, ← hj]; exact hi⟩

/-- **Euler's cubic test with multiplicity.** For a prime $p\equiv1\pmod3$ and a nonzero
class $a$, the congruence $x^3=a$ has three solutions when $a^{(p-1)/3}=1$, and none otherwise.
The zero class has exactly one cube root.

Source: M. C. Relyea, [*On finite fields and higher reciprocity*](https://arxiv.org/pdf/2407.03559),
v3, §3, Proposition 3.9, pp. 34–35, for the cubic criterion over $\mathbb Z[\omega]$; the
specialisation to rational primes and the root count are derived here. -/
public theorem card_cubic_fiber_split {p : ℕ} [Fact p.Prime] (hp : p % 3 = 1) (a : ZMod p) :
    Nat.card {x : ZMod p // x^3 = a} =
      if a = 0 then 1 else if a^((p-1)/3) = 1 then 3 else 0 := by
  classical
  by_cases ha : a = 0
  · subst a; simp
  rw [ite_eq_right ha]
  let u := Units.mk0 a ha
  let f := powMonoidHom (α := (ZMod p)ˣ) 3
  let e : {x : ZMod p // x^3 = a} ≃ f ⁻¹' {u} :=
    { toFun := fun x ↦ ⟨Units.mk0 x.1 (fun h ↦ ha (x.2 ▸ by simp [h])), Units.ext x.2⟩
      invFun := fun x ↦ ⟨x.1.val, congrArg Units.val (show f x.1 = u from x.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext (Units.ext rfl) }
  let m := (p-1)/3
  have hp₀ := (Fact.out : p.Prime).one_lt
  have cc := cube_criterion (m := m) (by dsimp [m]; omega) (by dsimp [m]; omega) u
  by_cases h : a^m = 1
  · rw [ite_eq_left h, Nat.card_congr e]
    obtain ⟨x,hx⟩ := cc.mpr (Units.ext h)
    change f x = u at hx
    rw [← hx]
    rw [Nat.card_congr (f.fiberEquivKer x)]
    obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := (ZMod p)ˣ) 3 (by
      rw [Nat.card_eq_fintype_card, ZMod.card_units]; omega)
    change Nat.card (rootsOfUnity 3 (ZMod p)) = 3
    exact (IsPrimitiveRoot.iff_orderOf.mpr hg).card_rootsOfUnity'
  · rw [ite_eq_right h, Nat.card_congr e]
    have : IsEmpty (f ⁻¹' {u}) := ⟨fun x ↦ h (congrArg Units.val (cc.mp ⟨x.1, x.2⟩))⟩
    exact Nat.card_of_isEmpty

/-- **Cube-root extraction at inert primes.** For a prime $p\equiv2\pmod3$, the unique cube
root of every $a\in\mathbb F_p$ (including zero) is $a^{(2p-1)/3}$.

Source: M. C. Relyea, [*On finite fields and higher reciprocity*](https://arxiv.org/pdf/2407.03559),
v3, §3, Proposition 3.23, p. 43, which shows every class is a cube; the explicit root $a^{(2p-1)/3}$
is derived here. -/
public theorem cube_eq_iff_eq_inverse_power {p : ℕ} [Fact p.Prime] (hp : p % 3 = 2) (a x : ZMod p) :
    x^3 = a ↔ x = a^((2*p-1)/3) := by
  have inv (y : ZMod p) : y^(3*((2*p-1)/3)) = y := by
    by_cases hy : y = 0
    · subst y; rw [zero_pow (by omega)]
    rw [show 3*((2*p-1)/3) = (p-1)*2+1 by omega, pow_succ, pow_mul,
      ZMod.pow_card_sub_one_eq_one hy, one_pow, one_mul]
  constructor
  · rintro rfl; rw [← pow_mul, inv]
  · rintro rfl; rw [← pow_mul, mul_comm, inv]

end ZMod
