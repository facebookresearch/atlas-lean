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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Square roots of minus three and cubic splitting

## References

* M. C. Relyea, [*On finite fields and higher reciprocity*](https://arxiv.org/pdf/2407.03559), v3, §3, Theorem 3.4 and its proof, pp. 30–31.
-/

namespace ZMod

/-- **Square roots of minus three and cube roots of unity.** For a prime $p>3$, the map
$s\mapsto (s-1)/2$ bijects the roots of $s^2=-3$ with the cube roots of unity other than $1$.
Consequently $-3$ is a square modulo $p$ exactly when $p\equiv1\pmod3$.

Source: M. C. Relyea, [*On finite fields and higher reciprocity*](https://arxiv.org/pdf/2407.03559),
v3, §3, Theorem 3.4 and its proof, pp. 30–31, which computes $(-3/p)=1$ for $p\equiv1\pmod3$; the
converse and the root correspondence are derived here by completing the square. -/
public theorem minus_three_and_cubic_roots (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    (∃ e : {s : ZMod p // s^2 = -3} ≃ {z : ZMod p // z^3 = 1 ∧ z ≠ 1},
      ∀ s, (e s).val = (s.val-1)/2) ∧ (IsSquare (-3 : ZMod p) ↔ p % 3 = 1) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 3 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  have hroot {w : ZMod p} (h : w^2+w+1=0) : w^3 = 1 ∧ w ≠ 1 := by
    refine ⟨by linear_combination (w-1)*h, ?_⟩
    rintro rfl; apply h3; linear_combination h
  have hquad {z : ZMod p} (h : z^3 = 1 ∧ z ≠ 1) : z^2+z+1=0 := by
    refine (mul_eq_zero.mp (show (z-1)*(z^2+z+1)=0 by linear_combination h.1)).resolve_left
      (sub_ne_zero.mpr h.2)
  let e : {s : ZMod p // s^2 = -3} ≃ {z : ZMod p // z^3=1 ∧ z≠1} :=
    { toFun := fun s ↦ ⟨(s.1-1)/2, hroot (by field_simp; linear_combination s.prop)⟩
      invFun := fun z ↦ ⟨2*z.1+1, by linear_combination 4*hquad z.prop⟩
      left_inv := fun s ↦ Subtype.ext (by dsimp; field_simp; ring)
      right_inv := fun z ↦ Subtype.ext (by dsimp; field_simp; ring) }
  refine ⟨⟨e, fun _ ↦ rfl⟩, ?_⟩
  have hcard : Nat.card (ZMod p)ˣ = p-1 := by rw [Nat.card_eq_fintype_card, ZMod.card_units]
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨z,hz,hz1⟩ := e ⟨s,by simpa [pow_two] using hs.symm⟩
    have hn : z ≠ 0 := by rintro rfl; simp at hz
    let u := Units.mk0 z hn
    have ho : orderOf u = 3 := orderOf_eq_prime (Units.ext hz) (fun h ↦ hz1 (congrArg Units.val h))
    have H := orderOf_dvd_natCard u; rw [ho, hcard] at H; omega
  · intro h
    obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' (G := (ZMod p)ˣ) 3 (by rw [hcard]; omega)
    have hf := orderOf_eq_prime_iff.mp hu
    obtain ⟨s,hs⟩ := e.symm ⟨(u : ZMod p), congrArg Units.val hf.1, fun h ↦ hf.2 (Units.ext h)⟩
    exact ⟨s, by simpa [pow_two] using hs.symm⟩

end ZMod
