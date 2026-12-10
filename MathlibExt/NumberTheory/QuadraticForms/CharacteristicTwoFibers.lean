/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quadratic fibers along a radical direction in characteristic two

## References

* Bill Casselman, [*Quadratic forms over finite fields*](https://personal.math.ubc.ca/~cass/siegel/FiniteFields.pdf), §8, Examples 2 and 8, pp. 14 and 16.
-/

namespace FiniteField

/-- **Uniform quadratic fibers in characteristic two.** Suppose a quadratic form on an
$(n+1)$-dimensional vector space over a finite field of characteristic two takes a nonzero value
on a vector in the radical of its polar form. Every element of the field is then represented
exactly $q^n$ times. This includes the regular odd-dimensional form $H^m\perp az^2$, $a\ne0$.

Source: B. Casselman, [*Quadratic forms over finite fields*](https://personal.math.ubc.ca/~cass/siegel/FiniteFields.pdf),
§8, Examples 2 and 8, pp. 14 and 16. The statement for any nonvanishing radical direction is
derived here by translating along that line. -/
public theorem quadratic_fibers_of_regular_radical {F V : Type*} [Field F] [Finite F] [CharP F 2]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (Q : QuadraticForm F V) {u : V}
    (hu : Q u ≠ 0) (hr : ∀ x : V, Q.polarBilin x u = 0) {n : ℕ} (hn : Module.finrank F V = n + 1)
    (c : F) : Nat.card {x : V // Q x = c} = Nat.card F ^ n := by
  classical
  have add (x : V) (t : F) : Q (x + t • u) = Q x + t ^ 2 * Q u := by
    rw [QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply, Q.map_smul,
      LinearMap.map_smul, hr]; simp [smul_eq_mul, pow_two]
  have sqinj : Function.Injective (fun t : F ↦ t ^ 2) := by
    intro t s he
    have H : (t - s) ^ 2 = 0 := by simpa only [sub_pow_char] using sub_eq_zero.mpr he
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp H)
  have sqsurj := Finite.injective_iff_surjective.mp sqinj
  let e (p : {x : V // Q x = c} × F) : V := p.1.val + p.2 • u
  have heb : Function.Bijective e := by
    constructor
    · rintro ⟨⟨x, hx⟩, t⟩ ⟨⟨y, hy⟩, s⟩ (H : x + t • u = y + s • u)
      have hQ := congrArg Q H
      rw [add, add, hx, hy, add_right_inj, mul_left_inj' hu] at hQ
      obtain rfl := sqinj hQ
      obtain rfl := add_right_cancel H
      rfl
    · intro v
      obtain ⟨t, ht⟩ := sqsurj ((c - Q v) / Q u)
      have h := (eq_div_iff hu).mp ht
      refine ⟨(⟨v + (-t) • u, ?_⟩, t), ?_⟩
      · rw [add, neg_sq]; linear_combination h
      · change v + (-t) • u + t • u = v
        simp [add_assoc]
  have hcard := Nat.card_congr (Equiv.ofBijective e heb)
  rw [Nat.card_prod, Module.natCard_eq_pow_finrank (K := F) (V := V), hn, pow_succ] at hcard
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hcard

end FiniteField
