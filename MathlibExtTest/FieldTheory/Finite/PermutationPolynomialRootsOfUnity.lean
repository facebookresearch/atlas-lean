/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.ZMod
import MathlibExt.FieldTheory.Finite.PermutationPolynomialRootsOfUnity

/-!
# Tests for the roots-of-unity criterion

The binomial examples exercise the induced map on two roots. The power examples
exercise coprimality and the zero-exponent boundary.
-/

section

open Polynomial

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem two_dvd_card_sub_one : 2 ∣ Nat.card (ZMod 7) - 1 := by
  rw [Nat.card_zmod]
  decide

private theorem card_sub_one_div_two : (Nat.card (ZMod 7) - 1) / 2 = 3 := by
  rw [Nat.card_zmod]

/-- Over `ZMod 7`, the binomial `X * (X ^ 3 + 3)` induces the identity on `{1, -1}`. -/
example :
    (X * (X + C (3 : ZMod 7)).comp (X ^ 3)).IsPermutationPolynomial := by
  have hbij := (Set.bijOn_id {x : ZMod 7 | x ^ 2 = 1}).congr
    (f₂ := fun x : ZMod 7 => x * (x + 3) ^ 3) (by
      intro x (hx : x ^ 2 = 1)
      rcases sq_eq_one_iff.mp hx with rfl | rfl <;> decide)
  simpa only [card_sub_one_div_two, pow_one] using
    (isPermutationPolynomial_X_pow_mul_comp_iff (X + C (3 : ZMod 7)) 1 2
      Nat.one_pos (by decide) two_dvd_card_sub_one).2 ⟨Nat.coprime_one_left _, by
        simpa only [card_sub_one_div_two, pow_one, eval_add, eval_X, eval_C] using hbij⟩

/-- With `h = X + 1`, the induced map takes the second root to zero. -/
example :
    ¬ (X * (X + C (1 : ZMod 7)).comp (X ^ 3)).IsPermutationPolynomial := by
  intro hp
  have hp' : (X ^ 1 * (X + C (1 : ZMod 7)).comp
      (X ^ ((Nat.card (ZMod 7) - 1) / 2))).IsPermutationPolynomial := by
    simpa only [card_sub_one_div_two, pow_one] using hp
  have hb := ((isPermutationPolynomial_X_pow_mul_comp_iff (X + C (1 : ZMod 7))
    1 2 Nat.one_pos (by decide) two_dvd_card_sub_one).1 hp').2
  have hroot : (-1 : ZMod 7) ^ 2 = 1 := by decide
  have hbad := hb.mapsTo hroot
  have heq : ((-1 : ZMod 7) ^ 1 * (X + C (1 : ZMod 7)).eval (-1) ^
      ((Nat.card (ZMod 7) - 1) / 2)) ^ 2 = 1 := hbad
  simp at heq

example : (X ^ 5 : (ZMod 7)[X]).IsPermutationPolynomial :=
  (isPermutationPolynomial_X_pow_iff_coprime 5 (by decide)).2 <| by
    rw [Nat.card_zmod]
    decide

example : ¬ (X ^ 2 : (ZMod 7)[X]).IsPermutationPolynomial := by
  rw [isPermutationPolynomial_X_pow_iff_coprime 2 (by decide), Nat.card_zmod]
  decide

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- Over `ZMod 2`, `0` is coprime to `q - 1 = 1`, but `X ^ 0` is constant. -/
example : Nat.Coprime 0 (Nat.card (ZMod 2) - 1) ∧
    ¬ (X ^ 0 : (ZMod 2)[X]).IsPermutationPolynomial := by
  refine ⟨?_, ?_⟩
  · rw [Nat.card_zmod]
    decide
  · intro hp
    have he : (X ^ 0 : (ZMod 2)[X]).eval 0 = (X ^ 0 : (ZMod 2)[X]).eval 1 := by simp
    exact (by decide : (0 : ZMod 2) ≠ 1) (hp.injective he)

end
