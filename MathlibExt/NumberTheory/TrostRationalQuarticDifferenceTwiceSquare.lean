/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.NumberTheory.FLT.Four
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Trost's rational quartic consequence of Fermat descent -/

namespace MetaMathlibExt

private lemma ratFermat (a b c : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) : a^4+b^4 ≠ c^2 := by
  intro H
  let A : ℤ := a.num * b.den
  let B : ℤ := b.num * a.den
  let d : ℚ := a.den * b.den
  have eqA : (A:ℚ)=d*a := by
    have E := (div_eq_iff (by positivity : (a.den : ℚ) ≠ 0)).mp (Rat.num_div_den a)
    dsimp [A,d]; push_cast; linear_combination (b.den:ℚ)*E
  have eqB : (B:ℚ)=d*b := by
    have E := (div_eq_iff (by positivity : (b.den : ℚ) ≠ 0)).mp (Rat.num_div_den b)
    dsimp [B,d]; push_cast; linear_combination (a.den:ℚ)*E
  have hd : d≠0 := by dsimp [d]; positivity
  have q : IsSquare (((A^4+B^4:ℤ):ℚ)) := by
    refine ⟨d^2*c,?_⟩; push_cast; rw [eqA,eqB]; linear_combination d^4*H
  obtain ⟨w,hw⟩ := Rat.isSquare_intCast_iff.mp q
  have na : A≠0 := by intro h; rw [h,Int.cast_zero] at eqA; exact mul_ne_zero hd ha eqA.symm
  have nb : B≠0 := by intro h; rw [h,Int.cast_zero] at eqB; exact mul_ne_zero hd hb eqB.symm
  exact not_fermat_42 na nb (by simpa [sq] using hw)

/-- **Two rational fourth powers cannot differ by twice a nonzero square.**
If $x^4-2y^2=z^4$ with $x,y,z$ rational, then $y=0$. The integer equation
$x^4-2y^2=1$ therefore has exactly the solutions $(1,0)$ and $(-1,0)$.

Source: F. Lemmermeyer, [*Elementary Number Theory*](http://www.fen.bilkent.edu.tr/~franz/nth06/nth.pdf),
§1.7, Theorem 1.26, p. 17. -/
public theorem trost_rational_quartic_difference_twice_square :
    (∀ x y z : ℚ, x ^ 4 - 2 * y ^ 2 = z ^ 4 → y = 0) ∧
      ∀ x y : ℤ, x ^ 4 - 2 * y ^ 2 = 1 ↔ (x = 1 ∨ x = -1) ∧ y = 0 := by
  have aux (x y z : ℚ) (h : x^4-2*y^2=z^4) : y=0 := by
    by_contra hy
    have H : (x*z)^4+y^4=((x^4+z^4)/2)^2 := by
      linear_combination -(x^4-z^4+2*y^2)/4 * h
    by_cases hz : x*z=0
    · rcases mul_eq_zero.mp hz with rfl|rfl
      · norm_num at h; nlinarith [sq_nonneg (z^2),sq_pos_of_ne_zero hy]
      · have S : IsSquare (2:ℚ) := by
          refine ⟨x^2/y,?_⟩; field_simp; linear_combination -h
        exact (by norm_num : ¬ IsSquare (2:ℚ)) S
    · exact ratFermat _ _ _ hz hy H
  refine ⟨aux,?_⟩; intro x y; constructor
  · intro h
    have H := aux x y 1 (by exact_mod_cast (by simpa using h : x^4-2*y^2=(1:ℤ)^4))
    have Y : y=0 := by exact_mod_cast H
    rw [Y] at h; norm_num at h
    have Hf : (x-1)*(x+1)*(x^2+1)=0 := by linear_combination h
    rcases mul_eq_zero.mp Hf with K|K
    · rcases mul_eq_zero.mp K with M|M <;> exact ⟨by omega,Y⟩
    · nlinarith [sq_nonneg x]
  · rintro ⟨(rfl|rfl),rfl⟩ <;> decide

end MetaMathlibExt
