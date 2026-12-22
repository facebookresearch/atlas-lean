/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic

/-!
# Oriented products of two affine address maps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23, affine hashing, p. 65. Vadhan uses one random affine map to hash keys.
The four readings for two deterministic maps and the reciprocal scaling characterization are
proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.CrossedAffineProductReadings
variable {F : Type*} [Field F]

/-- **Three diagonal readings and one oriented product of affine addresses.** Write
the maps as $a+bx$ and $c+dx$. At keys zero, one and $z$ multiply their outputs at the
same key. In the fourth reading use key zero for the first map and one for the second.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23, affine hashing, p. 65. Vadhan evaluates an affine address at different
keys. The crossed-product experiment for two maps is defined here. -/
def reads (z a b c d : F) := (a*c,(a+b)*(c+d),(a+b*z)*(c+d*z),a*(c+d))

/-- **One oriented cross reading resolves the factors up to reciprocal scaling.**
Take a field with a third key different from zero and one. Suppose that neither reference
map has both coefficients zero. A comparison gives the same four readings precisely when
the first coefficient pair is scaled by a nonzero factor and the second by its reciprocal.
Three diagonal readings alone cannot suffice even for real maps with slopes zero and one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23, affine hashing, p. 65. Vadhan samples a single finite-field affine
map. The four-product identifiability theorem and the necessity example are proved here. -/
theorem fibers (z a b c d A B C D : F) (nz : z ≠ 0) (unit : z ≠ 1)
    (left : a ≠ 0 ∨ b ≠ 0) (right : c ≠ 0 ∨ d ≠ 0) :
    (reads z A B C D=reads z a b c d ↔
      ∃ k : F,k≠0 ∧ A=k*a ∧ B=k*b ∧ k*C=c ∧ k*D=d) ∧
      (reads z (1:F) 0 0 1).1=(reads z 0 1 1 0).1 ∧
      (reads z (1:F) 0 0 1).2.1=(reads z 0 1 1 0).2.1 ∧
      (reads z (1:F) 0 0 1).2.2.1=(reads z 0 1 1 0).2.2.1 ∧
      (reads z (1:F) 0 0 1).2.2.2≠(reads z 0 1 1 0).2.2.2 := by
  refine ⟨?_,by simp [reads],by simp [reads],by simp [reads],by simp [reads]⟩
  simp only [reads,Prod.mk.injEq]; constructor
  · rintro ⟨h0,h1,hz,hc⟩
    have bd : B*D=b*d := by
      apply mul_left_cancel₀ (mul_ne_zero nz (sub_ne_zero.mpr unit))
      linear_combination hz-z*h1+(z-1)*h0
    have ad : A*D=a*d := by linear_combination hc-h0
    have bc : B*C=b*c := by linear_combination h1-hc-bd
    have scale (x y X Y : F) (hx : x≠0) (p : X*C=x*c) (q : X*D=x*d)
        (r : Y*C=y*c) (s : Y*D=y*d) :
        ∃ k : F,k≠0 ∧ X=k*x ∧ Y=k*y ∧ k*C=c ∧ k*D=d := by
      have hX : X≠0 := by
        intro zero; subst X; simp only [zero_mul] at p q
        exact right.elim (fun e ↦ (mul_ne_zero hx e) p.symm) (fun e ↦ (mul_ne_zero hx e) q.symm)
      refine ⟨X/x,div_ne_zero hX hx,(div_mul_cancel₀ X hx).symm,?_,?_,?_⟩
      · rw [div_mul_eq_mul_div,eq_div_iff hx]
        rcases right with e|e
        · apply mul_right_cancel₀ e; linear_combination X*r-Y*p
        · apply mul_right_cancel₀ e; linear_combination X*s-Y*q
      · rw [div_mul_eq_mul_div,div_eq_iff hx]; linear_combination p
      · rw [div_mul_eq_mul_div,div_eq_iff hx]; linear_combination q
    rcases left with e|e
    · exact scale a b A B e h0 ad bc bd
    · obtain ⟨k,h,x,y,u,v⟩ := scale b a B A e bc bd h0 ad
      exact ⟨k,h,y,x,u,v⟩
  · rintro ⟨k,_,rfl,rfl,h,t⟩; rw [← h,← t]; exact ⟨by ring,by ring,by ring,by ring⟩

end MathlibExt.Combinatorics.CrossedAffineProductReadings
