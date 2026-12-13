/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Independent stride calibration from normalized curvature

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Construction 5.23, p. 148. Vadhan groups neighboring evaluations. The readers here measure
normalized second differences at independently uncalibrated widths.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.SexticIndependentCurvatureClocks

/-- **Normalized symmetric curvature symbol of a monic even sextic.**
With quartic and quadratic coefficients $b,c$, evaluate at $x-h,x,x+h$,
subtract twice the middle value from the sum of the outer values, and divide
by $h^2$. The displayed expression is the polynomial extension at zero.
A constant or linear summand of the word would not affect it.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Construction 5.23, p. 148. Vadhan groups adjacent evaluation symbols. The real polynomial
and the curvature normalization here are choices of the present observation model. -/
noncomputable def bend (b c h x : ℝ) := 30*x^4+(30*h^2+12*b)*x^2+2*h^4+2*b*h^2+2*c

/-- **Two unrelated positive widths calibrate each other for the even monic sextic.**
Compare two real fits with positive strides in each of two named readers.
The reference widths differ. At keys zero and one each reader reports the
normalized curvature symbol. The four readings agree precisely when the two
word coefficients and both strides agree. No ratio of widths is supplied.
For a monic quartic with quadratic coefficient $v$, in contrast, one can
add any positive increment to every squared width and subtract that increment
from $v$. At arbitrary positive widths the new, strictly larger widths then
match the original normalized curvature at every key.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Construction 5.23, p. 148. Vadhan forms folded words without hidden strides. Here even
the relative scale between readers has to come from the observations. -/
theorem calibrate (b c h k B C H K : ℝ) (pos : 0 < h ∧ 0 < k ∧ 0 < H ∧ 0 < K) (diff : h ≠ k) :
    ((bend b c h 0=bend B C H 0 ∧ bend b c h 1=bend B C H 1 ∧
      bend b c k 0=bend B C K 0 ∧ bend b c k 1=bend B C K 1) ↔ b=B ∧ c=C ∧ h=H ∧ k=K) ∧
      ∀ v t : ℝ,0<t → ∀ r : ℝ,0<r → ∃ R>r,∀ x : ℝ,
        12*x^2+2*r^2+2*v=12*x^2+2*R^2+2*(v-t) := by
  constructor
  · constructor
    · rintro ⟨z,o,Z,O⟩; dsimp [bend] at z o Z O
      let u := h^2; let w := k^2; let U := H^2; let W := K^2
      have a : 5*(u-U)+2*(b-B)=0 := by dsimp [u,U]; linear_combination (o-z)/6
      have d : u-U=w-W := by dsimp [u,U,w,W]; linear_combination (o-z-O+Z)/30
      have gap : u≠w := by dsimp [u,w]; intro eq; apply diff; nlinarith only [eq,pos.1,pos.2.1]
      have e : u^2+b*u+c=U^2+B*U+C := by dsimp [u,U]; linear_combination z/2
      have E : w^2+b*w+c=W^2+B*W+C := by dsimp [w,W]; linear_combination Z/2
      have same : (u-U)*(u-w)=0 := by
        have fixW : W=w-u+U := by linarith only [d]
        rw [fixW] at E
        linear_combination -2*(e-E)+(u-w)*a
      have first := (mul_eq_zero.mp same).resolve_right (sub_ne_zero.mpr gap)
      have eq := sub_eq_zero.mp first
      have bb : b=B := by linarith only [first,a]
      have cc : c=C := by rw [eq,bb] at e; linarith only [e]
      have sec : w=W := by linarith only [first,d]
      refine ⟨bb,cc,?_,?_⟩
      · dsimp [u,U] at eq; nlinarith only [eq,pos.1,pos.2.2.1]
      · dsimp [w,W] at sec; nlinarith only [sec,pos.2.1,pos.2.2.2]
    · rintro ⟨rfl,rfl,rfl,rfl⟩; exact ⟨rfl,rfl,rfl,rfl⟩
  · intro v t pt r pr; let R := Real.sqrt (r^2+t)
    have sq : R^2=r^2+t := Real.sq_sqrt (by positivity)
    have pR : 0≤R := Real.sqrt_nonneg _
    refine ⟨R,by nlinarith only [sq,pt,pr,pR,sq_nonneg (R-r)],fun x ↦ ?_⟩
    linear_combination -2*sq

end MathlibExt.InformationTheory.SexticIndependentCurvatureClocks
