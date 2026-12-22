/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Two-site cubic Hermite measurements at a hidden gap

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses point evaluations for polynomial messages. The
hidden-gap slope-and-value scheme and its positive twin criterion are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.CubicHermiteGapTwin

/-- **Value and slope at a known origin and an unknown second address.** The message
is the monic cubic $x^3+ax^2+bx+c$. No abscissa or curvature is returned with the
second value-and-slope pair. All four readings retain their labels.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan represents polynomial messages by evaluations. The
two-site readout with slope information and an unrevealed gap is defined here. -/
def word (a b c h : ℝ) := (c,b,h^3+a*h^2+b*h+c,3*h^2+2*a*h+b)

/-- **A positive hidden gap in a monic cubic Hermite word has at most one distinct twin.**
Let $S$ be the sum of the two slope readings and $h>0$ the reference gap. A genuinely
different positive gap exists exactly for $h^2<S$ and $S\ne3h^2$. Its value is
$(\sqrt{4S-3h^2}-h)/2$; the slope there fixes the remaining coefficient. The
criterion treats a zero rival and a repeated root as non-rivals.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan gives evaluation words for polynomial codes. This
positive-gap inverse with two Hermite readings is derived here. -/
theorem twin (a b c h : ℝ) (ph : 0 < h) :
    let s := 3*h^2+2*a*h+2*b; let k := (Real.sqrt (4*s-3*h^2)-h)/2
    let fit := fun A B C H ↦ 0<H ∧ H≠h ∧ word A B C H=word a b c h
    ((∃ A B C H,fit A B C H) ↔ h^2<s ∧ s≠3*h^2) ∧
      ∀ A B C H,fit A B C H ↔ h^2<s ∧ s≠3*h^2 ∧ H=k ∧ B=b ∧ C=c ∧
        2*A*H=3*h^2+2*a*h-3*H^2 := by
  intro s k fit
  have root H (p : 0<H) (z : H^2+h*H+h^2=s) : H=k := by
    have sq : 4*s-3*h^2=(2*H+h)^2 := by linear_combination -4*z
    dsimp [k]; rw [sq,Real.sqrt_sq (by positivity)]; ring
  have build (small : h^2<s) (simple : s≠3*h^2) : 0<k ∧ k≠h ∧ k^2+h*k+h^2=s := by
    have d : 0≤4*s-3*h^2 := by nlinarith only [small,sq_nonneg h]
    have r := Real.sq_sqrt d; have pos := Real.sqrt_nonneg (4*s-3*h^2)
    have large : h<Real.sqrt (4*s-3*h^2) := by
      by_contra! low; nlinarith only [r,small,mul_self_le_mul_self pos low]
    have z : k^2+h*k+h^2=s := by dsimp [k]; linear_combination r/4
    exact ⟨by dsimp [k]; linarith,fun e ↦ simple (by rw [e] at z; nlinarith only [z]),z⟩
  have all A B C H : fit A B C H ↔ h^2<s ∧ s≠3*h^2 ∧ H=k ∧ B=b ∧ C=c ∧
      2*A*H=3*h^2+2*a*h-3*H^2 := by
    constructor
    · rintro ⟨p,ne,eq⟩; simp only [word,Prod.mk.injEq] at eq; obtain ⟨rfl,rfl,v,w⟩ := eq
      have z : H^2+h*H+h^2=s := by
        apply mul_left_cancel₀ (sub_ne_zero.mpr ne); dsimp [s]; linear_combination H*w-2*v
      have sm : h^2<s := by nlinarith only [z,sq_pos_of_pos p,mul_pos ph p]
      have no : s≠3*h^2 := by
        intro e; apply ne; apply mul_right_cancel₀ (show H+2*h≠0 by positivity)
        linear_combination z+e
      exact ⟨sm,no,root H p z,rfl,rfl,by linarith only [w]⟩
    · rintro ⟨sm,no,rfl,rfl,rfl,w⟩; obtain ⟨pk,diff,z⟩ := build sm no
      refine ⟨pk,diff,?_⟩; simp only [word,Prod.mk.injEq,true_and]; constructor
      · dsimp [s] at z; linear_combination (k*w-(k-h)*z)/2
      · linear_combination w
  refine ⟨⟨fun ⟨A,B,C,H,f⟩ ↦ ⟨((all A B C H).mp f).1,((all A B C H).mp f).2.1⟩,?_⟩,all⟩
  rintro ⟨sm,no⟩; have pk := (build sm no).1
  refine ⟨(3*h^2+2*a*h-3*k^2)/(2*k),b,c,k,(all _ _ _ _).mpr ⟨sm,no,rfl,rfl,rfl,?_⟩⟩
  field_simp

end MathlibExt.InformationTheory.CubicHermiteGapTwin
