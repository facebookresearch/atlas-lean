/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Reduced
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The reduced binary quadratic forms of discriminant minus thirty-one

## References

* F. Lemmermeyer, [*Algebraic Number Theory*, Homework 5 solutions](http://www.fen.bilkent.edu.tr/~franz/ant/hw05a.pdf),
  Fall 2005, problem 6, p. 2.
-/

namespace MetaMathlibExt
open BinaryQuadraticForm

/-- **The three reduced forms of discriminant minus thirty-one.**
For an integral binary quadratic form $aX^2+bXY+cY^2$, the complete list of Gauss-reduced
coefficient triples of discriminant $-31$ consists of $(1,1,8)$, $(2,1,4)$ and $(2,-1,4)$.
The convention takes $a>0$, $|b|\le a\le c$, and $b\ge0$ if $|b|=a$ or $a=c$.

Source: F. Lemmermeyer, [*Algebraic Number Theory*, Homework 5 solutions](http://www.fen.bilkent.edu.tr/~franz/ant/hw05a.pdf),
problem 6, p. 2, lists precisely these three reduced forms. -/
public theorem minus_thirty_one_reduced_forms (a b c : ℤ) :
    (IsGaussReduced a b c ∧ discrim a b c = -31) ↔
      (a,b,c)=(1,1,8) ∨ (a,b,c)=(2,1,4) ∨ (a,b,c)=(2,-1,4) := by
  constructor
  · rintro ⟨h,hd⟩; obtain ⟨hb₁,hb₂⟩ := h.loose_bounds
    have ha := h.pos; have hac := h.le; have hb := h.boundary
    unfold discrim at hd
    have hs : 3*a^2 ≤ 31 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hac) ha.le,
        mul_nonneg (sub_nonneg.mpr hb₂) (show 0≤a+b by omega)]
    have h3 : a ≤ 3 := by
      by_contra! H; nlinarith [mul_nonneg (by omega : 0≤a-4) (by omega : 0≤a+4)]
    interval_cases a <;> interval_cases b <;> norm_num at * <;> omega
  · simp only [Prod.mk.injEq] at *; rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;>
      norm_num [IsGaussReduced,discrim]

end MetaMathlibExt
