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
# Identifying alternating binary transitions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition probabilities, pp. 35–37; §4.3, walk squaring, pp. 105–106. Vadhan composes
finite walk transitions. The inverse problem for two alternating binary transitions with a pooled
single step is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.AlternatingBinaryWalkPhases

/-- **Readings of two alternating binary transitions.** A pair $(a,s)$ maps an input
one-probability $x$ to $a+sx$. The first two readings double the coefficients of the
uniformly pooled step. The last three give the intercepts of the two ordered round trips
and their common slope. Stochastic applications have both endpoint values in $[0,1]$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition probabilities, pp. 35–37; §4.3, walk squaring, pp. 105–106. Vadhan uses
transition matrices for finite walks. This observation map on binary transitions is defined here.
-/
def readings (a s b t : ℝ) := (a+b,s+t,a+s*b,b+t*a,s*t)

/-- **The order of the two binary phases is identifiable unless they commute.**
Neither reference transition has slope one. With real affine coefficients, the same
pooled step and the same two ordered round trips force the original parameter quadruple,
or its phase swap when the two compositions have equal intercepts. Both alternatives
really do give the same readings; this includes coincident phases.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition probabilities, pp. 35–37; §4.3, walk squaring, pp. 105–106. Vadhan composes
ordinary walk transitions. The exceptional commuting fiber of the alternating experiment is
proved here. -/
theorem fibers (a s b t A S B T : ℝ) (hs : s ≠ 1) (ht : t ≠ 1) :
    readings A S B T=readings a s b t ↔
      (A=a ∧ S=s ∧ B=b ∧ T=t) ∨ (A=b ∧ S=t ∧ B=a ∧ T=s ∧ a+s*b=b+t*a) := by
  simp only [readings,Prod.mk.injEq]
  constructor
  · rintro ⟨u,v,c,d,p⟩
    have root : (S-s)*(S-t)=0 := by linear_combination S*v-p
    rcases mul_eq_zero.mp root with h|h
    · have e := sub_eq_zero.mp h; subst S; have f : T=t := by linarith
      subst T
      have z : (1-s)*(B-b)=0 := by linear_combination u-c
      have g := (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr hs.symm)
      exact Or.inl ⟨by linarith,rfl,by linarith,rfl⟩
    · have e := sub_eq_zero.mp h; subst S; have f : T=s := by linarith
      subst T
      have k : (s-t)*(a+s*b-(b+t*a))=0 := by
        linear_combination (s*t-1)*u+(1-s)*c+(1-t)*d
      rcases mul_eq_zero.mp k with st|comm
      · have st' := sub_eq_zero.mp st; subst t
        have z : (1-s)*(B-b)=0 := by linear_combination u-c
        have g := (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr hs.symm)
        exact Or.inl ⟨by linarith,rfl,by linarith,rfl⟩
      · have comm' := sub_eq_zero.mp comm
        have z : (1-t)*(B-a)=0 := by linear_combination u-c-comm'
        have g := (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr ht.symm)
        exact Or.inr ⟨by linarith,rfl,by linarith,rfl,comm'⟩
  · rintro (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,e⟩)
    · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    · exact ⟨add_comm ..,add_comm ..,e.symm,e,mul_comm ..⟩

end MathlibExt.Probability.AlternatingBinaryWalkPhases
