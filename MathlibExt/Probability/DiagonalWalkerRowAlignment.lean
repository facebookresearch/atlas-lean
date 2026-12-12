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
# Aligning anonymous transition rows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes directed transition probabilities. The
delayed coincidence experiment and its global exchange criterion are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.DiagonalWalkerRowAlignment

/-- **Five labeled coincidences of two independently moving binary states.** The
entries $a,b$ are the first walk's probabilities of going positive when starting
positive and negative respectively; $c,d$ are the second walk's. From each common
start keep both one-step coincidences, then count positive coincidences at horizon
two from a common positive start (without requiring coincidence at the midpoint).

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes transition matrices of walks. The
five-observation experiment is defined here. -/
def reports (a b c d : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (a*c,(1-a)*(1-c),b*d,(1-b)*(1-d),(a*a+(1-a)*b)*(c*c+(1-c)*d))

/-- **One delayed observation aligns the two unordered row pairs.** Assume the
positive-start transition chances of the reference walks lie strictly between zero
and one. Equality of the five coincidence probabilities holds exactly for the same
ordered pair of kernels or a global swap of the two. Neither pair of rows must be
distinct. No restrictions on the other parameters are needed for the algebra.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan uses transition matrices for directed walks.
Global alignment of anonymous binary kernels from these coincidences is proved here. -/
theorem identify (a b c d A B C D : ℝ) (pa : 0 < a ∧ a < 1) (pc : 0 < c ∧ c < 1) :
    reports a b c d = reports A B C D ↔
      (a=A ∧ b=B ∧ c=C ∧ d=D) ∨ (a=C ∧ b=D ∧ c=A ∧ d=B) := by
  have row (x y u v : ℝ) (h : x*y=u*v) (k : (1-x)*(1-y)=(1-u)*(1-v)) :
      x=u ∧ y=v ∨ x=v ∧ y=u := by
    have s : x+y=u+v := by linear_combination h-k
    have f : (x-u)*(x-v)=0 := by linear_combination x*s-h
    rcases mul_eq_zero.mp f with e|e
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  constructor
  · intro obs; simp only [reports,Prod.mk.injEq] at obs
    obtain ⟨h,k,l,m,last⟩ := obs
    have active : 0 < a+c-a*c := by nlinarith only [pa.1,mul_pos pc.1 (sub_pos.mpr pa.2)]
    rcases row _ _ _ _ h k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases row _ _ _ _ l m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> try tauto
    all_goals
      have f : (a-c)*(b-d)*(a+c-a*c)=0 := by linear_combination -last
      rcases mul_eq_zero.mp ((mul_eq_zero.mp f).resolve_right active.ne') with e|e <;>
        have z := sub_eq_zero.mp e <;> grind
  · rintro (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩) <;> simp [reports,mul_comm]

end MathlibExt.Probability.DiagonalWalkerRowAlignment
