/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Midpoint-swap contrasts of symmetric walks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37; §4.3, squaring a walk, pp. 105–106. Vadhan composes
walk transitions. The swap intervention and its exact reflection ambiguity are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.MidpointSwapKernelReflection
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Endpoint mass lost on exchanging two midpoint labels.** Subtract the
intervened two-step mass from its ordinary value at a fixed origin and destination.
The swap is performed between steps, not on either observed endpoint.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37; §4.3, squaring a walk, pp. 105–106. Vadhan squares a
transition matrix for a two-step walk. The intervened comparison is defined here. -/
noncomputable def loss (P : I → I → ℝ) (o i j z : I) :=
  ∑ k,P o k*(P k z-P (Equiv.swap i j k) z)

private theorem factor (P : I → I → ℝ) (o i j z : I) :
    loss P o i j z=(P o i-P o j)*(P i z-P j z) := by
  classical
  by_cases eq : i=j; · subst j; simp [loss]
  dsimp only [loss]; rw [← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm eq,mem_univ j⟩)]
  have zero k (h : k∈(univ.erase i).erase j) : P o k*(P k z-P (Equiv.swap i j k) z)=0 := by
    obtain ⟨kj,hi⟩ := mem_erase.mp h
    rw [Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hi).1 kj,sub_self,mul_zero]
  rw [sum_eq_zero zero]; simp; ring

/-- **One separating origin determines a symmetric kernel up to uniform reflection.**
Use finite symmetric tables with unit row sums on at least two sites. The first table's
origin row separates every two sites. Then equality of all swap losses from that origin
means that the tables agree or that corresponding entries sum to twice the uniform mass.
The reflection need not be nonnegative, but for some distinct stochastic tables it is.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37; §4.3, squaring a walk, pp. 105–106. Vadhan propagates
and squares finite walks. The midpoint-swap identification and reflection ambiguity are proved
here. -/
theorem fibers (P Q : I → I → ℝ) (o b : I) (ob : o ≠ b) (sp : ∀ i j, P i j = P j i)
    (sq : ∀ i j, Q i j = Q j i) (np : ∀ i, (∑ j, P i j) = 1) (nq : ∀ i, (∑ j, Q i j) = 1)
    (inj : Function.Injective (P o)) :
    loss P o=loss Q o ↔ Q=P ∨ ∀ i j,Q i j=2/(Fintype.card I:ℝ)-P i j := by
  classical
  let x := P o; let y := Q o
  constructor
  · intro fit
    have e i j z := congrFun (congrFun (congrFun fit i) j) z
    simp only [factor] at e
    have dist i j : (x i-x j)^2=(y i-y j)^2 := by
      have v := e i j o; rw [sp i o,sp j o,sq i o,sq j o] at v; simpa [x,y,pow_two] using v
    have prod i : (y i-y o)*(y b-y o)=(x i-x o)*(x b-x o) := by
      linear_combination (dist i b-dist i o-dist b o)/2
    have nz : x b-x o≠0 := sub_ne_zero.mpr (fun h ↦ ob (inj h).symm)
    have orient : ∃ s : ℝ,(s=1 ∨ s= -1) ∧ ∀ i,y i-y o=s*(x i-x o) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (dist b o).symm with h|h
      · refine ⟨1,Or.inl rfl,?_⟩; intro i; rw [one_mul]; apply mul_right_cancel₀ nz
        simpa only [h] using prod i
      · refine ⟨-1,Or.inr rfl,?_⟩; intro i; apply mul_right_cancel₀ nz
        have u := prod i; rw [h] at u; linear_combination -u
    obtain ⟨s,hs,orient⟩ := orient
    have dif i j z : Q i z-Q j z=s*(P i z-P j z) := by
      by_cases eq : i=j; · simp [eq]
      have rel : y i-y j=s*(x i-x j) := by linear_combination orient i-orient j
      have v := e i j z; change (x i-x j)*_=(y i-y j)*_ at v; rw [rel] at v
      apply mul_left_cancel₀ (sub_ne_zero.mpr (fun h ↦ eq (inj h)))
      rcases hs with rfl|rfl <;> first | linear_combination -v | linear_combination v
    have rows i j : Q i j-s*P i j=Q i o-s*P i o := by
      have h := dif j o i; rw [sq j i,sq o i,sp j i,sp o i] at h; linear_combination h
    let _ : Nonempty I := ⟨o⟩
    have card : (Fintype.card I:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
    have eq i j : Q i j=(1-s)/(Fintype.card I:ℝ)+s*P i j := by
      have v := sum_congr (s₁ := univ) rfl (fun k _ ↦ rows i k)
      rw [sum_sub_distrib,← mul_sum,nq,np,sum_const,card_univ,nsmul_eq_mul] at v
      rw [← sub_eq_iff_eq_add,rows,eq_div_iff card]; linear_combination -v
    rcases hs with rfl|rfl
    · left; funext i j; simpa using eq i j
    · right; intro i j; have u := eq i j; linarith only [u]
  · rintro (rfl|flip); · rfl
    funext i j z; rw [factor,factor,flip,flip,flip,flip]; ring

end MathlibExt.Probability.MidpointSwapKernelReflection
