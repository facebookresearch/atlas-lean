/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Weighted score geometry after single and double exclusions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, sample averages and variance, pp. 68–69. Vadhan treats means and centered second moments.
The deletion readouts, their inverse and the singleton obstruction are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.LeaveTwoOutScatterGeometry
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Scatter audit scaled by twice the total surviving weight.** On retained
labels, sum over ordered pairs the product of their weights times squared score separation.
This also defines zero on the empty set. The scaling is known from the weights alone.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, sample averages and variance, pp. 68–69. Vadhan works with centered second moments. The
retained-label pair-energy audit is defined here. -/
def audit (w x : I → ℝ) (S : Finset I) := ∑ i ∈ S,∑ j ∈ S,w i*w j*(x i-x j)^2

/-- **Two-deletion scatter observations identify scores up to a rigid motion.**
With positive known weights, record the unnormalized weighted scatter before and after
deleting each singleton and pair. The equivalent scaled audit below does not need a mean
for an empty retained set. All observations agree precisely for a translation or a reflection
followed by a translation. Four equally weighted labels show that retaining only the full
and single-deletion readings can hide a genuinely different score geometry.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, sample averages and variance, pp. 68–69. Vadhan studies sampling variance. The deletion
identity and reconstruction of score geometry are proved here. -/
theorem recover (w x y : I → ℝ) (pw : ∀ i, 0 < w i) (o : I) :
    let D := fun (v : I → ℝ) i j ↦ w i*w j*(v i-v j)^2
    let full := fun v ↦ audit w v univ; let one := fun v i ↦ audit w v (univ.erase i)
    let two := fun v i j ↦ audit w v ((univ.erase i).erase j)
    (∀ S μ,(∑ i ∈ S,w i*(x i-μ))=0 → audit w x S=2*(∑ i ∈ S,w i)*(∑ i ∈ S,w i*(x i-μ)^2)) ∧
      (∀ i j,i ≠ j → full x-one x i-one x j+two x i j=2*D x i j) ∧
      ((full x=full y ∧ one x=one y ∧ two x=two y) ↔
        ∃ b : ℝ,(∀ i,y i=b+x i) ∨ ∀ i,y i=b-x i) ∧
      ∃ s t : Fin 4 → ℝ,let h := fun _ : Fin 4 ↦ (1:ℝ)
        audit h s univ=audit h t univ ∧ (∀ i,audit h s (univ.erase i)=audit h t (univ.erase i)) ∧
        (s 0-s 1)^2 ≠ (t 0-t 1)^2 := by
  classical
  intro D full one two
  have symm (v : I → ℝ) i j : D v i j=D v j i := by dsimp [D]; ring
  have loss (v : I → ℝ) (S : Finset I) (i : I) (mem : i∈S) :
      audit w v S-audit w v (S.erase i)=2*∑ j ∈ S,D v i j := by
    have peel j := sum_erase_add S (D v j) mem
    have outer := sum_erase_add S (fun j ↦ ∑ k ∈ S,D v j k) mem
    have inner : (∑ j ∈ S.erase i,∑ k ∈ S,D v j k)=
        (∑ j ∈ S.erase i,∑ k ∈ S.erase i,D v j k)+∑ j ∈ S.erase i,D v i j := by
      rw [← sum_add_distrib]; apply sum_congr rfl; intro j _; rw [symm v i j]; exact (peel j).symm
    have d0 : D v i i=0 := by simp [D]
    change (∑ j ∈ S,∑ k ∈ S,D v j k)-(∑ j ∈ S.erase i,∑ k ∈ S.erase i,D v j k)=_
    linarith only [outer,inner,peel i,d0]
  have pair (v : I → ℝ) i j (ne : i ≠ j) : full v-one v i-one v j+two v i j=2*D v i j := by
    have a := loss v univ j (mem_univ j)
    have b := loss v (univ.erase i) j (mem_erase.mpr ⟨ne.symm,mem_univ _⟩)
    have c := sum_erase_add univ (D v j) (mem_univ i); rw [symm v j i] at c
    dsimp only [full,one,two]; linarith only [a,b,c]
  refine ⟨?_,pair x,⟨?_,?_⟩,?_⟩
  · intro S μ zero
    have cell i j : D x i j=w i*(w j*(x j-μ)^2)+(w i*(x i-μ)^2)*w j-
        2*(w i*(x i-μ))*(w j*(x j-μ)) := by dsimp [D]; ring
    change (∑ i ∈ S,∑ j ∈ S,D x i j)=_
    simp only [cell,sum_sub_distrib,sum_add_distrib,← mul_sum,zero,mul_zero,sub_zero]
    rw [← sum_mul,← sum_mul]; ring
  · rintro ⟨f,g,h⟩
    have sq i j : (x i-x j)^2=(y i-y j)^2 := by
      by_cases e : i=j; · simp [e]
      have a := pair x i j e; rw [f,g,h,pair y i j e] at a; dsimp only [D] at a
      have pos := mul_pos (pw i) (pw j); nlinarith only [a,pos]
    let X := fun i ↦ x i-x o; let Y := fun i ↦ y i-y o
    have gram i j : X i*X j=Y i*Y j := by dsimp [X,Y]; linear_combination (sq i o+sq j o-sq i j)/2
    by_cases const : ∀ i,X i=0
    · refine ⟨y o-x o,Or.inl ?_⟩; intro i; have e := sq i o; have h := const i
      dsimp [X] at h; rw [sub_eq_zero.mp h,sub_self] at e
      nlinarith only [e,h,sq_nonneg (y i-y o)]
    · push Not at const; obtain ⟨k,nz⟩ := const; have e := sq k o
      have z : (Y k-X k)*(Y k+X k)=0 := by dsimp [X,Y]; linear_combination -e
      rcases mul_eq_zero.mp z with a|a
      · refine ⟨y o-x o,Or.inl ?_⟩; intro j; have g := gram k j; rw [sub_eq_zero.mp a] at g
        have h := mul_left_cancel₀ nz g; dsimp [X,Y] at h; linarith
      · refine ⟨y o+x o,Or.inr ?_⟩; intro j; have g := gram k j
        rw [eq_neg_of_add_eq_zero_left a] at g
        have z : X k*(X j+Y j)=0 := by linear_combination g
        have h := (mul_eq_zero.mp z).resolve_left nz; dsimp [X,Y] at h; linarith
  · rintro ⟨b,h|h⟩ <;> have eq (S : Finset I) : audit w x S=audit w y S := by
           dsimp [audit]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
           rw [h,h]; ring
    all_goals exact ⟨eq _,funext (fun _ ↦ eq _),funext (fun _ ↦ funext (fun _ ↦ eq _))⟩
  · let s : Fin 4 → ℝ := ![0,0,1,1]; let t : Fin 4 → ℝ := ![0,1,0,1]
    refine ⟨s,t,?_,?_,by norm_num [s,t]⟩
    · norm_num [audit,Fin.sum_univ_four,s,t]
    · intro i; fin_cases i <;> norm_num [audit,s,t,Fin.sum_univ_four]

end MathlibExt.Probability.LeaveTwoOutScatterGeometry
