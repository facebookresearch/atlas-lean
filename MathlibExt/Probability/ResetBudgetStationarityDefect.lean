/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Restart budgets for a target stationary law

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, one-step walk evolution, pp. 35–36; §6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan
gives the matrix evolution of a finite walk and the variation distance formula. The inverse design
of restart mass for a specified target is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.ResetBudgetStationarityDefect
open Finset
variable {I : Type*} [Fintype I]

/-- **Mass still needed from restarts.** For a finite target law $m$ and a restart rate $a$,
take one transition under the old walk with probability $1-a$. Subtract that contribution
from the desired mass at each destination. A negative residual records oversupply that no
restart allocation removes (by `design`).

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, one-step walk evolution, pp. 35–36; §6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan
describes the one-step evolution of a probability row vector. This residual pertains to designing
a restart component. -/
noncomputable def demand (m : I → ℝ) (P : I → I → ℝ) (a : ℝ) (j : I) :=
  m j-(1-a)*(∑ i,m i*P i j)

/-- **Sharp defect at a prescribed restart rate.** For a normalized target on a
finite stochastic walk, add nonnegative restart masses totaling $a\in[0,1]$, independent
of the current state. The least one-step total variation from the target is the sum of
the negative parts of its residual demands. Exactly the allocations not exceeding the
positive part at any destination minimize it. Exact stationarity is achievable precisely
when no old-walk contribution already exceeds the target. The statement is algebraic
for normalized signed rows too; nonnegative rows and target give the walk interpretation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, one-step walk evolution, pp. 35–36; §6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan
gives the walk evolution and the half-norm expression for variation. The optimal restart
allocation and defect criterion are proved here. -/
theorem design (m : I → ℝ) (P : I → I → ℝ) (norm : ∑ i, m i = 1) (row : ∀ i, (∑ j, P i j) = 1)
    (a : ℝ) (rate : a ∈ Set.Icc (0 : ℝ) 1) :
    let d := demand m P a; let hi := fun j ↦ max (d j) 0; let lo := fun j ↦ max (-d j) 0
    let ok := fun z : I → ℝ ↦ (∀ j,0≤z j) ∧ (∑ j,z j)=a
    let loss := fun z : I → ℝ ↦ (∑ j,|z j-d j|)/2
    IsLeast {v | ∃ z,ok z ∧ loss z=v} (∑ j,lo j) ∧
      (∀ z,ok z → (loss z=(∑ j,lo j) ↔ ∀ j,z j≤hi j)) ∧
      ((∃ z,ok z ∧ loss z=0) ↔ ∀ j,(1-a)*(∑ i,m i*P i j)≤m j) := by
  classical
  intro d hi lo ok loss
  have balance : (∑ j,d j)=a := by
    dsimp [d,demand]; rw [sum_sub_distrib,← mul_sum,sum_comm]
    simp_rw [← mul_sum,row,mul_one,norm]; ring
  have parts j : hi j-lo j=d j := by
    dsimp [hi,lo]; simp only [max_def]; split_ifs <;> linarith
  have H := sum_congr (s₁ := univ) rfl (fun j _ ↦ parts j); rw [sum_sub_distrib,balance] at H
  have nonlo : 0 ≤ ∑ j,lo j := sum_nonneg (fun j _ ↦ le_max_right ..)
  have exactLoss z (v : ok z) : loss z=(∑ j,lo j)+∑ j,max (z j-hi j) 0 := by
    have localEq j : |z j-d j|=2*(lo j+max (z j-hi j) 0)-(z j-d j) := by
      have nn := v.1 j; dsimp [lo,hi]; simp only [abs,max_def]; split_ifs <;> linarith
    dsimp only [loss]; simp_rw [localEq,sum_sub_distrib,← mul_sum,sum_add_distrib,v.2,balance]; ring
  have lb z (v : ok z) : (∑ j,lo j)≤loss z := by
    rw [exactLoss z v]; linarith [sum_nonneg (s := univ) (fun j _ ↦ le_max_right (z j-hi j) 0)]
  have tight z (v : ok z) : loss z=(∑ j,lo j) ↔ ∀ j,z j≤hi j := by
    rw [exactLoss z v]; constructor
    · intro eq j; have zero : (∑ j,max (z j-hi j) 0)=0 := by linarith
      have h := (sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ le_max_right (z j-hi j) 0)).mp zero j (mem_univ j)
      linarith [le_max_left (z j-hi j) 0]
    · intro all; simp [max_eq_right (sub_nonpos.mpr (all _))]
  let t := ∑ j,hi j
  have factor : ∃ b : ℝ,0≤b ∧ b≤1 ∧ b*t=a := by
    by_cases zero : t=0
    · refine ⟨0,le_rfl,by norm_num,?_⟩; change t-_=a at H; linarith [rate.1]
    · have pos := lt_of_le_of_ne (sum_nonneg (s := univ) (fun j _ ↦ le_max_right (d j) 0))
        (Ne.symm zero)
      refine ⟨a/t,div_nonneg rate.1 pos.le,(div_le_one pos).mpr ?_,div_mul_cancel₀ _ zero⟩
      change t-_=a at H; linarith
  obtain ⟨b,bn,small,sum⟩ := factor; let z := fun j ↦ b*hi j
  have v : ok z := ⟨fun j ↦ mul_nonneg bn (le_max_right ..),by dsimp [z]; rw [← mul_sum]; exact sum⟩
  have best := (tight z v).mpr (fun j ↦ mul_le_of_le_one_left (le_max_right ..) small)
  refine ⟨⟨⟨z,v,best⟩,fun _ ⟨f,h,e⟩ ↦ e ▸ lb f h⟩,tight,⟨?_,?_⟩⟩
  · rintro ⟨f,h,eq⟩ j; have zsum : (∑ j,lo j)=0 := by linarith [lb f h]
    have l := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ le_max_right (-d j) 0)).mp zsum j (mem_univ j)
    have de : 0≤d j := by linarith [le_max_left (-d j) 0]
    exact sub_nonneg.mp de
  · intro h; refine ⟨z,v,best.trans ?_⟩; apply sum_eq_zero; intro j _
    exact max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr (h j)))

end MathlibExt.Probability.ResetBudgetStationarityDefect
