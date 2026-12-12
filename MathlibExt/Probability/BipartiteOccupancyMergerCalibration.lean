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
# Paired occupancy losses with uncalibrated merger gains

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25; §3.5.3, hashing, pp. 66–67. Vadhan studies sampling and
static hashing. The two-panel merger experiment and its exact additive ambiguity are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.BipartiteOccupancyMergerCalibration
open Finset

/-- **Two occupancy-loss readings for a pair of merged labels.** A merger loses one
occupied bucket precisely if both labels appeared. In two independent draws the two
orders contribute; in three draws the third outcome can repeat either label or be a
third label. Multiply both probabilities by the same positive pair efficiency.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25; §3.5.3, hashing, pp. 66–67. Vadhan analyzes independent
samples and bucket collisions. These short-panel merger observations are defined here. -/
def losses (x y e : ℝ) := (2*e*x*y,e*(1-(1-x)^3-(1-y)^3+(1-x-y)^3))

/-- **The two-bank occupancy experiment leaves only an opposite additive shift.**
Observe every cross-bank pair from two nonempty finite label banks. The probabilities and
reference pair efficiencies are strictly positive. Both candidate laws sum to one over the
two banks. The readings agree exactly when one constant is added on the left and removed
on the right, with the efficiencies rescaled by the ratios of the old pair products to the
new ones. Unequal bank sizes force the shift to vanish and recover every parameter.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25; §3.5.3, hashing, pp. 66–67. Vadhan uses finite label
laws and collisions. The additive ambiguity with uncalibrated merger gains and its removal by
unequal sizes are derived here. -/
theorem fibers {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (p P : I → ℝ) (q Q : J → ℝ) (e E : I → J → ℝ) (lp : ∀ i, 0 < p i ∧ 0 < P i)
    (rp : ∀ j, 0 < q j ∧ 0 < Q j) (ep : ∀ i j, 0 < e i j)
    (total : (∑ i, p i) + (∑ j, q j) = (∑ i, P i) + ∑ j, Q j) :
    let same := ∀ i j,losses (P i) (Q j) (E i j)=losses (p i) (q j) (e i j)
    (same ↔ ∃ z : ℝ,(∀ i,P i=p i+z) ∧ (∀ j,Q j=q j-z) ∧
      (∀ i j,E i j=e i j*p i*q j/(P i*Q j)) ∧
      ((Fintype.card I:ℝ)-Fintype.card J)*z=0) ∧
      (Fintype.card I≠Fintype.card J → same → P=p ∧ Q=q ∧ E=e) := by
  intro same
  have pair i j : losses (P i) (Q j) (E i j)=losses (p i) (q j) (e i j) ↔
      P i+Q j=p i+q j ∧ E i j=e i j*p i*q j/(P i*Q j) := by
    simp only [losses,Prod.mk.injEq,eq_div_iff (mul_ne_zero (lp i).2.ne' (rp j).2.ne')]
    constructor
    · rintro ⟨x,y⟩; have eq : E i j*(P i*Q j)=e i j*p i*q j := by linear_combination x/2
      refine ⟨?_,eq⟩; apply mul_right_cancel₀ (show 3*e i j*p i*q j≠0 from
        (mul_pos (mul_pos (mul_pos (by norm_num) (ep i j)) (lp i).1) (rp j).1).ne')
      linear_combination -y+3*(2-P i-Q j)*eq
    · rintro ⟨s,g⟩; exact ⟨by linear_combination 2*g,
        by linear_combination 3*(2-P i-Q j)*g-3*e i j*p i*q j*s⟩
  have classify : same ↔ ∃ z : ℝ,(∀ i,P i=p i+z) ∧ (∀ j,Q j=q j-z) ∧
      (∀ i j,E i j=e i j*p i*q j/(P i*Q j)) ∧ ((Fintype.card I:ℝ)-Fintype.card J)*z=0 := by
    constructor
    · intro h; let j₀ : J := Classical.arbitrary J; let i₀ : I := Classical.arbitrary I
      let z := q j₀-Q j₀; have a i : P i=p i+z := by
        have c := ((pair i j₀).mp (h i j₀)).1; dsimp [z]; linarith
      have b j : Q j=q j-z := by have c := ((pair i₀ j).mp (h i₀ j)).1; linarith [a i₀]
      refine ⟨z,a,b,fun i j ↦ ((pair i j).mp (h i j)).2,?_⟩
      have leftSum : (∑ i,P i)=(∑ i,p i)+(Fintype.card I:ℝ)*z := by
        simp only [a,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
      have rightSum : (∑ j,Q j)=(∑ j,q j)-(Fintype.card J:ℝ)*z := by
        simp only [b,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
      rw [leftSum,rightSum] at total; linear_combination -total
    · rintro ⟨z,a,b,g,_⟩ i j; exact (pair i j).mpr ⟨by rw [a,b]; ring,g i j⟩
  refine ⟨classify,?_⟩; intro ne h; obtain ⟨z,a,b,g,eq⟩ := classify.mp h
  have nz : (Fintype.card I:ℝ)-Fintype.card J≠0 := sub_ne_zero.mpr (by exact_mod_cast ne)
  have zero := (mul_eq_zero.mp eq).resolve_left nz; subst z
  have one : P=p := funext fun i ↦ by simpa using a i
  have two : Q=q := funext fun j ↦ by simpa using b j
  refine ⟨one,two,?_⟩; funext i j; rw [g,one,two]; field_simp [(lp i).1.ne',(rp j).1.ne']

end MathlibExt.Probability.BipartiteOccupancyMergerCalibration
