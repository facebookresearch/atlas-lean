/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# A hidden clock doubling in parity counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetition, pp. 22–23. Vadhan uses independent repetitions. This comparison of
single-label parities under two unobserved even clock lengths is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.DoubledParityClockHalfCollision
open Finset

/-- **Signed parity mean at one label after an even number of draws.**
A single draw with label probability $p$ has expected parity sign $1-2p$.
The meter for $2n$ independent draws is its $2n$-th power. It does not give
joint parities or the number of draws used by the other observer.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetition, pp. 22–23. Vadhan discusses repetition with independent coins.
This label-specific parity register with a hidden clock is defined here. -/
def meter (p : ℝ) (n : ℕ) := ((1-2*p)^2)^n

/-- **A doubled even clock has a normalized short-clock twin exactly at half collision.**
On finitely many labels, at least three, the reference law is strictly positive
and normalized. The shorter survey uses a positive even number of draws and
the longer survey twice as many. Among normalized positive short-clock laws,
the only possible matching mass at label $i$ is $2p_i(1-p_i)$. All these
masses do match and sum to one exactly when the longer law has collision
probability one half. The explicit three-label example has no zero masses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetition, pp. 22–23. Vadhan treats independent repetitions. This exact
alias criterion for uncalibrated even parity horizons is proved here. -/
theorem doubling {I : Type*} [Fintype I] (p : I → ℝ) (n : ℕ)
    (many : 3 ≤ Fintype.card I) (pn : 0 < n) (pos : ∀ i, 0 < p i) (mass : (∑ i, p i) = 1) :
    let y := fun i ↦ 2*p i*(1-p i)
    (∀ q : I → ℝ,(∑ i,q i)=1 → ((∀ i,meter (q i) n=meter (p i) (2*n)) ↔ q=y)) ∧
      ((∃ q : I → ℝ,(∀ i,0<q i) ∧ (∑ i,q i)=1 ∧ ∀ i,meter (q i) n=meter (p i) (2*n)) ↔
        (∑ i,(p i)^2)=1/2) ∧
      ∀ i : Fin 3,meter ((![4/9,5/18,5/18] : Fin 3 → ℝ) i) n=
        meter ((![2/3,1/6,1/6] : Fin 3 → ℝ) i) (2*n) := by
  classical
  intro y; let E := fun i : I ↦ (univ:Finset I).erase i
  have rem i : (∑ j∈E i,p j)=1-p i := by
    have e := sum_erase_add univ p (mem_univ i); dsimp [E]; linarith only [e,mass]
  have two i : 2≤(E i).card := by dsimp [E]; rw [card_erase_of_mem (mem_univ i),card_univ]; omega
  have pair i : ∃ j∈E i,∃ k∈E i,j≠k := by exact one_lt_card.mp (two i)
  have rest i : 0<1-p i := by
    rw [←rem]; obtain ⟨j,hj,_,_,_⟩ := pair i; exact sum_pos (fun k _ ↦ pos k) ⟨j,hj⟩
  have yp i : 0<y i := mul_pos (mul_pos (by norm_num) (pos i)) (rest i)
  have small i : y i≤1/2 := by dsimp [y]; nlinarith only [sq_nonneg (2*p i-1)]
  have strict i : y i<(∑ j∈E i,y j) := by
    have less j (hj : j∈E i) : p j<1-p i := by
      rw [←rem]
      obtain ⟨a,ha,b,hb,ab⟩ := pair i; by_cases eq : a=j
      · exact single_lt_sum (by grind : b≠j) hj hb (pos b) (fun k _ _ ↦ (pos k).le)
      · exact single_lt_sum eq hj ha (pos a) (fun k _ _ ↦ (pos k).le)
    have bound j (hj : j∈E i) : 2*p i*p j<y j := by
      dsimp only [y]; nlinarith only [mul_pos (pos j) (sub_pos.mpr (less j hj))]
    have cmp := sum_lt_sum_of_nonempty
      (show (E i).Nonempty by obtain ⟨a,ha,_,_,_⟩ := pair i; exact ⟨a,ha⟩) bound
    rw [←mul_sum,rem] at cmp; exact cmp
  have matchY (z : ℝ) : meter (2*z*(1-z)) n=meter z (2*n) := by
    unfold meter; rw [pow_mul]; congr 1; ring
  have norm : (∑ i,y i)=2-2*∑ i,(p i)^2 := by
    have term i : y i=2*p i-2*(p i)^2 := by dsimp [y]; ring
    simp_rw [term,sum_sub_distrib,←mul_sum,mass]; ring
  have only q (unit : (∑ i,q i)=1) (reads : ∀ i,meter (q i) n=meter (p i) (2*n)) : q=y := by
    have options i : q i=y i ∨ q i=1-y i := by
      have eq := (reads i).trans (matchY (p i)).symm; dsimp only [meter] at eq
      have pow := (pow_left_inj₀ (sq_nonneg _) (sq_nonneg _) pn.ne').mp eq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp pow with e|e <;> dsimp only [y] <;> grind
    have bound i : y i≤q i := by rcases options i with h|h <;> linarith only [h,small i]
    funext i; rcases options i with h|h
    · exact h
    · have rhs := sum_le_sum (s:=E i) (fun j _ ↦ bound j)
      have e := sum_erase_add univ q (mem_univ i); change (∑ j∈E i,q j)+q i=_ at e
      linarith only [strict i,rhs,e,unit,h]
  refine ⟨fun q unit ↦ ⟨only q unit,by rintro rfl i; exact matchY _⟩,⟨?_,?_⟩,?_⟩
  · rintro ⟨q,_,u,r⟩; rw [only q u r,norm] at u; linarith only [u]
  · intro c; exact ⟨y,yp,by linarith only [norm,c],fun i ↦ matchY _⟩
  · intro i; rw [←matchY]; fin_cases i <;> norm_num

end MathlibExt.Probability.DoubledParityClockHalfCollision
