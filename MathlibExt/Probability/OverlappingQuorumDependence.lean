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
# Dependence of overlapping quorum decisions

Source: The factorization of the joint acceptance is derived here; the double-sum identity, the
nonnegativity and the vanishing criterion are Chebyshev's sum inequality in weighted form, with the
double-sum identity from its standard proof; the vanishing criterion reads off the terms of that
double sum. Context: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.2.3, Proposition 2.22, pp. 22–23, which amplifies a decision by
majority over independent repetitions and does not treat shared votes.
-/

@[expose] public section
namespace MathlibExt.Probability.OverlappingQuorumDependence
open Finset
variable {I : Type*} [Fintype I]

/-- **Acceptance probability at a fixed shared tally.** A private integer tally has
a specified finite mass function. A panel accepts when its shared and private tallies
sum to at least its threshold. Atoms exactly at the threshold are included.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Proposition 2.22, pp. 22–23. Vadhan uses independent votes for probability amplification.
This threshold also permits votes shared between panels. -/
noncomputable def tail (p : I → ℝ) (v : I → ℤ) (k s : ℤ) := ∑ i,if k≤s+v i then p i else 0

private theorem tailMono {X : Type*} [Fintype X] (m : X → ℝ) (u : X → ℤ) (t : ℤ)
    (pos : ∀ i, 0 ≤ m i) : Monotone (tail m u t) := by
  intro x y le; apply sum_le_sum; intro i _
  split_ifs <;> first | omega | exact le_rfl | exact pos i

/-- **Covariance of two overlapping panel decisions.** Let the shared integer tally
have any normalized nonnegative finite law. The panels' private tallies are independent
of it and each other, and may have different finite laws and thresholds. Their joint
acceptance is the mean of the product of their two conditional acceptance probabilities.
The covariance is nonnegative. It vanishes precisely when, between any two supported
shared outcomes, at least one panel's acceptance probability stays unchanged.

Source: The factorization of the joint acceptance is derived here; the double-sum identity, the
nonnegativity and the vanishing criterion are Chebyshev's sum inequality in weighted form, with the
double-sum identity from its standard proof; the vanishing criterion reads off the terms of that
double sum. Context: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.2.3, Proposition 2.22, pp. 22–23, which amplifies a decision by
majority over independent repetitions and does not treat shared votes. -/
theorem covariance {J K : Type*} [Fintype J] [Fintype K]
    (p : I → ℝ) (q : J → ℝ) (z : K → ℝ) (s : I → ℤ) (v : J → ℤ) (w : K → ℤ)
    (a b : ℤ) (nn : ∀ i, 0 ≤ p i) (qn : ∀ j, 0 ≤ q j) (zn : ∀ j, 0 ≤ z j) (norm : ∑ i, p i = 1) :
    let A := fun i ↦ tail q v a (s i); let B := fun i ↦ tail z w b (s i)
    let both := ∑ i,p i*∑ j,∑ k,if a≤s i+v j ∧ b≤s i+w k then q j*z k else 0
    let cov := both-(∑ i,p i*A i)*(∑ i,p i*B i)
    both=∑ i,p i*(A i*B i) ∧ 2*cov=∑ i,∑ j,p i*p j*((A i-A j)*(B i-B j)) ∧ 0 ≤ cov ∧
      (cov=0 ↔ ∀ i j,0<p i → 0<p j → A i=A j ∨ B i=B j) := by
  intro A B both cov
  have cond i : (∑ j,∑ k,if a≤s i+v j ∧ b≤s i+w k then q j*z k else 0)=A i*B i := by
    dsimp [A,B,tail]; rw [sum_mul]; apply sum_congr rfl; intro j _; rw [mul_sum]
    apply sum_congr rfl; intro k _; split_ifs <;> simp_all
  have observed : both=∑ i,p i*(A i*B i) := by dsimp [both]; simp_rw [cond]
  have sym (x y : I → ℝ) : (∑ i,∑ j,p i*p j*(x i*y j))=(∑ i,p i*x i)*(∑ j,p j*y j) := by
    rw [sum_mul]; apply sum_congr rfl; intro i _; rw [mul_sum]; apply sum_congr rfl; intro j _; ring
  have diag (x : I → ℝ) : (∑ i,∑ j,p i*p j*x i)=∑ i,p i*x i := by
    have pt i j : p i*p j*x i=p i*x i*p j := by ring
    simp_rw [pt,← mul_sum,norm,mul_one]
  let d := fun i j ↦ p i*p j*((A i-A j)*(B i-B j))
  have id : 2*cov=∑ i,∑ j,d i j := by
    have pt i j : d i j=p i*p j*(A i*B i)-p i*p j*(A i*B j)-
        p i*p j*(B i*A j)+p j*p i*(A j*B j) := by
      dsimp [d]; ring
    dsimp [cov]; rw [observed]; simp_rw [pt,sum_add_distrib,sum_sub_distrib]
    rw [sum_comm (f := fun i j ↦ p j*p i*(A j*B j)),diag,sym A B,sym B A]; ring
  have non i j : 0 ≤ d i j := by
    apply mul_nonneg (mul_nonneg (nn i) (nn j)); rcases le_total (s i) (s j) with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (tailMono q v a qn h))
        (sub_nonpos.mpr (tailMono z w b zn h))
    · exact mul_nonneg (sub_nonneg.mpr (tailMono q v a qn h)) (sub_nonneg.mpr (tailMono z w b zn h))
  have row i : 0 ≤ ∑ j,d i j := sum_nonneg fun j _ ↦ non i j
  have ge : 0 ≤ ∑ i,∑ j,d i j := sum_nonneg fun i _ ↦ row i
  refine ⟨observed,id,by linarith,⟨?_,?_⟩⟩
  · intro e i j pi pj; rw [e,mul_zero] at id
    have r := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ row i)).mp id.symm i (mem_univ _)
    have h := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ non i j)).mp r j (mem_univ _)
    have z := (mul_eq_zero.mp h).resolve_left (mul_pos pi pj).ne'
    exact (mul_eq_zero.mp z).imp sub_eq_zero.mp sub_eq_zero.mp
  · intro flat; have zero i j : d i j=0 := by
      by_cases hi : p i=0; · simp [d,hi]
      by_cases hj : p j=0; · simp [d,hj]
      rcases flat i j (lt_of_le_of_ne (nn i) (Ne.symm hi))
          (lt_of_le_of_ne (nn j) (Ne.symm hj)) with h|h <;>
        simp [d,h]
    simp_rw [zero,sum_const_zero] at id; linarith

end MathlibExt.Probability.OverlappingQuorumDependence
