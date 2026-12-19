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
# Local noise contributions to an absorbing walk clock

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and transition matrices, pp. 35–36. Vadhan defines finite-walk hitting
times and transitions. The second-moment balance and support-sensitive variance ledger are proved
here.
-/

@[expose] public section
namespace MathlibExt.Probability.AbsorbingClockVarianceLedger
open Finset
variable {I : Type*} [Fintype I]

/-- **Continuation operator before absorption.** The unlisted row mass enters
a cemetery state whose remaining passage time is zero. Applying the operator to
a continuation value therefore sums only over transient successors.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and transition matrices, pp. 35–36. Vadhan models finite walks with
transition rows. The clock ends at the first exit from the retained states. -/
noncomputable def cont (P : I → I → ℝ) (f : I → ℝ) i := ∑ j, P i j * f j

/-- **Local contributions to absorption-time variance.** For a substochastic
transition table, assume finite first and second passage-time moments satisfying their
first-step equations. Let a nonnegative occupation vector solve the incoming-flow
equation from the specified start. The variance there is the sum of local continuation
variances weighted by occupations, counting the zero continuation at every killing
transition. It vanishes exactly when every possible continuation mean is identical at
each visited state. No invertibility hypothesis on the transient block is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and transition matrices, pp. 35–36. Vadhan studies finite walk matrices
and hitting times. The variance identity and exact zero criterion for the stopped clock are
proved here. -/
theorem ledger (P : I → I → ℝ) (nn : ∀ i j, 0 ≤ P i j) (cap : ∀ i, (∑ j, P i j) ≤ 1)
    [DecidableEq I] (s : I) (v h m : I → ℝ) (nv : ∀ i, 0 ≤ v i) (occ : ∀ j, v j =
      (if j = s then 1 else 0) + ∑ i, v i * P i j) (mean : ∀ i, h i = 1 + cont P h i)
    (raw : ∀ i, m i = 1 + 2 * cont P h i + cont P m i) :
    let a := cont P h; let d := fun i ↦ 1-∑ j,P i j
    let noise := fun i ↦ d i*(a i)^2+∑ j,P i j*(h j-a i)^2
    m s-(h s)^2=(∑ i,v i*noise i) ∧ (m s=(h s)^2 ↔ ∀ i,0<v i →
      (0<d i → a i=0) ∧ ∀ j,0<P i j → h j=a i) := by
  classical
  intro a d noise; let V := fun i ↦ m i-(h i)^2
  have loc i : noise i=cont P (fun j ↦ (h j)^2) i-(a i)^2 := by
    have cell j : P i j*(h j-a i)^2=P i j*(h j)^2-2*a i*(P i j*h j)+(a i)^2*P i j := by ring
    dsimp only [noise,d]; simp_rw [cell,sum_add_distrib,sum_sub_distrib,← mul_sum]
    change _+(_-2*a i*a i+_)=_; dsimp only [cont]; ring
  have bell i : V i-cont P V i=noise i := by
    rw [loc]; have cv : cont P V i=cont P m i-cont P (fun j ↦ (h j)^2) i := by
      dsimp [cont,V]; simp_rw [mul_sub,sum_sub_distrib]
    rw [cv]; dsimp only [V]; rw [mean i,raw i]; dsimp only [a]; ring
  have flux : (∑ i,v i*cont P V i)=∑ j,(v j-(if j=s then 1 else 0))*V j := by
    dsimp only [cont]; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro j _
    have balance : v j-(if j=s then 1 else 0)=∑ i,v i*P i j := by linarith only [occ j]
    rw [balance,sum_mul]; exact sum_congr rfl (fun i _ ↦ (mul_assoc ..).symm)
  have gap : V s=∑ i,v i*noise i := by
    simp_rw [← bell,mul_sub,sum_sub_distrib,flux,sub_mul,ite_mul,one_mul,zero_mul,
      sum_sub_distrib]; simp
  have n i : 0≤noise i := add_nonneg (mul_nonneg (sub_nonneg.mpr (cap i)) (sq_nonneg _))
    (sum_nonneg fun j _ ↦ mul_nonneg (nn i j) (sq_nonneg _))
  refine ⟨gap,?_⟩; rw [← sub_eq_zero]; change V s=0 ↔ _; rw [gap]; constructor
  · intro eq i pos; have van := (sum_eq_zero_iff_of_nonneg
       (fun i _ ↦ mul_nonneg (nv i) (n i))).mp eq i (mem_univ _)
    have zero := (mul_eq_zero.mp van).resolve_left pos.ne'; dsimp only [noise] at zero
    have parts := (add_eq_zero_iff_of_nonneg (mul_nonneg (sub_nonneg.mpr (cap i)) (sq_nonneg _))
      (sum_nonneg (fun j _ ↦ mul_nonneg (nn i j) (sq_nonneg _)))).mp zero
    refine ⟨fun p ↦ sq_eq_zero_iff.mp ((mul_eq_zero.mp parts.1).resolve_left p.ne'),?_⟩
    intro j p; have r := (sum_eq_zero_iff_of_nonneg
       (fun j _ ↦ mul_nonneg (nn i j) (sq_nonneg _))).mp parts.2 j (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp r).resolve_left p.ne'))
  · intro eq; apply sum_eq_zero; intro i _; by_cases z : v i=0; · rw [z,zero_mul]
    have conditions := eq i (lt_of_le_of_ne (nv i) (Ne.symm z))
    have first : d i*(a i)^2=0 := by
      by_cases p : 0<d i; · simp [conditions.1 p]
      rw [le_antisymm (le_of_not_gt p) (sub_nonneg.mpr (cap i)),zero_mul]
    have second j : P i j*(h j-a i)^2=0 := by
      by_cases p : 0<P i j; · simp [conditions.2 j p]
      rw [le_antisymm (le_of_not_gt p) (nn i j),zero_mul]
    simp [noise,first,second]

end MathlibExt.Probability.AbsorbingClockVarianceLedger
