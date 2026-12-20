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
# Testing independence by crossing two copies

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan defines statistical distance and gives data
processing. This crossed-copy experiment and its exact minor deficit are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.CrossedCopyIndependenceDistance
open Finset
variable {A B : Type*} [Fintype A] [Fintype B]

/-- **Crossing discrepancy for two labeled samples.** Subtract the mass obtained by
exchanging the two second coordinates from the uncrossed mass. These differences are exactly
the rectangular two-by-two minors of the joint probability table, including zero whenever
one of the two coordinates repeats.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan compares finite laws by statistical
distance. The two-copy crossed experiment is local. -/
noncomputable def minor (p : A → B → ℝ) (i : A) (j : B) (k : A) (l : B) :=
  p i j*p k l-p i l*p k j

/-- **Distance of one observed pair from independent marginals.** Sum half the absolute
difference between the joint table and the product of its row and column masses. This
definition represents a statistical distance when the table is nonnegative and normalized.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. The source gives the half-norm characterization.
This specialization uses the two marginals of a single table. -/
noncomputable def defect (p : A → B → ℝ) :=
  (∑ i, ∑ j, |p i j-(∑ l,p i l)*(∑ k,p k j)|)/2

/-- **Independent-copy crossing test and sharp marginalization gap.** On finite alphabets
with a real table `p` of total mass $1$, let `D` be half the sum of the absolute minors, the
half $\ell^1$ distance between the tables `p i j * p k l` and `p i l * p k j`; for a joint
probability table this is the variation distance obtained by crossing the second coordinates of
two independent pairs. Then `D` dominates `defect p`, and `D = 0` exactly when every cell equals
the product of its row and column masses. The gap `D - defect p` equals the sum over cells
`(i, j)` of the smaller of `pos i j` and `neg i j`, the sums over `k, l` of the positive and of
the negative parts of `minor p i j k l`. Only total normalization is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Lemma 6.3 gives data processing for statistical
distance. The crossed-copy identity and exact local cancellation loss are derived here. -/
theorem crossing (p : A → B → ℝ) (unit : (∑ i, ∑ j, p i j) = 1) :
    let D := (∑ i, ∑ j, ∑ k, ∑ l,|minor p i j k l|)/2
    let pos := fun i j ↦ ∑ k, ∑ l,max (minor p i j k l) 0
    let neg := fun i j ↦ ∑ k, ∑ l,max (-(minor p i j k l)) 0
    D-defect p = (∑ i, ∑ j,min (pos i j) (neg i j)) ∧ defect p ≤ D ∧
      (D=0 ↔ ∀ i j,p i j=(∑ l,p i l)*(∑ k,p k j)) := by
  intro D pos neg
  have signed i j : (∑ k, ∑ l,minor p i j k l)=p i j-(∑ l,p i l)*(∑ k,p k j) := by
    unfold minor; simp_rw [sum_sub_distrib,← mul_sum,← sum_mul,unit,mul_one]; rw [mul_sum]
  have aa (z : ℝ) : |z|=max z 0 + max (-z) 0 := by
    rcases le_total 0 z with h|h <;> simp [abs_of_nonneg,abs_of_nonpos,h]
  have ss (z : ℝ) : z=max z 0 - max (-z) 0 := by rcases le_total 0 z with h|h <;> grind
  have absSum i j : (∑ k, ∑ l,|minor p i j k l|)=pos i j+neg i j := by
    simp_rw [aa,sum_add_distrib]; rfl
  have sig i j : p i j-(∑ l,p i l)*(∑ k,p k j)=pos i j-neg i j := by
    rw [← signed]; dsimp [pos,neg]; simp_rw [← sum_sub_distrib,← ss]
  have e : D-defect p=∑ i, ∑ j,min (pos i j) (neg i j) := by
    dsimp only [D,defect]; simp_rw [absSum,sig]; rw [← sub_div,← sum_sub_distrib]
    apply (div_eq_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
    rw [sum_mul]; apply sum_congr rfl; intro i _; rw [← sum_sub_distrib,sum_mul]
    apply sum_congr rfl; intro j _
    rcases le_total (pos i j) (neg i j) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have nn i j : 0 ≤ min (pos i j) (neg i j) := le_min
    (sum_nonneg fun k _ ↦ sum_nonneg fun l _ ↦ le_max_right _ _)
    (sum_nonneg fun k _ ↦ sum_nonneg fun l _ ↦ le_max_right _ _)
  have bound := sub_nonneg.mp (e ▸ sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ nn i j)
  refine ⟨e,bound,?_⟩; constructor
  · intro z i j
    have dz : defect p=0 := le_antisymm (bound.trans_eq z)
      (div_nonneg (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ abs_nonneg _) (by norm_num))
    have total : (∑ i, ∑ j, |p i j-(∑ l,p i l)*(∑ k,p k j)|)=0 := by unfold defect at dz; linarith
    have row := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ sum_nonneg fun j _ ↦ abs_nonneg _)).mp
      total i (mem_univ _)
    have cell := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ abs_nonneg _)).mp row j (mem_univ _)
    exact sub_eq_zero.mp (abs_eq_zero.mp cell)
  · intro independent; have zero i j k l : minor p i j k l=0 := by
      unfold minor; rw [independent i j,independent k l,independent i l,independent k j]; ring
    simp [D,zero]

end MathlibExt.Probability.CrossedCopyIndependenceDistance
