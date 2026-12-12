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
# Priced replacement of an order statistic

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repetition and majority, pp. 22–23; §2.3.1, oracle sampling, p. 24. Vadhan controls the
outcomes of independent repetitions. These are deterministic edit budgets after the observations
are known; no independence or probability bound is assumed.
-/

@[expose] public section
namespace MathlibExt.Probability.OrderStatisticReplacementCost
open Finset
variable {I A : Type*} [Fintype I] [DecidableEq I] [LinearOrder A]

/-- **Occupy a specified rank.** With $l$ positions strictly before the desired slot
and $h$ strictly after it, at most $l$ sample entries may be below the proposed value and
at most $h$ above. When $l+h+1$ is the sample size this is exactly the usual rank predicate,
including ties. The counts also make sense as two independent tail tolerances.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repetition and majority, pp. 22–23; §2.3.1, oracle sampling, p. 24. Vadhan aggregates
repeated decisions. Here the aggregation is an order statistic of fixed data. -/
def atRank (x : I → A) (v : A) (l h : ℕ) := #{i | x i<v} ≤ l ∧ #{i | v<x i} ≤ h

/-- **Replacement bill.** Each changed observation incurs its nonnegative price exactly
once, regardless of the size or direction of the replacement. Unchanged observations are
not charged. The cost model does not resample any position.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repetition and majority, pp. 22–23; §2.3.1, oracle sampling, p. 24. The source samples a
bounded oracle. These edit costs are for observed values after sampling and are introduced here.
-/
noncomputable def bill (c : I → ℝ) (x y : I → A) := ∑ i with y i ≠ x i,c i

/-- **Exact price feasibility by one-sided deletions.** For a finite ordered sample,
nonnegative position costs, a proposed value and a budget, some edited sample attains the
rank predicate iff one can buy a subset on each strict side whose removal brings both
counts within tolerance. The total cost is the sum of the two subset prices. One may always
replace the purchased observations by the proposed value itself, and editing ties cannot
improve the optimum. For an ordinary single rank at most one side initially exceeds its
tolerance, so only that side ever needs paying for.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repetition and majority, pp. 22–23; §2.3.1, oracle sampling, p. 24. Vadhan uses
probabilistic repetition to reduce error. The two-sided deterministic optimal cost certificate
for a fixed observed sample is derived here. -/
theorem feasible (x : I → A) (v : A) (l h : ℕ) (c : I → ℝ) (pos : ∀ i, 0 ≤ c i) (B : ℝ) :
    let L := univ.filter (fun i ↦ x i<v); let H := univ.filter (fun i ↦ v<x i)
    (∃ y : I → A,atRank y v l h ∧ bill c x y ≤ B) ↔
      ∃ D ⊆ L, ∃ U ⊆ H,(L \ D).card ≤ l ∧ (H \ U).card ≤ h ∧
        (∑ i ∈ D,c i)+(∑ i ∈ U,c i) ≤ B := by
  classical
  intro L H
  have dis : Disjoint L H := disjoint_left.mpr (fun i hl hh ↦
    (not_lt_of_gt (mem_filter.mp hl).2) (mem_filter.mp hh).2)
  constructor
  · rintro ⟨y,rank,cost⟩; let M := univ.filter (fun i ↦ y i ≠ x i)
    refine ⟨L ∩ M,inter_subset_left,H ∩ M,inter_subset_left,?_,?_,?_⟩
    · apply le_trans (card_le_card ?_) rank.1; intro i hi
      obtain ⟨hl,n⟩ := mem_sdiff.mp hi; have e : y i=x i := by
        by_contra ne; exact n (mem_inter.mpr ⟨hl,mem_filter.mpr ⟨mem_univ _,ne⟩⟩)
      exact mem_filter.mpr ⟨mem_univ _,e ▸ (mem_filter.mp hl).2⟩
    · apply le_trans (card_le_card ?_) rank.2; intro i hi
      obtain ⟨hh,n⟩ := mem_sdiff.mp hi; have e : y i=x i := by
        by_contra ne; exact n (mem_inter.mpr ⟨hh,mem_filter.mpr ⟨mem_univ _,ne⟩⟩)
      exact mem_filter.mpr ⟨mem_univ _,e ▸ (mem_filter.mp hh).2⟩
    · rw [← sum_union (dis.mono inter_subset_left inter_subset_left)]
      exact (sum_le_sum_of_subset_of_nonneg (union_subset inter_subset_right inter_subset_right)
        (fun i _ _ ↦ pos i)).trans cost
  · rintro ⟨D,ds,U,us,lo,hi,budget⟩; let y := fun i ↦ if i ∈ D ∪ U then v else x i
    have du := dis.mono ds us
    refine ⟨y,⟨?_,?_⟩,?_⟩
    · refine (card_le_card ?_).trans lo; intro i m; have e := (mem_filter.mp m).2
      by_cases u : i ∈ D ∪ U
      · simp only [y,ite_eq_left u,lt_self_iff_false] at e
      · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,by simpa only [y,ite_eq_right u] using e⟩,
          fun d ↦ u (mem_union_left _ d)⟩
    · refine (card_le_card ?_).trans hi; intro i m; have e := (mem_filter.mp m).2
      by_cases u : i ∈ D ∪ U
      · simp only [y,ite_eq_left u,lt_self_iff_false] at e
      · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,by simpa only [y,ite_eq_right u] using e⟩,
          fun d ↦ u (mem_union_right _ d)⟩
    · rw [← sum_union du] at budget; apply le_trans _ budget
      apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ ↦ pos i)
      intro i m; have diff := (mem_filter.mp m).2; by_contra no; exact diff (ite_eq_right no)

end MathlibExt.Probability.OrderStatisticReplacementCost
