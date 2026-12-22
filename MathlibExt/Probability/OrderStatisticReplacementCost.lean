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

/-- **Replacement bill.** Given real weights $c_i$ and two samples $x$ and $y$, the bill is
the sum of $c_i$ over exactly the indices $i$ with $y_i \ne x_i$, regardless of the size or
direction of the change. The weights may be any real numbers here; `feasible` assumes them
nonnegative.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repetition and majority, pp. 22–23; §2.3.1, oracle sampling, p. 24. The source samples a
bounded oracle. These edit costs are for observed values after sampling and are introduced here.
-/
noncomputable def bill (c : I → ℝ) (x y : I → A) := ∑ i with y i ≠ x i,c i

/-- **Exact price feasibility by one-sided deletions.** Let $x$ be a sample indexed by a finite
set with values in a linear order, $v$ a proposed value, $l, h$ natural numbers, $c$
nonnegative real weights and $B$ a real budget. Let $L$ be the set of indices $i$ with
$x_i < v$ and $H$ the set with $v < x_i$. Then there is a sample $y$ with at most $l$ entries
below $v$, at most $h$ entries above $v$ and bill at most $B$ if and only if there are
$D \subseteq L$ and $U \subseteq H$ with $|L \setminus D| \le l$, $|H \setminus U| \le h$ and
$\sum_{i \in D} c_i + \sum_{i \in U} c_i \le B$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repetition and majority, pp. 22–23; §2.3.1, oracle sampling, p. 24. Vadhan uses
probabilistic repetition to reduce error. The two-sided deterministic budget-feasibility
criterion for a fixed observed sample is derived here. -/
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
  -- Construction: replace the purchased entries `D ∪ U` by `v` itself; editing ties never
  -- helps. For an ordinary single rank at most one side initially exceeds its tolerance.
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
