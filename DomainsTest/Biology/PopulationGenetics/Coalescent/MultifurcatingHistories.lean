/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories
import Mathlib.Tactic.NormNum

/-!
# Tests for labeled histories of at-most-r-furcating trees

Labeled topologies on four leaves (the balanced tree and the caterpillar) and the star tree on
three leaves, and a family of clusters that is no labeled topology; the number of labeled
histories of each tree from its internal nodes; values of `A_r(n)` from Table 1 of Dickey and
Rosenberg (`A₂(4) = 18`, `A₃(4) = 28`, `A₄(4) = 29`, `A₃(5) = 320`) and of `S_r(n)` from their
Table 2 (`S₃(2) = 1`, `S₃(3) = 4`), computed with the recursions.
-/

@[expose] public section

open Finset
open scoped Nat

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories

open Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories

/-! ### Labeled topologies -/

/-- The balanced tree `((0, 1), (2, 3))`, by its clusters. -/
def balanced : Finset (Finset (Fin 4)) := {univ, {0, 1}, {2, 3}, {0}, {1}, {2}, {3}}

/-- The caterpillar `(((0, 1), 2), 3)`, by its clusters. -/
def caterpillar : Finset (Finset (Fin 4)) := {univ, {0, 1, 2}, {0, 1}, {0}, {1}, {2}, {3}}

/-- The star tree on three leaves: a root with three leaf children. -/
def star : Finset (Finset (Fin 3)) := {univ, {0}, {1}, {2}}

theorem isLabeledTopology_balanced : IsLabeledTopology balanced := by decide

theorem isLabeledTopology_caterpillar : IsLabeledTopology caterpillar := by decide

theorem isLabeledTopology_star : IsLabeledTopology star := by decide

/-- Two overlapping clusters `{0, 1}` and `{1, 2}` are not the clusters of a tree. -/
example :
    ¬ IsLabeledTopology ({univ, {0, 1}, {1, 2}, {0}, {1}, {2}} : Finset (Finset (Fin 3))) := by
  decide

/-- A family without the root is not a labeled topology. -/
example : ¬ IsLabeledTopology ({{0, 1}, {0}, {1}, {2}} : Finset (Finset (Fin 3))) := by decide

/-- The internal nodes of the balanced tree are the root and its two cherries. -/
example : internalNodes balanced = {univ, {0, 1}, {2, 3}} := by decide

/-- Every internal node of the star tree, its root, has at least two children. -/
example : 2 ≤ #(children star univ) :=
  two_le_card_children isLabeledTopology_star (by decide)

/-! ### Labeled histories of a fixed topology -/

/-- The balanced tree has `3! / (3 · 1 · 1) = 2` labeled histories: its two cherries merge in
either order. -/
theorem card_labeledHistories_balanced : #(labeledHistories balanced) = 2 := by
  have h := card_labeledHistories_mul_prod isLabeledTopology_balanced
  have hprod : ∏ v ∈ internalNodes balanced, subtreeInternalCount balanced v = 3 := by decide
  have hcard : #(internalNodes balanced) = 3 := by decide
  rw [hprod, hcard] at h
  simp [Nat.factorial] at h
  omega

/-- The caterpillar has `3! / (3 · 2 · 1) = 1` labeled history. -/
theorem card_labeledHistories_caterpillar : #(labeledHistories caterpillar) = 1 := by
  have h := card_labeledHistories_mul_prod isLabeledTopology_caterpillar
  have hprod : ∏ v ∈ internalNodes caterpillar, subtreeInternalCount caterpillar v = 6 := by
    decide
  have hcard : #(internalNodes caterpillar) = 3 := by decide
  rw [hprod, hcard] at h
  simp [Nat.factorial] at h
  omega

/-- The quotient form, on the balanced tree. -/
example : (#(labeledHistories balanced) : ℚ) = 3 ! / 3 := by
  rw [card_labeledHistories_eq_div isLabeledTopology_balanced]
  have hprod : ∏ v ∈ internalNodes balanced, (subtreeInternalCount balanced v : ℚ) = 3 := by
    exact_mod_cast (show ∏ v ∈ internalNodes balanced, subtreeInternalCount balanced v = 3 by
      decide)
  have hcard : #(internalNodes balanced) = 3 := by decide
  rw [hprod, hcard]

/-! ### The total number of labeled histories, `A_r(n)` -/

theorem totalLabeledHistories_two {r : ℕ} (hr : 2 ≤ r) : totalLabeledHistories r 2 = 1 := by
  rw [totalLabeledHistories_eq_sum r le_rfl, min_eq_left hr, Icc_self, sum_singleton,
    Nat.choose_self, totalLabeledHistories_one]

theorem totalLabeledHistories_two_three : totalLabeledHistories 2 3 = 3 := by
  rw [totalLabeledHistories_eq_sum 2 (by norm_num), show Icc 2 (min 3 2) = {2} by decide,
    sum_singleton, totalLabeledHistories_two le_rfl]
  decide

theorem totalLabeledHistories_three {r : ℕ} (hr : 3 ≤ r) : totalLabeledHistories r 3 = 4 := by
  rw [totalLabeledHistories_eq_sum r (by norm_num), min_eq_left hr,
    show Icc 2 3 = {2, 3} by decide, sum_pair (by norm_num), totalLabeledHistories_two (by omega),
    totalLabeledHistories_one]
  decide

/-- `A₂(4) = 18`. -/
example : totalLabeledHistories 2 4 = 18 := by
  rw [totalLabeledHistories_eq_sum 2 (by norm_num), show Icc 2 (min 4 2) = {2} by decide,
    sum_singleton, totalLabeledHistories_two_three]
  decide

/-- `A₃(4) = 28`. -/
theorem totalLabeledHistories_three_four : totalLabeledHistories 3 4 = 28 := by
  rw [totalLabeledHistories_eq_sum 3 (by norm_num), show Icc 2 (min 4 3) = {2, 3} by decide,
    sum_pair (by norm_num), totalLabeledHistories_three le_rfl,
    totalLabeledHistories_two (by norm_num)]
  decide

/-- `A₄(4) = 29`. -/
example : totalLabeledHistories 4 4 = 29 := by
  rw [totalLabeledHistories_eq_sum 4 (by norm_num), show Icc 2 (min 4 4) = {2, 3, 4} by decide,
    sum_insert (by decide), sum_pair (by norm_num), totalLabeledHistories_three (by norm_num),
    totalLabeledHistories_two (by norm_num), totalLabeledHistories_one]
  decide

/-- `A₃(5) = 320`. -/
example : totalLabeledHistories 3 5 = 320 := by
  rw [totalLabeledHistories_eq_sum 3 (by norm_num), show Icc 2 (min 5 3) = {2, 3} by decide,
    sum_pair (by norm_num), totalLabeledHistories_three_four, totalLabeledHistories_three le_rfl]
  decide

/-! ### The total number of tie-permitting labeled histories, `S_r(n)` -/

/-- An event with one merger of two lineages. -/
def pairMerger : Icc 2 3 → ℕ := fun j => if (j : ℕ) = 2 then 1 else 0

/-- An event with one merger of three lineages. -/
def tripleMerger : Icc 2 3 → ℕ := fun j => if (j : ℕ) = 3 then 1 else 0

/-- `S₃(2) = 1`. -/
theorem totalTiePermittingHistories_three_two : totalTiePermittingHistories 3 2 = 1 := by
  have h := totalTiePermittingHistories_eq_sum 3 (le_refl 2)
  have hs : ((Fintype.piFinset fun _ : Icc 2 3 => range (2 + 1)).filter fun x =>
      2 ≤ ∑ j : Icc 2 3, (j : ℕ) * x j ∧ ∑ j : Icc 2 3, (j : ℕ) * x j ≤ 2) = {pairMerger} := by
    decide
  have e1 : ∑ j : Icc 2 3, (j : ℕ) * pairMerger j = 2 := by decide
  have e2 : ∑ j : Icc 2 3, ((j : ℕ) - 1) * pairMerger j = 1 := by decide
  have e3 : ∏ j : Icc 2 3, (((j : ℕ)! : ℚ) ^ pairMerger j * ((pairMerger j)! : ℚ)) = 2 := by
    exact_mod_cast (show (∏ j : Icc 2 3, ((j : ℕ)! ^ pairMerger j * (pairMerger j)!) : ℕ) = 2 by
      decide)
  rw [hs, sum_singleton, e1, e2, e3, totalTiePermittingHistories_one] at h
  norm_num [Nat.factorial] at h
  exact_mod_cast h

/-- `S₃(3) = 4`: the most recent event merges two of the three lineages (three ways, and then
one history) or all three at once (one way). -/
example : totalTiePermittingHistories 3 3 = 4 := by
  have h := totalTiePermittingHistories_eq_sum 3 (by norm_num : 2 ≤ 3)
  have hs : ((Fintype.piFinset fun _ : Icc 2 3 => range (3 + 1)).filter fun x =>
      2 ≤ ∑ j : Icc 2 3, (j : ℕ) * x j ∧ ∑ j : Icc 2 3, (j : ℕ) * x j ≤ 3) =
        {pairMerger, tripleMerger} := by
    decide
  have e1 : ∑ j : Icc 2 3, (j : ℕ) * pairMerger j = 2 := by decide
  have e2 : ∑ j : Icc 2 3, ((j : ℕ) - 1) * pairMerger j = 1 := by decide
  have e3 : ∏ j : Icc 2 3, (((j : ℕ)! : ℚ) ^ pairMerger j * ((pairMerger j)! : ℚ)) = 2 := by
    exact_mod_cast (show (∏ j : Icc 2 3, ((j : ℕ)! ^ pairMerger j * (pairMerger j)!) : ℕ) = 2 by
      decide)
  have f1 : ∑ j : Icc 2 3, (j : ℕ) * tripleMerger j = 3 := by decide
  have f2 : ∑ j : Icc 2 3, ((j : ℕ) - 1) * tripleMerger j = 2 := by decide
  have f3 : ∏ j : Icc 2 3, (((j : ℕ)! : ℚ) ^ tripleMerger j * ((tripleMerger j)! : ℚ)) = 6 := by
    exact_mod_cast (show (∏ j : Icc 2 3, ((j : ℕ)! ^ tripleMerger j * (tripleMerger j)!) : ℕ) =
      6 by decide)
  rw [hs, sum_pair (by decide), e1, e2, e3, f1, f2, f3, totalTiePermittingHistories_three_two,
    totalTiePermittingHistories_one] at h
  norm_num [Nat.factorial] at h
  exact_mod_cast h

/-- The three statements of the page together. -/
example (r : ℕ) : totalLabeledHistories r 1 = 1 ∧ totalTiePermittingHistories r 1 = 1 :=
  ⟨(labeledHistories_atMostFurcating r).1.1, (labeledHistories_atMostFurcating r).2.2.1⟩

end DomainsTest.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories
