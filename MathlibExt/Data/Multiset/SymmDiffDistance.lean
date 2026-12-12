/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Monoid.Multiset
public import Mathlib.Topology.MetricSpace.Defs

/-! # Symmetric-difference distance between finite multisets -/

@[expose] public section

namespace Multiset

variable {α : Type*} [DecidableEq α]

/-- The symmetric-difference distance of finite multisets `s` and `t` over a type with decidable
 equality is the sum of the cardinalities of the two truncated multiset differences. Thus a
 surplus of `k` copies in either direction contributes `k`, not one.
Sources: Maxfield, Xu and Ané, *A Dissimilarity Measure for Semidirected Networks*, Def. 14. -/
def symmDiffDistance (s t : Multiset α) : ℕ := (s - t).card + (t - s).card

/-- For finite multisets over a type with decidable equality, symmetric-difference distance
 vanishes exactly when the multisets agree, including multiplicities.
Sources: Maxfield, Xu and Ané, *A Dissimilarity Measure for Semidirected Networks*, Thm. 2. -/
@[simp] theorem symmDiffDistance_eq_zero {s t : Multiset α} :
    symmDiffDistance s t = 0 ↔ s = t := by
  simp only [symmDiffDistance, Nat.add_eq_zero_iff, card_eq_zero, tsub_eq_zero_iff_le]
  exact le_antisymm_iff.symm

/-- Symmetric-difference distance is unchanged when the two finite multisets over a type with
 decidable equality are interchanged.
Sources: Maxfield, Xu and Ané, *A Dissimilarity Measure for Semidirected Networks*, Thm. 2. -/
theorem symmDiffDistance_comm (s t : Multiset α) :
    symmDiffDistance s t = symmDiffDistance t s := Nat.add_comm ..

/-- The size of the symmetric difference of two finite multisets is at most the sum of their
 symmetric-difference distances through any third multiset over the same decidable-equality type.
Sources: Maxfield, Xu and Ané, *A Dissimilarity Measure for Semidirected Networks*, Thm. 2. -/
theorem symmDiffDistance_triangle (s t u : Multiset α) :
    symmDiffDistance s u ≤ symmDiffDistance s t + symmDiffDistance t u := by
  have leg (a b c : Multiset α) : (a - c).card ≤ (a - b).card + (b - c).card := by
    rw [← card_add]
    apply card_le_card
    refine le_iff_count.mpr fun x => ?_
    simp only [count_sub, count_add]
    omega
  have h₁ := leg s t u
  have h₂ := leg u t s
  unfold symmDiffDistance
  omega

/-- For a decidable-equality type the symmetric-difference metric on its finite multisets has
 real distance given by casting the natural-valued symmetric-difference cardinality.
Sources: Maxfield, Xu and Ané, *A Dissimilarity Measure for Semidirected Networks*, Theorem 2
 (multiset part). -/
@[instance_reducible] noncomputable def symmDiffMetric : MetricSpace (Multiset α) where
  dist s t := (symmDiffDistance s t : ℝ)
  dist_self s := by simp
  dist_comm s t := by rw [symmDiffDistance_comm]
  dist_triangle s t u := by exact_mod_cast symmDiffDistance_triangle s t u
  eq_of_dist_eq_zero := by
    intro s t h
    exact symmDiffDistance_eq_zero.mp (by exact_mod_cast h)

end Multiset
