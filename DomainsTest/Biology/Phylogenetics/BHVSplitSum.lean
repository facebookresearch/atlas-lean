/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.BHVSplitSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Displacement tests for BHV tree space -/

open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted
open WantedExt.Biology.SplitSumWanted
open Cslib.Bioinformatics.Phylogenetics.Splits
open scoped Classical

namespace DomainsTest.Biology.Phylogenetics.BHVSplitSum

private def s : Finset (Fin 4) := {1, 2}
private def c : Finset (Fin 4) := {2, 3}

private lemma thick : IsThick 3 s := by unfold IsThick s; decide

private lemma conflict : ¬ Compatible s c := by unfold Compatible s c; decide

private noncomputable def oneEdge : TreeSpace 3 := by
  refine ⟨fun j => if j = c then 1 else 0, ?_, ?_, ?_⟩
  · intro j
    by_cases h : j = c <;> simp [h]
  · intro j p
    have e : j = c := by by_contra h; simp [h] at p
    subst j
    unfold IsThick c
    decide
  · intro i j p q
    have hi : i = c := by by_contra h; simp [h] at p
    have hj : j = c := by by_contra h; simp [h] at q
    subst i j
    exact Or.inr (Or.inl disjoint_compl_right)

private noncomputable def score (x : TreeSpace 3) : ℝ :=
  x.1 s - Real.sqrt (∑ j : Finset (Fin 4), if Compatible s j then 0 else x.1 j ^ 2)

private lemma score_one : score oneEdge = -1 := by
  have ne : s ≠ c := by unfold s c; decide
  have e : (∑ j : Finset (Fin 4), if Compatible s j then 0 else oneEdge.1 j ^ 2) = 1 := by
    rw [Finset.sum_eq_single c]
    · simp [oneEdge, conflict]
    · intro j _ hj; simp [oneEdge, hj]
    · simp
  rw [score, e]
  simp [oneEdge, ne]

-- Length two crosses the common face: a conflicting unit edge is replaced by s.
example : ∃ z : TreeSpace 3, 1 ≤ z.1 s ∧ z.1 c = 0 ∧
    ∀ y : TreeSpace 3, bhvDist z y ^ 2 ≤ bhvDist oneEdge y ^ 2 - 4 * score y := by
  obtain ⟨z, hz, bound⟩ := bhvDist_sq_shift s thick oneEdge 2 (by norm_num)
  change score z = score oneEdge + 2 at hz
  rw [score_one] at hz
  have h : 1 ≤ z.1 s := by
    unfold score at hz
    linarith [Real.sqrt_nonneg (∑ j : Finset (Fin 4), if Compatible s j then 0 else z.1 j ^ 2)]
  refine ⟨z, h, le_antisymm (le_of_not_gt fun p => conflict (z.2.2.2 s c (by linarith) p))
    (z.2.1 _), fun y => ?_⟩
  have b := bound y
  change bhvDist z y ^ 2 ≤ bhvDist oneEdge y ^ 2 + 2 * 2 * (score oneEdge - score y) + 2 ^ 2 at b
  rw [score_one] at b
  linarith only [b]

-- The boundary case t = 0 is allowed for every starting tree.
example (x : TreeSpace 3) : ∃ z, score z = score x ∧
    ∀ y, bhvDist z y ^ 2 ≤ bhvDist x y ^ 2 := by
  obtain ⟨z, hz, bound⟩ := bhvDist_sq_shift s thick x 0 le_rfl
  change score z = score x + 0 at hz
  exact ⟨z, hz.trans (add_zero _), fun y => by simpa using bound y⟩

end DomainsTest.Biology.Phylogenetics.BHVSplitSum
