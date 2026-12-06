/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.WellSeparatedPairDecomposition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Cslib.Algorithms.Lean.Geometry

namespace WellSeparatedPairDecompositionTest

variable {d : ℕ} {s : ℝ}

private theorem empty_input (hs : 0 < s) : IsWellSeparatedPairDecomposition s (∅ : Finset (EuclideanSpace ℝ (Fin d)))
    ∅ := by
  simpa [singletonPairCover_eq_empty (P := (∅ : Finset (EuclideanSpace ℝ (Fin d)))) (by simp)]
    using isWellSeparatedPairDecomposition_singletonPairCover (∅ : Finset (EuclideanSpace ℝ (Fin d))) hs

private theorem singleton_input (x : EuclideanSpace ℝ (Fin d)) (hs : 0 < s) :
    IsWellSeparatedPairDecomposition s {x} ∅ := by
  simpa [singletonPairCover_eq_empty (P := {x}) (by simp)] using
    isWellSeparatedPairDecomposition_singletonPairCover {x} hs

-- Two empty sides are allowed, even for an empty input; deleting the positivity check is not.
private theorem empty_block (hs : 0 < s) : IsWellSeparatedPairDecomposition s (∅ : Finset (EuclideanSpace ℝ (Fin d)))
    {s(∅, ∅)} := by
  apply isWellSeparatedPairDecomposition_iff.mpr
  refine ⟨hs, ?_, by simp⟩
  intro A B h
  rcases Sym2.eq_iff.mp (Finset.mem_singleton.mp h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact ⟨by simp, by simp, hs, by simp, 0, 0, 0, le_rfl, by simp, by simp, by simp⟩

private theorem zero_factor : ¬ IsWellSeparatedPairDecomposition 0 (∅ : Finset (EuclideanSpace ℝ (Fin d))) ∅ :=
  fun h => (lt_irrefl _ h.1)

private theorem no_diagonal (x : EuclideanSpace ℝ (Fin d)) (A B : Finset (EuclideanSpace ℝ (Fin d))) :
    s(x, x) ∉ crossPairs A B := by simp [mk_mem_crossPairs]

private abbrev Line := EuclideanSpace ℝ (Fin 1)
private noncomputable def pt (x : ℝ) : Line := WithLp.toLp 2 (fun _ => x)

private theorem dist_pt (x y : ℝ) : dist (pt x) (pt y) = |x - y| := by
  simp [EuclideanSpace.dist_eq, pt, Real.dist_eq, Real.sqrt_sq_eq_abs]

private theorem pt_inj {x y : ℝ} : pt x = pt y ↔ x = y :=
  ⟨fun e => congrArg (fun p : Line => p 0) e, congrArg pt⟩

-- The distance between the centers is three, but the gap is only one. Moreover, no larger
-- common radius can work: the first side has diameter two and the nearest input points are one apart.
private theorem gap_counterexample : ¬ IsWellSeparatedPair 2 {pt (-1), pt 1} {pt 2, pt 4} := by
  rintro ⟨_, _, a, b, r, _, ha, hb, hgap⟩
  have h₁ := Metric.mem_closedBall.mp (ha (show pt (-1) ∈ ({pt (-1), pt 1} : Finset _) by simp))
  have h₂ := ha (show pt 1 ∈ ({pt (-1), pt 1} : Finset _) by simp)
  have h₃ := hb (show pt 2 ∈ ({pt 2, pt 4} : Finset _) by simp)
  have hdiam := dist_triangle_right (pt (-1)) (pt 1) a
  have hnear := hgap _ h₂ _ h₃
  have h₂' := Metric.mem_closedBall.mp h₂
  norm_num [dist_pt] at hdiam hnear
  linarith

-- A nonsingleton left side gives a genuine positive-radius witness. Even at s=7 the two
-- radius-one balls centered at 0 and 9 meet the threshold, with equality at the nearest tips.
private theorem separated_cluster : IsWellSeparatedPair 7 {pt 0, pt 1} {pt 10} := by
  refine ⟨by norm_num, by simp [pt_inj], pt 0, pt 9, 1, by norm_num, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> norm_num [Metric.mem_closedBall, dist_pt]
  · intro x hx
    obtain rfl : x = pt 10 := Finset.mem_singleton.mp hx
    norm_num [Metric.mem_closedBall, dist_pt]
  · intro x hx y hy
    have hx' := Metric.mem_closedBall'.mp hx
    have hy' := Metric.mem_closedBall.mp hy
    have h := dist_triangle4 (pt 0) x y (pt 9)
    norm_num [dist_pt] at h ⊢
    linarith

private noncomputable abbrev points : Finset Line := {pt 0, pt 1, pt 10}
private noncomputable abbrev cluster : Finset Line := {pt 0, pt 1}
private noncomputable abbrev redundant := insert s(cluster, {pt 10}) (singletonPairCover points)

-- A block's pairs unfold to the cross-pairs of its sides outside the defining module.
private theorem blockPairs_cluster :
    blockPairs s(cluster, {pt 10}) = crossPairs cluster {pt 10} := by
  simp

private theorem redundant_valid : IsWellSeparatedPairDecomposition 1 points redundant := by
  apply (isWellSeparatedPairDecomposition_singletonPairCover points (by norm_num : (0 : ℝ) < 7)).insert
    (A := cluster) (B := {pt 10}) (by simp [cluster, points]) (by simp [points]) separated_cluster
    |>.mono (by norm_num) (by norm_num)

-- The two blocks really are distinct, both belong to the valid cover, and both contain {0,10}.
private theorem double_coverage :
    s(cluster, {pt 10}) ≠ s({pt 0}, {pt 10}) ∧
    s(cluster, {pt 10}) ∈ redundant ∧ s({pt 0}, {pt 10}) ∈ redundant ∧
    s(pt 0, pt 10) ∈ crossPairs cluster {pt 10} ∧ s(pt 0, pt 10) ∈ crossPairs {pt 0} {pt 10} := by
  refine ⟨?_, Finset.mem_insert_self .., Finset.mem_insert_of_mem ?_, ?_, ?_⟩
  · have h₁ : pt 1 ∈ cluster := by simp [cluster]
    intro eq
    rcases Sym2.eq_iff.mp eq with h | h <;> rw [h.1] at h₁ <;> norm_num [pt_inj] at h₁
  · exact mk_mem_singletonPairCover.mpr
      ⟨pt 0, by simp [points], pt 10, by simp [points], by norm_num [pt_inj], rfl, rfl⟩
  · simp [mk_mem_crossPairs, cluster, pt_inj]
  · simp [mk_mem_crossPairs, pt_inj]

-- Keeping only the cluster and the {0,10} singleton block loses {0,1} in either orientation.
private theorem missing_pair : ¬ IsWellSeparatedPairDecomposition 1 points
    {s(cluster, {pt 10}), s({pt 0}, {pt 10})} := by
  intro h
  obtain ⟨A, B, hb, hx, hy, -⟩ := h.exists_covering_pair (x := pt 0) (y := pt 1)
    (by simp [points]) (by simp [points]) (by norm_num [pt_inj])
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hb
  rcases hb with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    first | solve | norm_num [pt_inj] at hy | norm_num [pt_inj] at hx

end WellSeparatedPairDecompositionTest
