/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Metric

/-!
# Distance energy for a pair of points

Two distinct points of a metric space determine exactly one unordered pair at their only distance.
-/

open Finset

open Classical in
/-- **Distance energy of two distinct points.** The sum of squared unordered-pair distance
multiplicities of a two-point set in a metric space is one. -/
public theorem sum_sq_distanceMultiplicity_pair {X : Type*} [MetricSpace X] {x y : X}
    (hxy : x ≠ y) :
    ∑ u ∈ distanceSet ({x, y} : Finset X), (distanceMultiplicity ({x, y} : Finset X) u : ℝ) ^ 2 =
      1 := by
  classical
  have hoff : ({x, y} : Finset X).offDiag = {(x, y), (y, x)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    aesop
  have hdist : distanceSet ({x, y} : Finset X) = {dist x y} := by
    rw [distanceSet, hoff, Finset.image_insert, Finset.image_singleton, dist_comm y x]
    simp
  have hmult : distanceMultiplicity ({x, y} : Finset X) (dist x y) = 1 := by
    rw [distanceMultiplicity, hoff]
    have hfilter : ({(x, y), (y, x)} : Finset (X × X)).filter
        (fun p ↦ dist p.1 p.2 = dist x y) = {(x, y), (y, x)} := by
      refine Finset.filter_true_of_mem fun p hp ↦ ?_
      rcases Finset.mem_insert.mp hp with rfl | hp
      · rfl
      · rw [Finset.mem_singleton.mp hp, dist_comm]
    rw [hfilter, Finset.card_pair (fun h ↦ hxy (congrArg Prod.fst h))]
  simp [hdist, hmult]
