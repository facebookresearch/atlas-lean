/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.ConvexPolygonDistanceEnergy
import MathlibExt.Geometry.FiniteDistanceCounting
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the distance energy of convex polygons -/

open Finset
open MathlibExt.Geometry.ConvexPolygonDistanceEnergyErdosProblem94Wanted

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

-- Label the unit square cyclically, so opposite vertices differ by two in the label.
private def vertex (i : Fin 4) : Plane :=
  WithLp.toLp 2 (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] i)

private def squaredDistance (i j : Fin 4) : ℕ :=
  if i = j then 0 else if i.val + 2 = j.val ∨ j.val + 2 = i.val then 2 else 1

private theorem dist_vertex_sq (i j : Fin 4) :
    dist (vertex i) (vertex j) ^ 2 = squaredDistance i j := by
  rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  fin_cases i <;> fin_cases j <;>
    norm_num [vertex, squaredDistance, PiLp.toLp_apply, Fin.val_fin_lt, Matrix.cons_val]

private theorem dist_vertex (i j : Fin 4) :
    dist (vertex i) (vertex j) = Real.sqrt (squaredDistance i j) := by
  rw [← dist_vertex_sq, Real.sqrt_sq dist_nonneg]

private def vertexEmbedding : Fin 4 ↪ Plane := ⟨vertex, by
  intro i j heq
  by_contra hne
  have h := dist_vertex_sq i j
  rw [heq, dist_self] at h
  simp only [squaredDistance, ite_eq_right hne] at h
  split at h <;> norm_num at h⟩

private def square : Finset Plane := univ.map vertexEmbedding

private theorem sqrt_two_ne_one : Real.sqrt 2 ≠ 1 := by
  intro h
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [h] at hsq
  norm_num at hsq

-- Compute both distance fibers from the coordinates, without using the cubic bound.
open Classical in
example : ∑ u ∈ distanceSet square, (distanceMultiplicity square u : ℝ) ^ 2 = 20 := by
  have hset : distanceSet square = {1, Real.sqrt 2} := by
    rw [square, Finset.distanceSet_map_eq_image_filter_lt]
    ext u
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, j⟩, hij, rfl⟩
      change dist (vertex i) (vertex j) = 1 ∨ dist (vertex i) (vertex j) = Real.sqrt 2
      rw [dist_vertex, squaredDistance, ite_eq_right hij.ne]
      split <;> simp
    · rintro (rfl | rfl)
      · refine ⟨(0, 1), by decide, ?_⟩
        change dist (vertex 0) (vertex 1) = 1
        rw [dist_vertex]
        norm_num [squaredDistance]
      · refine ⟨(0, 2), by decide, ?_⟩
        change dist (vertex 0) (vertex 2) = Real.sqrt 2
        rw [dist_vertex]
        norm_num [squaredDistance]
  have edgeCount : distanceMultiplicity square 1 = 4 := by
    rw [square, Finset.distanceMultiplicity_map_eq_card_filter_lt]
    let edges : Finset (Fin 4 × Fin 4) := {(0, 1), (0, 3), (1, 2), (2, 3)}
    have he : edges.card = 4 := by decide
    refine (congrArg Finset.card ?_).trans he
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    change (i < j ∧ dist (vertex i) (vertex j) = 1) ↔ (i, j) ∈ edges
    rw [dist_vertex]
    fin_cases i <;> fin_cases j <;> norm_num [squaredDistance, edges, sqrt_two_ne_one]
  have diagonalCount : distanceMultiplicity square (Real.sqrt 2) = 2 := by
    rw [square, Finset.distanceMultiplicity_map_eq_card_filter_lt]
    let diagonals : Finset (Fin 4 × Fin 4) := {(0, 2), (1, 3)}
    have hd : diagonals.card = 2 := by decide
    refine (congrArg Finset.card ?_).trans hd
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    change (i < j ∧ dist (vertex i) (vertex j) = Real.sqrt 2) ↔ (i, j) ∈ diagonals
    rw [dist_vertex]
    fin_cases i <;> fin_cases j <;> norm_num [squaredDistance, diagonals, Ne.symm sqrt_two_ne_one]
  rw [hset, Finset.sum_insert (by simpa using (Ne.symm sqrt_two_ne_one)), Finset.sum_singleton,
    edgeCount, diagonalCount]
  norm_num

-- The existence statement is available as a theorem from the production module.
example : convexPositionDistanceEnergy := convexPositionDistanceEnergy_holds
