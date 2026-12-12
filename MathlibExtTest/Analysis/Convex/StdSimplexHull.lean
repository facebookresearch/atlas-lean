/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Convex.StdSimplexHull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Extreme
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Hulls and simplices on small instances. The midpoint of the two basis vectors of `ℝ²` lies in
their convex hull, the segment between them, and in the standard simplex, but it is not a
vertex and not an extreme point of the simplex, so the set of vertices differs from its hull. A
vector with a negative coordinate and one whose coordinates do not sum to `1` are rejected. A
three-coordinate mixture is placed in the hull of the three basis vectors through
`convexHull_range_single_eq_range_weights`. -/

@[expose] public section

open Set Convexity MathlibExt.Analysis.Convex.StdSimplexHull

namespace MathlibExtTest.Analysis.Convex.StdSimplexHull

/-- The weight vectors of the standard simplex on `ι`, as a set of vectors. -/
abbrev simplex (ι : Type) [Fintype ι] : Set (ι → ℝ) :=
  range (fun t : StdSimplex ℝ ι => ⇑t.weights)

/-- The vertices `Pi.single i 1` of the standard simplex on `ι`. -/
abbrev vertices (ι : Type) [DecidableEq ι] : Set (ι → ℝ) :=
  range (fun i : ι => (Pi.single i 1 : ι → ℝ))

/-- The midpoint `(1/2, 1/2)` of the two basis vectors of `ℝ²`. -/
noncomputable abbrev mid : Fin 2 → ℝ := ![1 / 2, 1 / 2]

theorem mid_eq : mid = (1 / 2 : ℝ) • Pi.single 0 1 + (1 / 2 : ℝ) • Pi.single 1 1 := by
  ext i
  fin_cases i <;> simp

/-- Warm-up: the midpoint lies in the convex hull of the two basis vectors, which
`convexHull_pair` identifies with the segment between them. -/
theorem mid_mem_convexHull_pair :
    mid ∈ convexHull ℝ {(Pi.single 0 1 : Fin 2 → ℝ), Pi.single 1 1} := by
  rw [convexHull_pair]
  exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, mid_eq.symm⟩

/-- The midpoint is a point of the standard simplex. -/
theorem mid_mem_simplex : mid ∈ simplex (Fin 2) := by
  rw [mem_range_weights_iff]
  exact ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩

/-- The midpoint is not a vertex. -/
theorem mid_not_mem_vertices : mid ∉ vertices (Fin 2) := by
  rintro ⟨i, hi⟩
  have h0 := congrFun hi 0
  have h1 := congrFun hi 1
  fin_cases i <;> simp at h0 h1

/-- The set of vertices differs from its convex hull, the standard simplex. -/
theorem vertices_ne_convexHull : vertices (Fin 2) ≠ convexHull ℝ (vertices (Fin 2)) := by
  intro h
  apply mid_not_mem_vertices
  rw [h, convexHull_range_single_eq_range_weights]
  exact mid_mem_simplex

/-- The midpoint is a non-vertex mixture: it lies in the open segment between the two basis
vectors, which are distinct points of the simplex, so it is not an extreme point. -/
theorem mid_not_mem_extremePoints : mid ∉ (simplex (Fin 2)).extremePoints ℝ := by
  intro h
  have he0 : (Pi.single 0 1 : Fin 2 → ℝ) ∈ simplex (Fin 2) := by
    change _ ∈ range (fun t : StdSimplex ℝ (Fin 2) => ⇑t.weights)
    rw [← convexHull_range_single_eq_range_weights]
    exact subset_convexHull ℝ _ ⟨0, rfl⟩
  have he1 : (Pi.single 1 1 : Fin 2 → ℝ) ∈ simplex (Fin 2) := by
    change _ ∈ range (fun t : StdSimplex ℝ (Fin 2) => ⇑t.weights)
    rw [← convexHull_range_single_eq_range_weights]
    exact subset_convexHull ℝ _ ⟨1, rfl⟩
  have hseg : mid ∈ openSegment ℝ (Pi.single 0 1) (Pi.single 1 1) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, mid_eq.symm⟩
  have := h.2 he0 he1 hseg
  have h0 := congrFun this 0
  norm_num at h0

/-- A vector with a negative coordinate is rejected. -/
theorem negative_not_mem_simplex : (![2, -1] : Fin 2 → ℝ) ∉ simplex (Fin 2) := by
  rw [mem_range_weights_iff]
  rintro ⟨h, -⟩
  have := h 1
  norm_num at this

/-- A nonnegative vector whose coordinates do not sum to `1` is rejected. -/
theorem nonsumming_not_mem_simplex : (![1 / 2, 1 / 4] : Fin 2 → ℝ) ∉ simplex (Fin 2) := by
  rw [mem_range_weights_iff]
  rintro ⟨-, h⟩
  simp [Fin.sum_univ_two] at h
  norm_num at h

/-- Transfer: the mixture `(1/2, 1/3, 1/6)` lies in the convex hull of the three basis
vectors of `ℝ³`. -/
theorem mixture_three_mem_convexHull :
    (![1 / 2, 1 / 3, 1 / 6] : Fin 3 → ℝ) ∈ convexHull ℝ (vertices (Fin 3)) := by
  rw [convexHull_range_single_eq_range_weights, mem_range_weights_iff]
  refine ⟨fun i => by fin_cases i <;> norm_num, ?_⟩
  simp [Fin.sum_univ_three]
  norm_num

end MathlibExtTest.Analysis.Convex.StdSimplexHull
