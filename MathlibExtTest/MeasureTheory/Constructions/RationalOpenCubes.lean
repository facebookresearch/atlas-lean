/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Constructions.RationalOpenCubes

open Set

-- Empty families cover the empty open set, in every dimension.
example (n : ℕ) : ∃ C ⊆ Real.rationalOpenCubes n, C.Countable ∧ (∅ : Set (Fin n → ℝ)) = ⋃₀ C :=
  Real.isOpen_iff_countable_union_rationalOpenCubes.mp isOpen_empty

-- In dimension zero a positive-radius cube is the one-point space.
example : (univ : Set (Fin 0 → ℝ)) ∈ Real.rationalOpenCubes 0 := by
  refine Real.mem_rationalOpenCubes_iff.mpr ⟨fun i ↦ Fin.elim0 i, 1, by norm_num, ?_⟩
  ext x
  simp

-- For the empty open set, use both the countability of the basis in the plane and
-- the converse direction of the union criterion with an empty family.
example : (Real.rationalOpenCubes 2).Countable := Real.countable_rationalOpenCubes 2

example : IsOpen (∅ : Set (Fin 2 → ℝ)) :=
  Real.isOpen_iff_countable_union_rationalOpenCubes.mpr ⟨∅, empty_subset _, countable_empty, by simp⟩

-- At a point of the planar unit ball, the basis supplies a rational cube staying in the ball.
example : ∃ C ∈ Real.rationalOpenCubes 2, (0 : Fin 2 → ℝ) ∈ C ∧ C ⊆ Metric.ball 0 1 :=
  (Real.isTopologicalBasis_rationalOpenCubes 2).exists_subset_of_mem_open
    (Metric.mem_ball_self (by norm_num)) Metric.isOpen_ball

-- Read the coordinate intervals back from a rational cube, in the forward direction of the iff.
example : ∃ (c : Fin 2 → ℚ) (r : ℚ), 0 < r ∧
    Metric.ball (0 : Fin 2 → ℝ) 1 = univ.pi (fun i ↦ Ioo ((c i : ℝ) - r) ((c i : ℝ) + r)) := by
  apply Real.mem_rationalOpenCubes_iff.mp
  refine ⟨(fun _ ↦ 0, ⟨1, by norm_num⟩), ?_⟩
  simp [Pi.zero_def]

-- The generated σ-algebra recognizes, for instance, the disk rather than only rational squares.
example : @MeasurableSet (Fin 2 → ℝ) (MeasurableSpace.generateFrom (Real.rationalOpenCubes 2))
    {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 < 1} := by
  rw [← Real.borel_eq_generateFrom_rationalOpenCubes]
  apply MeasurableSpace.measurableSet_generateFrom
  exact isOpen_lt (f := fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2)
    (g := fun _ ↦ 1) (by fun_prop) continuous_const

-- In two dimensions the common radius gives a square, not an arbitrary rectangle.
example : (univ.pi fun _ : Fin 2 ↦ Ioo (-1 : ℝ) 1) ∈ Real.rationalOpenCubes 2 := by
  refine Real.mem_rationalOpenCubes_iff.mpr ⟨fun _ ↦ 0, 1, by norm_num, ?_⟩
  simp
