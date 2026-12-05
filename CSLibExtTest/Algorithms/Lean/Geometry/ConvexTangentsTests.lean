/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.ConvexTangents
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Cslib (FreeM)
open Cslib.Algorithms.Lean.Geometry

/-! # Convex polygon hypotheses and orientation queries -/

private def square : TangentPolygon ℚ 4 := #v[(0, 0), (2, 0), (2, 2), (0, 2)]
private def squareCW : TangentPolygon ℚ 4 := #v[(0, 0), (0, 2), (2, 2), (2, 0)]
private def bowtie : TangentPolygon ℚ 4 := #v[(0, 0), (2, 2), (2, 0), (0, 2)]
private def reflex : TangentPolygon ℚ 4 := #v[(0, 0), (4, 0), (1, 1), (0, 4)]
private def flat : TangentPolygon ℚ 4 := #v[(0, 0), (1, 0), (2, 0), (1, 2)]
private def duplicate : TangentPolygon ℚ 4 := #v[(0, 0), (2, 0), (2, 2), (2, 2)]
private def triangle : TangentPolygon ℚ 3 := #v[(0, 0), (1, 0), (0, 1)]

example : square.IsCyclicConvex ∧ squareCW.IsCyclicConvex ∧ triangle.IsCyclicConvex := by
  simp only [TangentPolygon.IsCyclicConvex, Function.Injective]
  decide +kernel

-- The first oriented edge of the crossing order has vertices on both sides.
example : ¬ bowtie.IsCyclicConvex := by
  intro h
  rcases h.2.2 with ccw | cw
  · have bad := ccw 0 2 (by decide) (by decide)
    exact (by decide +kernel : ¬ direction bowtie[0] bowtie[1] bowtie[2] < 0) bad
  · have bad := cw 0 3 (by decide) (by decide)
    exact (by decide +kernel : ¬ 0 < direction bowtie[0] bowtie[1] bowtie[3]) bad

-- An edge incident to the reflex vertex also has vertices on both sides.
example : ¬ reflex.IsCyclicConvex := by
  intro h
  rcases h.2.2 with ccw | cw
  · have bad := ccw 1 3 (by decide) (by decide)
    exact (by decide +kernel : ¬ direction reflex[1] reflex[2] reflex[3] < 0) bad
  · have bad := cw 1 0 (by decide) (by decide)
    exact (by decide +kernel : ¬ 0 < direction reflex[1] reflex[2] reflex[0]) bad

example : ¬ flat.IsCyclicConvex := by
  intro h
  rcases h.2.2 with ccw | cw
  · have bad := ccw 0 2 (by decide) (by decide)
    exact (by decide +kernel : ¬ direction flat[0] flat[1] flat[2] < 0) bad
  · have bad := cw 0 2 (by decide) (by decide)
    exact (by decide +kernel : ¬ 0 < direction flat[0] flat[1] flat[2]) bad

example : ¬ duplicate.IsCyclicConvex := by
  intro h
  have h23 : (2 : Fin 4) = 3 := h.2.1 rfl
  exact (by decide : (2 : Fin 4) ≠ 3) h23

private theorem square_exterior {p : ℚ × ℚ} (hp : 2 < p.1) : square.IsExterior p := by
  intro hmem
  have hconv : Convex ℚ {z : ℚ × ℚ | z.1 ≤ 2} :=
    convex_halfSpace_le (LinearMap.fst ℚ ℚ ℚ).isLinear 2
  have hsub : (Set.range fun i : Fin 4 ↦ square[i]) ⊆ {z : ℚ × ℚ | z.1 ≤ 2} := by
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> decide +kernel
  exact (not_le_of_gt hp) (convexHull_min hsub hconv hmem)

example : square.IsExterior (3, 1) := square_exterior (by decide)
example : square.IsExterior (3, 0) := square_exterior (by decide)

example : ¬ square.IsExterior (1, 1) := by
  intro h
  apply h
  have e : ((1 : ℚ), (1 : ℚ)) =
      (1 / 2 : ℚ) • ((0 : ℚ), (0 : ℚ)) + (1 / 2 : ℚ) • ((2 : ℚ), (2 : ℚ)) := by
    decide +kernel
  rw [e]
  exact convex_convexHull ℚ (Set.range fun i : Fin 4 ↦ square[i])
    (subset_convexHull ℚ _ ⟨0, rfl⟩) (subset_convexHull ℚ _ ⟨2, rfl⟩)
    (by norm_num) (by norm_num) (by norm_num)

-- The hypotheses of the wanted theorem are also satisfiable over the real numbers.
private noncomputable def realSquare : TangentPolygon ℝ 4 :=
  #v[(0, 0), (2, 0), (2, 2), (0, 2)]

example : realSquare.IsCyclicConvex ∧ realSquare.IsExterior (3, 1) := by
  constructor
  · refine ⟨by decide, ?_, Or.inl ?_⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [realSquare]
    · intro i j h₁ h₂
      fin_cases i <;> fin_cases j <;> simp_all [realSquare, direction, cross]
  · intro h
    have hsub : (Set.range fun i : Fin 4 ↦ realSquare[i]) ⊆ {z : ℝ × ℝ | z.1 ≤ 2} := by
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> norm_num [realSquare]
    have hconv : Convex ℝ {z : ℝ × ℝ | z.1 ≤ 2} :=
      convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ).isLinear 2
    have hbad : (3 : ℝ) ≤ 2 := convexHull_min hsub hconv h
    norm_num at hbad

-- This program only probes the oracle and the counter. It is not a tangent search.
private def probe : FreeM (TangentQuery 4) (Option (Fin 4 × Fin 4)) := do
  match ← FreeM.lift (.orient .query (.vertex 1) (.vertex 2)) with
  | .lt => pure none
  | .eq => pure (some (0, 3))
  | .gt => do
    match ← FreeM.lift (.orient .query (.vertex 2) (.vertex 3)) with
    | .lt => pure (some (2, 1))
    | _ => pure none

example : probe.eval (tangentOracle square (1, 1)) = none ∧
    probe.countQueries (tangentOracle square (1, 1)) = 1 := by decide +kernel

example : probe.eval (tangentOracle square (2, 3)) = some (0, 3) ∧
    probe.countQueries (tangentOracle square (2, 3)) = 1 := by decide +kernel

example : probe.eval (tangentOracle square (3, 1)) = some (2, 1) ∧
    probe.countQueries (tangentOracle square (3, 1)) = 2 := by decide +kernel

example : square.IsAnswer (3, 1) 2 1 ∧ squareCW.IsAnswer (3, 1) 2 3 ∧
    ¬ square.IsAnswer (3, 1) 1 2 ∧ ¬ square.IsAnswer (3, 1) 2 2 := by
  unfold TangentPolygon.IsAnswer TangentPolygon.SupportsLeft TangentPolygon.SupportsRight
  decide +kernel

-- Both endpoints of the side on the supporting line are valid representatives.
example : square.IsAnswer (3, 0) 2 0 ∧ square.IsAnswer (3, 0) 2 1 := by
  unfold TangentPolygon.IsAnswer TangentPolygon.SupportsLeft TangentPolygon.SupportsRight
  decide +kernel
