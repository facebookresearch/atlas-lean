/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.NeumannCylinder
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Tests for weak derivatives on space-time cylinders
-/

open MeasureTheory Set

@[expose] public section

namespace MathlibExtTest.Analysis.PDE.NeumannCylinder

open MathlibExt.Analysis.PDE.NeumannCylinder

/-- The open unit ball of `ℝ³` is a smooth bounded domain. -/
example : IsSmoothBoundedDomain (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  isSmoothBoundedDomain_ball

/-- The empty set is not a smooth bounded domain (a domain is nonempty). -/
example : ¬ IsSmoothBoundedDomain (∅ : Set (EuclideanSpace ℝ (Fin 3))) :=
  fun h => Set.not_nonempty_empty h.isConnected.nonempty

/-- The whole space is not a smooth bounded domain (it is unbounded). -/
example : ¬ IsSmoothBoundedDomain (univ : Set (EuclideanSpace ℝ (Fin 3))) :=
  fun h => NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin 3)) h.isBounded

/-- The zero function is a space-time test function supported in any set, even the empty set. -/
example : IsSpaceTimeTestFunction (∅ : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) 0 :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

/-- A nonzero constant has noncompact support, so it is not a space-time test function. -/
example : ¬ IsSpaceTimeTestFunction (univ : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) (fun _ => 1) := by
  rintro ⟨-, h, -⟩
  have hc : IsCompact (univ : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) := by
    simpa [HasCompactSupport, tsupport, Function.support] using h
  exact noncompact_univ _ hc

/-- The cylinder contains interior times and excludes the final time. -/
example : ((0 : EuclideanSpace ℝ (Fin 3)), (1 / 2 : ℝ)) ∈
    cylinder (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) 1 := by
  refine ⟨by simp, by norm_num, by norm_num⟩

/-- The final time is not in the open cylinder. -/
example : ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)) ∉
    cylinder (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) 1 := by
  rintro ⟨-, -, h⟩
  exact lt_irrefl _ h

/-- The cylinder over the unit ball has finite measure. -/
example : volume (cylinder (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) 1) < ⊤ :=
  volume_cylinder_lt_top Metric.isBounded_ball 1

/-- The zero function lies in `W₀` and has zero weak derivatives on the unit-ball cylinder. -/
example : MemNeumannH2 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) 0 ∧
    HasNeumannLaplacian (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) 1 0 (fun _ => 0) 0 ∧
    HasWeakTimeDerivInitial (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) 1 0 0 0 ∧
    HasWeakTimeDerivTerminal (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) 1 0 0 0 :=
  ⟨memNeumannH2_zero _, hasNeumannLaplacian_zero _ _, hasWeakTimeDerivInitial_zero _ _,
    hasWeakTimeDerivTerminal_zero _ _⟩

end MathlibExtTest.Analysis.PDE.NeumannCylinder
