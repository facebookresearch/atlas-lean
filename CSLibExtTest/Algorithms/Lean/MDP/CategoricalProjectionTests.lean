/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.CategoricalProjection
import Mathlib.Tactic.NormNum

/-! # Tests for the categorical projection of return-distribution functions -/

open Cslib.Algorithms.Lean.MarkovDecision MathlibExt.Analysis.Integration
  MathlibExt.Probability.CategoricalProjection MeasureTheory

namespace CSLibExtTest.Algorithms.Lean.MDP.CategoricalProjection

/-- The grid `0 < 1`, a partition of `[0, 1]`. -/
private noncomputable abbrev unitGrid : Partition 0 1 where
  n := 1
  points := ![0, 1]
  ordered := by
    refine Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_
    fin_cases i; simp
  first := rfl
  last := rfl

private def returns (s a : Bool) : ℝ :=
  if s then (if a then 3 else 1) else (if a then -2 else 0)

-- Each component of a projected return-distribution function lies on the grid.
example (η : ReturnDistribution Bool Bool) (s a : Bool) :
    η.categoricalProjection unitGrid s a ∈ gridMeasures unitGrid :=
  η.categoricalProjection_mem_gridMeasures unitGrid s a

-- The projection acts componentwise: a return below the grid goes to `δ₀`, one above it to `δ₁`,
-- and the returns `0` and `1` at the grid points are unchanged; the components differ.
example : ((ReturnDistribution.deterministic returns).categoricalProjection unitGrid false true :
    Measure ℝ) = Measure.dirac 0 := by
  simp only [ReturnDistribution.categoricalProjection_apply, coe_categoricalProj]
  exact categoricalProjMeasure_dirac_of_le_left unitGrid (by simp [returns])

example : ((ReturnDistribution.deterministic returns).categoricalProjection unitGrid true true :
    Measure ℝ) = Measure.dirac 1 := by
  simp only [ReturnDistribution.categoricalProjection_apply, coe_categoricalProj]
  exact categoricalProjMeasure_dirac_of_right_lt unitGrid (by simp [returns])

example : ((ReturnDistribution.deterministic returns).categoricalProjection unitGrid true false :
    Measure ℝ) = Measure.dirac 1 := by
  have e : ((ReturnDistribution.deterministic returns true false : ProbabilityMeasure ℝ) :
      Measure ℝ) = Measure.dirac 1 := by
    simp [ReturnDistribution.deterministic, returns]
  simp only [ReturnDistribution.categoricalProjection_apply, coe_categoricalProj, e]
  have h := categoricalProjMeasure_dirac_of_mem_Ioc unitGrid (0 : Fin 1) (y := 1) (by simp)
    (by simp)
  simpa using h

example : ((ReturnDistribution.deterministic returns).categoricalProjection unitGrid false false :
    Measure ℝ) = Measure.dirac 0 := by
  have e : ((ReturnDistribution.deterministic returns false false : ProbabilityMeasure ℝ) :
      Measure ℝ) = Measure.dirac 0 := by
    simp [ReturnDistribution.deterministic, returns]
  simp only [ReturnDistribution.categoricalProjection_apply, coe_categoricalProj, e]
  exact categoricalProjMeasure_dirac_of_le_left unitGrid le_rfl

end CSLibExtTest.Algorithms.Lean.MDP.CategoricalProjection
