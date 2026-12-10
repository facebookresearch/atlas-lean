/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Probability.DirichletProcessMoments

/-! Regression tests for the mixed moments of the Dirichlet process. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private def atomicRectangle : Fin 3 → Set (Fin 3) := ![{0, 1}, {1, 2}, {0, 2}]

private theorem measurableSet_atomicRectangle (i : Fin 3) : MeasurableSet (atomicRectangle i) :=
  MeasurableSet.of_discrete

private noncomputable def atomicBase : Measure (Fin 3) :=
  (3 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2)

private instance : IsProbabilityMeasure atomicBase := by
  constructor
  simp only [atomicBase, smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul]
  rw [show (1 + 1 + 1 : ℝ≥0∞) = 3 by norm_num,
    ENNReal.inv_mul_cancel (by norm_num) (by simp)]

-- All pairs intersect, the triple intersection is empty, and each set has mass 2/3.
example :
    ∫⁻ ν, ∏ i, ν (atomicRectangle i) ∂dirichletProcess 1 one_pos atomicBase =
      blackwellMacQueen 1 atomicBase 3 (Set.univ.pi atomicRectangle) :=
  lintegral_dirichletProcess_prod 1 one_pos _ _ measurableSet_atomicRectangle

example {X : Type*} [MeasurableSpace X] (α : ℝ) (hα : 0 < α) (H : Measure X)
    [IsProbabilityMeasure H] (A : Fin 0 → Set X) :
    ∫⁻ ν, ∏ i, ν (A i) ∂dirichletProcess α hα H = 1 := by
  rw [lintegral_dirichletProcess_prod α hα H A (fun i ↦ i.elim0)]
  have := isProbabilityMeasure_blackwellMacQueen hα H 0
  have hempty : Set.univ.pi A = Set.univ := by ext xs; simp
  rw [hempty, measure_univ]
