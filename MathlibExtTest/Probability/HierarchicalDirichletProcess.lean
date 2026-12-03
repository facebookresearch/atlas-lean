/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HierarchicalDirichletProcess

/-! Tests for the weights of the hierarchical Dirichlet process: the conditional laws of the
proportions at concrete base weights, the Dirac fallback, the coordinate laws of the kernel, and
the almost-sure statements as importing restatements. -/

open MeasureTheory Finset
open scoped ENNReal

namespace MathlibExtTest.Probability.HierarchicalDirichletProcess

open ProbabilityTheory

/-- With base weights `v n = (1/2) ^ (n + 1)` and `β = 2`, the first proportion is uniform:
`W₀ ∼ Beta(2 v₀, 2 (1 - v₀)) = Beta(1, 1)`. -/
example : hdpBreakLaw 2 (fun n ↦ (1 / 2 : ℝ) ^ (n + 1)) 0 = betaMeasure 1 1 := by
  norm_num [hdpBreakLaw]

/-- The second proportion for the same base weights:
`W₁ ∼ Beta(2 v₁, 2 (1 - v₀ - v₁)) = Beta(1/2, 1/2)`. -/
example : hdpBreakLaw 2 (fun n ↦ (1 / 2 : ℝ) ^ (n + 1)) 1 = betaMeasure (1 / 2) (1 / 2) := by
  norm_num [hdpBreakLaw, Finset.sum_range_succ]

/-- A zero base weight makes the first Beta parameter vanish: the factor falls back to `δ₀`. -/
example (β : ℝ) (n : ℕ) : hdpBreakLaw β 0 n = Measure.dirac 0 := by
  simp [hdpBreakLaw]

/-- So does a nonpositive level two concentration. -/
example (v : ℕ → ℝ) (n : ℕ) : hdpBreakLaw 0 v n = Measure.dirac 0 := by
  simp [hdpBreakLaw]

/-- The `n`-th coordinate of the kernel has law `hdpBreakLaw β v n`. -/
example (β : ℝ) (v : ℕ → ℝ) (n : ℕ) :
    (hdpBreakKernel β v).map (fun w ↦ w n) = hdpBreakLaw β v n := by
  rw [hdpBreakKernel_apply]
  exact (measurePreserving_eval_infinitePi (hdpBreakLaw β v) n).map_eq

/-- The Beta law depends measurably on one parameter with the other fixed. -/
example (b : ℝ) : Measurable fun a : ℝ ↦ betaMeasure a b := by
  have h : Measurable fun a : ℝ ↦ (a, b) := by fun_prop
  have h' := measurable_betaMeasure.comp h
  exact h'

example : IsProbabilityMeasure (hdpWeightMeasure 1 one_pos 1) := inferInstance

/-- Almost surely the first proportion is `Beta(2 V₀, 2 (1 - V₀))` for `α = 1`, `β = 2`. -/
example : ∀ᵐ v ∂gemMeasure 1 one_pos,
    hdpBreakLaw 2 v 0 = betaMeasure (2 * v 0) (2 * (1 - v 0)) := by
  filter_upwards [ae_hdpBreakLaw_eq_betaMeasure 1 one_pos two_pos] with v hv
  simpa using hv 0

/-- Almost surely the first GEM weight lies in `(0, 1)`. -/
example (α : ℝ) (hα : 0 < α) : ∀ᵐ v ∂gemMeasure α hα, 0 < v 0 ∧ v 0 < 1 := by
  filter_upwards [ae_gemMeasure_pos α hα] with v hv
  exact ⟨(hv 0).1, by simpa using (hv 0).2⟩

example (α β : ℝ) (hα : 0 < α) : ∀ᵐ z ∂hdpWeightMeasure α hα β, 0 ≤ z 0 ∧ z 0 ≤ 1 :=
  (ae_hdpWeightMeasure_mem_Icc α hα β).mono fun _ h ↦ h 0

end MathlibExtTest.Probability.HierarchicalDirichletProcess
