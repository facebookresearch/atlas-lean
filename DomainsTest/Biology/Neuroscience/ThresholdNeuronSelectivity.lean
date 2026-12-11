/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.ThresholdNeuronSelectivity

open MeasureTheory Metric NormedSpace Set ThresholdNeuron
open scoped RealInnerProductSpace

-- Even at the upper threshold endpoint of the cylinder the response is strict.
example {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) :
    (3 / 4 : ℝ) < ⟪normalize x, x⟫_ℝ := by
  apply detects_of_mem_parameterCylinder (D := 1 / 4) hx.le (by norm_num) (by rw [hx]; norm_num)
  norm_num [parameterCylinder, hx, Metric.mem_ball]

-- Equality with the threshold counts as silence, not detection.
example {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ¬ ⟪x, x⟫_ℝ < ⟪x, x⟫_ℝ := lt_irrefl _
