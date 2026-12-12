/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnrestrictedGaussianScaleRisk
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

example :
    let T := fun (x : Fin 1 × Fin 2 → ℝ) (i j : Fin 2) => x (0, i) * x (0, j)
    let P := fun v : ℝ≥0 => Measure.pi fun _ : Fin 1 × Fin 2 => gaussianReal 0 v
    let R := fun v : ℝ≥0 => ∫⁻ x, ENNReal.ofReal
      (∑ i : Fin 2, ∑ j : Fin 2, (T x i j - if i = j then (v : ℝ) else 0) ^ 2) ∂P v
    (36 : ℝ≥0∞) ≤ R 2 + 4 * R 8 := by
  intro T P R
  have hm (i j : Fin 2) : Measurable (fun x => T x i j) :=
    (measurable_pi_apply (0, i)).mul (measurable_pi_apply (0, j))
  have h := (InformationTheory.unrestricted_gaussian_scale_risk
    (n := 1) (d := 2) (by decide) T hm).1 (2 : ℝ≥0) (by norm_num)
  change ENNReal.ofReal ((2 : ℝ) * (9 * ((2 : ℝ≥0) : ℝ) ^ 2 / 2)) ≤
    R 2 + (2 : ℝ≥0∞) ^ (1 * 2) * R (4 * 2) at h
  norm_num at h
  exact h
