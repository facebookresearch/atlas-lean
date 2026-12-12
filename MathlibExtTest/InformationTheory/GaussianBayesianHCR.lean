/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.GaussianBayesianHCR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

example :
    let Q := (gaussianReal 0 2).prod (gaussianReal 0 (1 / 2))
    let L := fun z : ℝ × ℝ => exp (z.1 / 2 - 2 * z.2 - 5 / 4)
    let e := fun (T : ℝ → ℝ) (z : ℝ × ℝ) => z.1 - T (z.1 + z.2)
    let R := fun T => ∫ z, e T z ^ 2 ∂Q
    (∫ z, (L z - 1) ^ 2 ∂Q) = exp (5 / 2) - 1 ∧
    R (fun x => (4 / 5) * x) = 2 / 5 ∧
    ∀ T : ℝ → ℝ, Measurable T → MemLp (e T) 2 Q → 2 / 5 ≤ R T := by
  intro Q L e R
  have h := InformationTheory.gaussian_bayesian_hcr (2 : ℝ≥0) (1 / 2 : ℝ≥0)
    (by norm_num) (by norm_num)
  constructor
  · have hm := (h.1 1).2
    convert hm using 1
    · apply integral_congr_ae
      apply ae_of_all
      intro z
      dsimp only [L]
      congr 3; push_cast; ring
    · norm_num
  constructor
  · have hr := h.2.2.2
    convert hr using 1
    · congr 1
      funext z
      push_cast
      ring
    · norm_num
  · intro T hT he
    have ht := (h.2.1 T hT he).2
    convert ht using 1; norm_num
