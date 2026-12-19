/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoEndpointUniformMinimax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

open Classical in

example :
    let A : Set (Fin 2 → ℝ) := univ.pi fun _ => Icc 0 1
    let T := fun x : Fin 2 → ℝ => if x ∈ A then (4 / 3 : ℝ) else 2
    let R := fun t (F : (Fin 2 → ℝ) → ℝ) =>
      ∫⁻ x, ENNReal.ofReal ((F x - t) ^ 2)
        ∂(Measure.pi fun _ : Fin 2 => cond (volume : Measure ℝ) (Icc 0 t))
    R 1 T = ENNReal.ofReal (1 / 9) ∧ R 2 T = ENNReal.ofReal (1 / 9) ∧
      ∀ F, Measurable F → ENNReal.ofReal (1 / 9) ≤ max (R 1 F) (R 2 F) := by
  intro A T R
  have h := InformationTheory.two_endpoint_uniform_minimax 2
    (a := 1) (b := 2) (by norm_num) (by norm_num)
  have hs : Real.sqrt (((1 : ℝ) / 2) ^ 2) = 1 / 2 := Real.sqrt_sq (by norm_num)
  have hm : ((1 : ℝ) + (1 / 2) * 2) / (1 + 1 / 2) = 4 / 3 := by norm_num
  have hv : ((1 / 2 : ℝ) * (2 - 1) / (1 + 1 / 2)) ^ 2 = 1 / 9 := by norm_num
  simpa only [A, T, R, hs, hm, hv] using h.2
