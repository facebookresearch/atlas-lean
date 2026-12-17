/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.MINDyNeuralMass
import Mathlib.Analysis.Calculus.Deriv.Prod

open MeasureTheory ProbabilityTheory WantedExt.Biology.MINDyNeuralMassWanted
open scoped Matrix

-- With unit curvature and unit gain parameter, a half-unit input makes the second root one.
example : transfer 1 1 (1 / 2) = Real.sqrt 2 - 1 := by norm_num [transfer]

-- A one-region model on a point probability space realizes the hypotheses. Pick the curvature
-- so the denominator of the small-signal gain is one.
example : deriv (transfer (Real.sqrt 3 / 2) 2) 0 = 2 := by
  have ha : 0 < Real.sqrt 3 / 2 := by positivity
  have model := mindy_model_and_transfer (Measure.dirac ()) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (fun _ => 1) (fun _ => Real.sqrt 3 / 2) 2 (fun _ => zero_lt_one) (fun _ => ha)
    (by norm_num) (fun _ _ _ => 0) (fun _ _ => measurable_const)
    (fun _ => iIndepFun.of_subsingleton)
  rw [(model.2.2.1 _ ha).2.2.2.2.2.deriv]
  norm_num [div_pow, Real.sq_sqrt]

-- Coupling applies each source region's transfer before mixing; decay acts on the target.
example (a₀ a₁ b x₀ x₁ : ℝ) :
    field !![0, 2; 3, 0] ![5, 7] ![a₀, a₁] b ![x₀, x₁] =
      ![2 * transfer a₁ b x₁ - 5 * x₀, 3 * transfer a₀ b x₀ - 7 * x₁] := by
  funext i
  fin_cases i <;> simp [field, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- A quadratic trajectory has zero velocity at zero, but advances by one over a unit step.
-- Thus the instantaneous equation need not imply the finite-step fit, even without noise.
example (D α : Fin 1 → ℝ) (b : ℝ) :
    IsContinuousModelAt 0 D α b 0 (fun t _ => t ^ 2) 0 ∧
      ¬ IsDiscreteFitAt 0 D α b 1 0 (fun t _ => t ^ 2) 0 := by
  constructor
  · apply hasDerivAt_pi.mpr
    intro i
    simpa [field, Matrix.mulVec_diagonal] using hasDerivAt_pow 2 (0 : ℝ)
  · intro h
    have hi := congrFun h (0 : Fin 1)
    norm_num [field, Matrix.mulVec_diagonal] at hi
