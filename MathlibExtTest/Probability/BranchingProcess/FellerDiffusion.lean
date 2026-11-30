/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.FellerDiffusion

/-!
# Tests for the transition semigroup of Feller's branching diffusion

The growth function in the critical and supercritical cases, the Laplace transform of the
kernel of the branching mechanism `(c / 2) u² - u` used for the self-similar solutions of the
nested Kingman coalescent, absorption at `0`, and the elements `1` and `e^{-u ·}` of the class
`𝓔_A` with their generators.
-/

@[expose] public section

open MeasureTheory Real
open scoped NNReal

namespace MathlibExtTest.Probability.FellerBranchingDiffusion

open MathlibExt.Probability.FellerBranchingDiffusion

/-- Critical case: `g_t = t`. -/
example (t : ℝ) : growth 0 t = t := by simp [growth]

/-- Growth rate `1`: `g_t = e^t - 1`. -/
example (t : ℝ) : growth 1 t = exp t - 1 := by simp [growth]

/-- For the branching mechanism `(c / 2) u² - u`,
`E_x[e^{-Z_t}] = exp (-x e^t / (1 + (c / 2) (e^t - 1)))`. -/
example (c : ℝ) (hc : 0 < c) (t : ℝ) (ht : 0 ≤ t) (x : ℝ≥0) :
    ∫ y, exp (-(1 * y)) ∂(transitionKernel (c / 2) 1 t x) =
      exp (-(x * (exp t / (1 + c / 2 * (exp t - 1))))) := by
  rw [integral_exp_neg_mul_transitionKernel (by positivity) ht x zero_le_one]
  simp [laplaceExponent, growth]

/-- `0` is absorbing: from `x = 0`, `E_0[e^{-u Z_t}] = 1` for every `u ≥ 0`. -/
example (b r t : ℝ) (hb : 0 < b) (ht : 0 ≤ t) (u : ℝ) (hu : 0 ≤ u) :
    ∫ y, exp (-(u * y)) ∂(transitionKernel b r t 0) = 1 := by
  rw [integral_exp_neg_mul_transitionKernel hb ht 0 hu]
  simp

/-- At time `0` the kernel is `δ_x`. -/
example (b r : ℝ) (x : ℝ≥0) : transitionKernel b r 0 x = Measure.dirac x := by
  simp [transitionKernel]

/-- Each `κ_t(x)` is a probability measure. -/
example (c : ℝ) (hc : 0 < c) (t : ℝ) (x : ℝ≥0) :
    IsProbabilityMeasure (transitionKernel (c / 2) 1 t x) :=
  isProbabilityMeasure_transitionKernel (by positivity) 1 t x

/-- `1 ∈ 𝓔_A` and `A 1 = 0`. -/
example (c : ℝ) (hc : 0 < c) : HasGenerator (c / 2) 1 (fun _ => 1) fun _ => 0 :=
  hasGenerator_one (by positivity) 1

/-- `e^{-2 ·} ∈ 𝓔_A` for the branching mechanism `(c / 2) u² - u`, and
`A e^{-2 ·}(x) = x ((c / 2) 2² - 2) e^{-2x} = (2c - 2) x e^{-2x}`. -/
example (c : ℝ) (hc : 0 < c) :
    HasGenerator (c / 2) 1 (fun y => exp (-(2 * y)))
      fun x => (2 * c - 2) * x * exp (-(2 * x)) := by
  have h := hasGenerator_exp_neg_mul (r := 1) (half_pos hc) (zero_le_two : (0 : ℝ) ≤ 2)
  convert h using 2 with x
  ring

end MathlibExtTest.Probability.FellerBranchingDiffusion
