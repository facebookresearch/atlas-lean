/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.PoissonIntegralDirichlet

/-!
# Tests for the Dirichlet problem on a disc via the Poisson integral
-/

@[expose] public section

open Complex Metric Filter Topology

namespace MathlibExtTest.Analysis.Complex.PoissonIntegralDirichlet

-- The kernel on the disc of centre `1` and radius `2`: nonnegative on the circle and of average
-- one; on the unit disc constants are reproduced.
example (ζ : ℂ) (hζ : ζ ∈ sphere (1 : ℂ) 2) : 0 ≤ poissonKernel 1 (1 / 2) ζ :=
  poissonKernel_nonneg hζ (by rw [mem_ball, dist_eq_norm]; norm_num)

example : Real.circleAverage (poissonKernel 1 0) 1 2 = 1 :=
  circleAverage_poissonKernel (by rw [mem_ball, dist_eq_norm]; norm_num)

example : poissonIntegral (fun _ ↦ (3 : ℝ)) (1 / 2) = 3 :=
  poissonIntegral_const 3 (by simp; norm_num)

-- The Poisson integral is the real part of the Herglotz integral inside the disc.
example (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
    poissonIntegral (fun z ↦ z.re) w = (herglotzIntegral (fun z ↦ z.re) w).re :=
  poissonIntegral_eq_re_herglotzIntegral continuous_re.continuousOn
    fun h ↦ (mem_ball.1 hw).ne (mem_sphere.1 h)

-- The Dirichlet problem on the unit disc with data `Re`, a value on the circle, and the radial
-- limit at `1`.
example : InnerProductSpace.HarmonicOnNhd (poissonExtension fun z ↦ z.re) (ball 0 1) ∧
    ContinuousOn (poissonExtension fun z ↦ z.re) (closedBall 0 1) ∧
    Set.EqOn (poissonExtension fun z ↦ z.re) (fun z ↦ z.re) (sphere 0 1) :=
  dirichletProblem_poissonExtension continuous_re.continuousOn

example : poissonExtension (fun z ↦ z.re) I = 0 := by
  rw [poissonExtension_eq_of_mem_sphere (by simp)]
  simp

example : Tendsto (fun r : ℝ ↦ poissonIntegral (fun z ↦ z.re) (r • (1 : ℂ))) (𝓝[<] 1) (𝓝 1) := by
  simpa using tendsto_poissonIntegral_radial continuous_re.continuousOn (ζ₀ := 1) (by simp)

-- The Dirichlet problem on the disc of centre `1` and radius `2` with data `‖z‖`, its boundary
-- value at `3`, and the disc Poisson integral as Mathlib's kernel average.
example : InnerProductSpace.HarmonicOnNhd (discPoissonExtension (fun z ↦ ‖z‖) 1 2) (ball 1 2) ∧
    ContinuousOn (discPoissonExtension (fun z ↦ ‖z‖) 1 2) (closedBall 1 2) ∧
    Set.EqOn (discPoissonExtension (fun z ↦ ‖z‖) 1 2) (fun z ↦ ‖z‖) (sphere 1 2) :=
  dirichletProblem_discPoissonExtension two_pos continuous_norm.continuousOn

example : discPoissonExtension (fun z ↦ ‖z‖) 1 2 3 = 3 := by
  rw [discPoissonExtension_eq_of_mem_sphere two_pos (by norm_num [dist_eq_norm])]
  norm_num

example (w : ℂ) : discPoissonIntegral (fun z ↦ ‖z‖) 1 2 w =
    Real.circleAverage (poissonKernel 1 w • fun z ↦ ‖z‖) 1 2 :=
  discPoissonIntegral_eq_circleAverage_poissonKernel_smul two_pos

end MathlibExtTest.Analysis.Complex.PoissonIntegralDirichlet
