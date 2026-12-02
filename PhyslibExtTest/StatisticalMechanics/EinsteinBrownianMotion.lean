/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.StatisticalMechanics.EinsteinBrownianMotion
import Mathlib.Tactic.NormNum

/-!
# Tests for Einstein's Brownian displacement law

Physical balance, positive-time moments, boundary laws, and the diffusion equation.

## i. Overview

The balance test has strictly positive density, temperature and drag, and a nonzero gradient.
The zero-gradient example checks why the transport theorem needs its cancellation premise.
Positive-time integral tests exercise the explicit density and the Gaussian law. The zero-time
and zero-diffusivity examples keep Dirac measures separate from the totalized zero density.

## ii. Key results

These examples test the public interface of `EinsteinBrownianMotion`.

## iii. Table of contents

- A. Transport and displacement tests

## iv. References

A. Einstein, *On the Motion of Small Particles Suspended in Liquids at Rest Required by the
Molecular-Kinetic Theory of Heat*, Annalen der Physik 17 (1905), 549–560, §§3–5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory EinsteinBrownianMotion
open scoped NNReal

/-! ## A. Transport and displacement tests -/

-- Units with kB = 1; T = 3, density = 2, force = 3, gradient = 2, drag = 4.
example : (3 / 4 : ℝ) = (1 : BoltzmannConstant).val * 3 / 4 := by
  exact einsteinRelation 1 3 2 3 2 (3 / 4) 4 (by norm_num) (by norm_num)
    (by norm_num [BoltzmannConstant.val_one]) (by norm_num)

-- Both balances hold at uniform density even with the wrong diffusion coefficient.
example : (-0 * 2 + (1 : ℝ) * 3 * 0 = 0) ∧
    (2 * 0 / 4 - (10 : ℝ) * 0 = 0) ∧ (10 : ℝ) ≠ 1 * 3 / 4 := by
  norm_num

-- An actual affine spatial density has value 2 and derivative 2 at the balance point.
example : (3 / 4 : ℝ) = (1 : BoltzmannConstant).val * 3 / 4 := by
  have hgrad : deriv (fun x : ℝ => 2 * x + 2) 0 = 2 := by
    simp
  exact einsteinRelation_of_density 1 3 (fun x : ℝ => 2 * x + 2) 0 3 (3 / 4) 4
    (by norm_num) (by rw [hgrad]; norm_num)
    (by rw [hgrad]; norm_num [BoltzmannConstant.val_one]) (by rw [hgrad]; norm_num)

-- A positive sphere radius chosen so that the Stokes drag is 4 in these units.
example : Real.sqrt (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (2 * (3 / 4 : ℝ≥0) * 2)) =
    Real.sqrt 2 * Real.sqrt ((1 : BoltzmannConstant).val * 3 /
      (3 * Real.pi * 1 * (2 / (3 * Real.pi)))) := by
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  exact rms_displacement_stokes 1 3 2 3 2 4 1 (2 / (3 * Real.pi)) (3 / 4) 2
    (by norm_num) (by norm_num) (by norm_num [BoltzmannConstant.val_one]) (by norm_num)
    (by field_simp; norm_num)

example : Integrable (displacementDensity (3 / 4) 2) :=
  integrable_displacementDensity (3 / 4) 2

example : ∫ x, displacementDensity (3 / 4) 2 x = 1 :=
  integral_displacementDensity (3 / 4) 2 (by norm_num) (by norm_num)

example : Integrable (fun x : ℝ => x ^ 2 * displacementDensity (3 / 4) 2 x) :=
  integrable_sq_mul_displacementDensity (3 / 4) 2 (by norm_num) (by norm_num)

example : ∫ x : ℝ, x ^ 2 * displacementDensity (3 / 4) 2 x = 3 := by
  have h := integral_sq_mul_displacementDensity (3 / 4) 2 (by norm_num) (by norm_num)
  norm_num at h
  exact h

example : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (2 * (3 / 4 : ℝ≥0) * 2) = 3 := by
  rw [mean_sq_displacement]
  norm_num

example : Real.sqrt (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (2 * (3 / 4 : ℝ≥0) * 2)) =
    Real.sqrt 3 := by
  rw [rms_displacement]
  norm_num

example : IsProbabilityMeasure (gaussianReal 0 (2 * (3 / 4 : ℝ≥0) * 2)) := inferInstance

example : gaussianReal 0 (2 * (3 / 4 : ℝ≥0) * 0) = Measure.dirac 0 :=
  displacementLaw_zero_time (3 / 4)

example : gaussianReal 0 (2 * 0 * (2 : ℝ≥0)) = Measure.dirac 0 :=
  displacementLaw_zero_diffusivity 2

example : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (2 * (3 / 4 : ℝ≥0) * 0) = 0 := by
  rw [mean_sq_displacement]
  norm_num

example : ∫ x, displacementDensity (3 / 4) 0 x = 0 := by
  simp [displacementDensity_zero_time]

example (x : ℝ) : displacementDensity 0 2 x = 0 := displacementDensity_zero_diffusivity 2 x

example : deriv (fun s : ℝ => displacementDensity (3 / 4) s 1) 2 =
    (3 / 4 : ℝ) * deriv (deriv (displacementDensity (3 / 4) 2)) 1 :=
  displacementDensity_heatEquation (3 / 4) 2 1 (by norm_num) (by norm_num)
