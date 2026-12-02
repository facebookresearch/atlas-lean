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
The zero-gradient test checks why the transport theorem needs its cancellation premise.
Positive-time integral tests exercise the explicit density and the Gaussian law. The zero-time
and zero-diffusivity tests keep Dirac measures separate from the totalized zero density.

## ii. Key results

These lemmas test the public interface of `EinsteinBrownianMotion`.

## iii. Table of contents

- A. Transport and displacement tests

## iv. References

A. Einstein, *On the Motion of Small Particles Suspended in Liquids at Rest Required by the
Molecular-Kinetic Theory of Heat*, Annalen der Physik 17 (1905), 549–560, §§3–5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory EinsteinBrownianMotion
open scoped NNReal
open MathlibExt.Analysis.PDE.HeatKernel

namespace EinsteinBrownianMotionTest

/-! ## A. Transport and displacement tests -/

-- Units with kB = 1; T = 3, density = 2, force = 3, gradient = 2, drag = 4.
/-- For kB=1, T=3, ρ=2, F=3, g=2, ζ=4, the equilibrium result gives D=3/4=kB*T/ζ. -/
private lemma physical_balance : (3 / 4 : ℝ) = (1 : BoltzmannConstant).val * 3 / 4 := by
  exact einsteinRelation 1 3 2 3 2 (3 / 4) 4 (by norm_num) (by norm_num)
    (by norm_num [BoltzmannConstant.val_one]) (by norm_num)

-- Both balances hold at uniform density even with the wrong diffusion coefficient.
/-- At g=0 both balances hold even with D=10, while 10 ≠ kB*T/ζ=3/4. -/
private lemma uniform_density_does_not_identify_diffusivity : (-0 * 2 + (1 : ℝ) * 3 * 0 = 0) ∧
    (2 * 0 / 4 - (10 : ℝ) * 0 = 0) ∧ (10 : ℝ) ≠ 1 * 3 / 4 := by
  norm_num

-- An actual affine spatial density has value 2 and derivative 2 at the balance point.
/-- For ρ(x)=2x+2 at x=0, the nonzero derivative ρ'(0)=2 gives D=3/4=kB*T/ζ. -/
private lemma affine_density_balance : (3 / 4 : ℝ) = (1 : BoltzmannConstant).val * 3 / 4 := by
  have hgrad : deriv (fun x : ℝ => 2 * x + 2) 0 = 2 := by
    simp
  exact einsteinRelation_of_density 1 3 (fun x : ℝ => 2 * x + 2) 0 3 (3 / 4) 4
    (by norm_num) (by rw [hgrad]; norm_num)
    (by rw [hgrad]; norm_num [BoltzmannConstant.val_one]) (by rw [hgrad]; norm_num)

-- A positive sphere radius chosen so that the Stokes drag is 4 in these units.
/-- For D=3/4 and t=2, RMS = sqrt 2 * sqrt (3/(3πa)) with η=1 and a=2/(3π). -/
private lemma physical_stokes_rms : Real.sqrt (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (2 * (3 / 4 : ℝ≥0) * 2)) =
    Real.sqrt 2 * Real.sqrt ((1 : BoltzmannConstant).val * 3 /
      (3 * Real.pi * 1 * (2 / (3 * Real.pi)))) := by
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  exact rms_displacement_stokes 1 3 2 3 2 4 1 (2 / (3 * Real.pi)) (3 / 4) 2
    (by norm_num) (by norm_num) (by norm_num [BoltzmannConstant.val_one]) (by norm_num)
    (by field_simp; norm_num)

/-- The density x ↦ displacementDensity (3/4) 2 x is Lebesgue integrable. -/
private lemma density_integrable : Integrable (displacementDensity (3 / 4) 2) :=
  integrable_displacementDensity (3 / 4) 2

/-- The density with D=3/4 and t=2 has Lebesgue integral one. -/
private lemma density_mass_one : ∫ x, displacementDensity (3 / 4) 2 x = 1 :=
  integral_displacementDensity (3 / 4) 2 (by norm_num) (by norm_num)

/-- The function x ↦ x² * displacementDensity (3/4) 2 x is Lebesgue integrable. -/
private lemma weighted_square_integrable :
    Integrable (fun x : ℝ => x ^ 2 * displacementDensity (3 / 4) 2 x) :=
  integrable_sq_mul_displacementDensity (3 / 4) 2 (by norm_num) (by norm_num)

/-- The density-weighted second moment at D=3/4,t=2 is ∫ x²*q(x) dx=3. -/
private lemma density_second_moment :
    ∫ x : ℝ, x ^ 2 * displacementDensity (3 / 4) 2 x = 3 := by
  have h := integral_sq_mul_displacementDensity (3 / 4) 2 (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- The Gaussian-law second moment at D=3/4,t=2 is E[x²]=3. -/
private lemma law_second_moment : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (2 * (3 / 4 : ℝ≥0) * 2) = 3 := by
  rw [mean_sq_displacement]
  norm_num

/-- The root-mean-square displacement at D=3/4,t=2 is sqrt 3. -/
private lemma law_rms : Real.sqrt (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (2 * (3 / 4 : ℝ≥0) * 2)) =
    Real.sqrt 3 := by
  rw [rms_displacement]
  norm_num

/-- The Gaussian displacement law with D=3/4,t=2 is a probability measure. -/
private lemma law_probability :
    IsProbabilityMeasure (gaussianReal 0 (2 * (3 / 4 : ℝ≥0) * 2)) := inferInstance

/-- With D=3/4, the law at t=0 equals Measure.dirac 0. -/
private lemma zero_time_dirac : gaussianReal 0 (2 * (3 / 4 : ℝ≥0) * 0) = Measure.dirac 0 :=
  displacementLaw_zero_time (3 / 4)

/-- With t=2, the law at D=0 equals Measure.dirac 0. -/
private lemma zero_diffusivity_dirac : gaussianReal 0 (2 * 0 * (2 : ℝ≥0)) = Measure.dirac 0 :=
  displacementLaw_zero_diffusivity 2

/-- With D=3/4, the actual second moment at t=0 is zero. -/
private lemma zero_time_second_moment : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (2 * (3 / 4 : ℝ≥0) * 0) = 0 := by
  rw [mean_sq_displacement]
  norm_num

/-- With D=3/4, the totalized density at t=0 has Lebesgue integral zero. -/
private lemma zero_time_density_mass : ∫ x, displacementDensity (3 / 4) 0 x = 0 := by
  simp [displacementDensity_zero_time]

/-- With D=0,t=2, the totalized density is zero at every real x. -/
private lemma zero_diffusivity_density (x : ℝ) : displacementDensity 0 2 x = 0 :=
  displacementDensity_zero_diffusivity 2 x

/-- At D=3/4,t=2,x=1, the density satisfies ∂t f=(3/4)*∂x² f. -/
private lemma physical_heatEquation : deriv (fun s : ℝ => displacementDensity (3 / 4) s 1) 2 =
    (3 / 4 : ℝ) * deriv (deriv (displacementDensity (3 / 4) 2)) 1 :=
  displacementDensity_heatEquation (3 / 4) 2 1 (by norm_num) (by norm_num)

/-- At D=3/4,t=2,x=-1, the density equals the canonical heat kernel at time 3/2. -/
private lemma heatKernel_scaled_time :
    displacementDensity (3 / 4) 2 (-1) = heatKernel ℝ ((3 / 4 : ℝ) * 2) (-1) :=
  displacementDensity_eq_heatKernel (3 / 4) 2 (-1) (by norm_num) (by norm_num)

/-- At D=3/4,t=1/4,x=0, the positive-time density satisfies ∂t f=(3/4)*∂x² f. -/
private lemma heatEquation_near_zero_time :
    deriv (fun s : ℝ => displacementDensity (3 / 4) s 0) (1 / 4) =
      (3 / 4 : ℝ) * deriv (deriv (displacementDensity (3 / 4) (1 / 4))) 0 :=
  displacementDensity_heatEquation (3 / 4) (1 / 4) 0 (by norm_num) (by norm_num)

/-- At t=0,D=3/4, the law has total mass one but the totalized density has integral zero. -/
private lemma zero_time_measure_and_density :
    (gaussianReal 0 (2 * (3 / 4 : ℝ≥0) * 0)) Set.univ = 1 ∧
      (∫ x, displacementDensity (3 / 4) 0 x) = 0 := by
  constructor
  · simp
  · simp [displacementDensity_zero_time]

/-- The real-time extension at D=3/4,t=-1,x=1 is zero; it is outside the density domain. -/
private lemma negative_time_totalization : displacementDensity (3 / 4) (-1) 1 = 0 := by
  have h : 4 * Real.pi * ((3 / 4 : ℝ≥0) : ℝ) * (-1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by norm_num)
  unfold displacementDensity
  rw [Real.sqrt_eq_zero_of_nonpos h]
  simp

/-- At D=3/4,t=2,x=0, the positive density differs from the zero-time heat kernel value zero. -/
private lemma wrong_heatKernel_time_is_false :
    displacementDensity (3 / 4) 2 0 ≠ heatKernel ℝ 0 0 := by
  have hp : 0 < displacementDensity (3 / 4) 2 0 := by
    have h := gaussianPDFReal_pos 0 (2 * (3 / 4 : ℝ≥0) * 2) 0 (by norm_num)
    simpa only [← displacementDensity_eq_gaussianPDFReal, NNReal.coe_ofNat] using h
  have hz : heatKernel ℝ 0 0 = 0 := by norm_num [heatKernel]
  rw [hz]
  exact hp.ne'

end EinsteinBrownianMotionTest
