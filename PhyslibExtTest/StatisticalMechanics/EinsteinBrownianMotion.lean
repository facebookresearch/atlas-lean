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

Equilibrium examples, canonical Gaussian diffusion, probability moments and limiting values.

## i. Overview

The equilibrium data have positive density, temperature and drag, with nonzero density gradient.
Canonical `gauss_mass` and `gauss_pde` are exercised directly. The three canonical `HasDerivAt`
interfaces are tested at positive data with explicitly nonzero derivative values. A near-zero
positive-time case and `gauss_weak_limit` with the bounded nonconstant function `cos` are tested.
Zero-time Gaussian-law specialization and the totalized kernel value are checked separately.
All test lemmas are private.

## ii. Key results

The tests check `D=3/4`, actual second moment `3` at time `2`, nonzero classical derivatives,
the canonical weak limit, the unit-mass law and zero/negative-time formula values.

## iii. Table of contents

- A. Equilibrium and moments
- B. Classical diffusion and boundaries

## iv. References

A. Einstein, *On the Motion of Small Particles Suspended in Liquids at Rest Required by the
Molecular-Kinetic Theory of Heat*, Annalen der Physik 17 (1905), 549–560, §§3–5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory EinsteinBrownianMotion CondensedMatter.Diffusion
open MathlibExt.Analysis.PDE.HeatKernel
open scoped NNReal Topology

namespace EinsteinBrownianMotionTest

/-! ## A. Equilibrium and moments -/

/-- At kB=1,T=3,ρ=2,F=3,g=2,ζ=4, the equilibrium relation gives D=3/4. -/
private lemma physical_balance : (3 / 4 : ℝ) = (1 : BoltzmannConstant).val * 3 / 4 := by
  exact einstein_relation 1 3 2 3 2 (3 / 4) 4 (by norm_num) (by norm_num)
    (by norm_num [BoltzmannConstant.val_one]) (by norm_num)

/-- At g=0 both balances hold with D=10, although 10 ≠ kB*T/ζ=3/4. -/
private lemma uniform_density_does_not_identify_diffusivity :
    (-0 * 2 + (1 : ℝ) * 3 * 0 = 0) ∧
      (2 * 0 / 4 - (10 : ℝ) * 0 = 0) ∧ (10 : ℝ) ≠ 1 * 3 / 4 := by
  norm_num

/-- For ρ(x)=2x+2 at x=0, the nonzero derivative ρ'(0)=2 gives D=3/4. -/
private lemma affine_density_balance : (3 / 4 : ℝ) = (1 : BoltzmannConstant).val * 3 / 4 := by
  have hgrad : deriv (fun x : ℝ => 2 * x + 2) 0 = 2 := by simp
  exact einstein_relation_of_density 1 3 (fun x : ℝ => 2 * x + 2) 0 3 (3 / 4) 4
    (by norm_num) (by rw [hgrad]; norm_num)
    (by rw [hgrad]; norm_num [BoltzmannConstant.val_one]) (by rw [hgrad]; norm_num)

/-- With η=1,a=2/(3π),D=3/4,t=2, the Stokes RMS is sqrt 2 * sqrt (3/(3πa)). -/
private lemma physical_stokes_rms :
    Real.sqrt (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (2 * (3 / 4 : ℝ≥0) * 2)) =
      Real.sqrt 2 * Real.sqrt ((1 : BoltzmannConstant).val * 3 /
        (3 * Real.pi * 1 * (2 / (3 * Real.pi)))) := by
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  exact rms_displacement_stokes 1 3 2 3 2 4 1 (2 / (3 * Real.pi)) (3 / 4) 2
    (by norm_num) (by norm_num) (by norm_num [BoltzmannConstant.val_one]) (by norm_num)
    (by field_simp; norm_num)

/-- The canonical unit-mass Gaussian at D=3/4,t=2 is Lebesgue integrable. -/
private lemma density_integrable : Integrable (fun x : ℝ => gauss 1 (3 / 4) x 2) := by
  apply Integrable.of_integral_ne_zero
  rw [gauss_mass 1 (3 / 4) 2 (by norm_num) (by norm_num)]
  norm_num

/-- The canonical unit-mass Gaussian at D=3/4,t=2 has integral one. -/
private lemma density_mass_one : ∫ x : ℝ, gauss 1 (3 / 4) x 2 = 1 :=
  gauss_mass 1 (3 / 4) 2 (by norm_num) (by norm_num)

/-- The canonical density-weighted square at D=3/4,t=2 is integrable. -/
private lemma weighted_square_integrable :
    Integrable (fun x : ℝ => x ^ 2 * gauss 1 (3 / 4) x 2) :=
  integrable_sq_mul_gauss (3 / 4) 2 (by norm_num) (by norm_num)

/-- The canonical density-weighted second moment at D=3/4,t=2 equals 3. -/
private lemma density_second_moment : ∫ x : ℝ, x ^ 2 * gauss 1 (3 / 4) x 2 = 3 := by
  have h := integral_sq_mul_gauss (3 / 4) 2 (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- The Gaussian-law second moment at D=3/4,t=2 equals 3. -/
private lemma law_second_moment :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (2 * (3 / 4 : ℝ≥0) * 2) = 3 := by
  rw [mean_sq_displacement]
  norm_num

/-- The actual Gaussian-law RMS at D=3/4,t=2 equals sqrt 3. -/
private lemma law_rms :
    Real.sqrt (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (2 * (3 / 4 : ℝ≥0) * 2)) = Real.sqrt 3 := by
  rw [rms_displacement]
  norm_num

/-- The Gaussian displacement law at D=3/4,t=2 is a probability measure. -/
private lemma law_probability :
    IsProbabilityMeasure (gaussianReal 0 (2 * (3 / 4 : ℝ≥0) * 2)) := inferInstance

/-- At D=3/4,t=0, the Gaussian law equals Measure.dirac 0. -/
private lemma zero_time_dirac :
    gaussianReal 0 (2 * (3 / 4 : ℝ≥0) * 0) = Measure.dirac 0 := gaussian_law_zero_time (3 / 4)

/-- At D=0,t=2, the Gaussian law equals Measure.dirac 0. -/
private lemma zero_diffusivity_dirac :
    gaussianReal 0 (2 * 0 * (2 : ℝ≥0)) = Measure.dirac 0 := gaussian_law_zero_diffusivity 2

/-- With D=3/4, the zero-time second moment equals zero. -/
private lemma zero_time_second_moment :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (2 * (3 / 4 : ℝ≥0) * 0) = 0 := by
  rw [mean_sq_displacement]
  norm_num

/-- With D=3/4,t=0, the canonical formula has Lebesgue integral zero. -/
private lemma zero_time_density_mass : (∫ x : ℝ, gauss 1 (3 / 4) x 0) = 0 := by
  simp [gauss]

/-- With D=0,t=2, the canonical formula equals zero at every x. -/
private lemma zero_diffusivity_density (x : ℝ) : gauss 1 0 x 2 = 0 :=
  gauss_zero_diffusivity 2 x

/-! ## B. Classical diffusion and boundaries -/

/-- At D=3/4,t=2,x=1, the canonical Gaussian satisfies ∂t f=(3/4)*∂x² f. -/
private lemma physical_heat_equation :
    deriv (fun t : ℝ => gauss 1 (3 / 4) 1 t) 2 =
      (3 / 4 : ℝ) * deriv (fun x => deriv (fun x' => gauss 1 (3 / 4) x' 2) x) 1 :=
  gauss_pde 1 (3 / 4) 1 2 (by norm_num) (by norm_num)

/-- At D=3/4,t=2,x=-1, the canonical Gaussian equals the heat kernel at time 3/2. -/
private lemma heat_kernel_scaled_time :
    gauss 1 (3 / 4) (-1) 2 = heatKernel ℝ ((3 / 4 : ℝ) * 2) (-1) :=
  gauss_eq_heat_kernel (3 / 4) 2 (-1) (by norm_num) (by norm_num)

/-- At D=3/4,t=1/4,x=1, the actual time derivative is (10/3)*gauss ≠ 0. -/
private lemma heat_equation_near_zero_time :
    HasDerivAt (fun t : ℝ => gauss 1 (3 / 4) 1 t)
      (gauss 1 (3 / 4) 1 (1 / 4) * (10 / 3)) (1 / 4) ∧
        gauss 1 (3 / 4) 1 (1 / 4) * (10 / 3) ≠ 0 := by
  have hp : 0 < gauss 1 (3 / 4) 1 (1 / 4) := by unfold gauss; positivity
  constructor
  · convert gauss_tderiv_value 1 (3 / 4) 1 (1 / 4) (by norm_num) (by norm_num) using 1
    norm_num
  · exact mul_ne_zero hp.ne' (by norm_num)

/-- At t=0,D=3/4, the Gaussian law has mass one but the canonical formula integrates to zero. -/
private lemma zero_time_measure_and_density :
    (gaussianReal 0 (2 * (3 / 4 : ℝ≥0) * 0)) Set.univ = 1 ∧
      (∫ x : ℝ, gauss 1 (3 / 4) x 0) = 0 := by
  constructor
  · simp
  · simp [gauss]

/-- At D=3/4,t=-1,x=1, the canonical totalized formula equals zero. -/
private lemma negative_time_totalization : gauss 1 (3 / 4) 1 (-1) = 0 := by
  have h : 4 * Real.pi * (3 / 4 : ℝ) * (-1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by norm_num)
  unfold gauss
  rw [Real.sqrt_eq_zero_of_nonpos h]
  simp

/-- At D=3/4,t=2,x=0, the positive canonical Gaussian differs from the zero-time heat kernel. -/
private lemma wrong_heat_kernel_time_is_false : gauss 1 (3 / 4) 0 2 ≠ heatKernel ℝ 0 0 := by
  have hp : 0 < gauss 1 (3 / 4) 0 2 := by unfold gauss; positivity
  have hz : heatKernel ℝ 0 0 = 0 := by norm_num [heatKernel]
  rw [hz]
  exact hp.ne'

/-- At D=3/4,t=2,x=1, the actual first spatial derivative is (-1/3)*gauss ≠ 0. -/
private lemma first_space_derivative_nonzero :
    HasDerivAt (fun x : ℝ => gauss 1 (3 / 4) x 2)
      (gauss 1 (3 / 4) 1 2 * (-1 / 3)) 1 ∧ gauss 1 (3 / 4) 1 2 * (-1 / 3) ≠ 0 := by
  have hp : 0 < gauss 1 (3 / 4) 1 2 := by unfold gauss; positivity
  constructor
  · convert gauss_xderiv_value 1 (3 / 4) 1 2 (by norm_num) (by norm_num) using 1
    norm_num
  · exact mul_ne_zero hp.ne' (by norm_num)

/-- At D=3/4,t=2,x=1, the actual second spatial derivative is (-2/9)*gauss ≠ 0. -/
private lemma second_space_derivative_nonzero :
    HasDerivAt (fun x : ℝ => deriv (fun x' => gauss 1 (3 / 4) x' 2) x)
      (gauss 1 (3 / 4) 1 2 * (-2 / 9)) 1 ∧ gauss 1 (3 / 4) 1 2 * (-2 / 9) ≠ 0 := by
  have hp : 0 < gauss 1 (3 / 4) 1 2 := by unfold gauss; positivity
  constructor
  · convert gauss_xxderiv_value 1 (3 / 4) 1 2 (by norm_num) (by norm_num) using 1
    norm_num
  · exact mul_ne_zero hp.ne' (by norm_num)

/-- At D=3/4,t=2,x=1, the actual time derivative is (-1/6)*gauss ≠ 0. -/
private lemma time_derivative_nonzero :
    HasDerivAt (fun t : ℝ => gauss 1 (3 / 4) 1 t)
      (gauss 1 (3 / 4) 1 2 * (-1 / 6)) 2 ∧ gauss 1 (3 / 4) 1 2 * (-1 / 6) ≠ 0 := by
  have hp : 0 < gauss 1 (3 / 4) 1 2 := by unfold gauss; positivity
  constructor
  · convert gauss_tderiv_value 1 (3 / 4) 1 2 (by norm_num) (by norm_num) using 1
    norm_num
  · exact mul_ne_zero hp.ne' (by norm_num)

/-- For D=3/4, the canonical weak limit with the bounded nonconstant test cos is cos(0)=1. -/
private lemma weak_limit_cos :
    Filter.Tendsto (fun t : ℝ => ∫ x, gauss 1 (3 / 4) x t * Real.cos x)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
  simpa only [one_mul, Real.cos_zero] using
    gauss_weak_limit 1 (3 / 4) (by norm_num) (by norm_num) Real.cos Real.continuous_cos
      ⟨1, Real.abs_cos_le_one⟩

end EinsteinBrownianMotionTest
