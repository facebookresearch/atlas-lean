/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Physlib.StatisticalMechanics.BoltzmannConstant
public import Mathlib.Probability.Distributions.Gaussian.Real
public import MathlibExt.Analysis.PDE.HeatKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Einstein's Brownian displacement law

The equilibrium diffusion coefficient and the one-dimensional displacement law of 1905.

## i. Overview

Local osmotic equilibrium and zero net particle flux determine the diffusion coefficient
when the drag coefficient and density gradient are nonzero. Stokes drag is an explicit
constitutive assumption.
The positive-time displacement density is connected to Mathlib's Gaussian probability measure;
its second moment is an actual integral, rather than a definition of variance.
The zero-time law is a Dirac measure, with no Lebesgue density. The diffusion-equation proof
uses `MathlibExt.Analysis.PDE.HeatKernel` through the time rescaling `s ↦ D * s`.

All scalar quantities are numerical values in one fixed, consistent choice of units.
The paper writes the Boltzmann constant as `R/N`, the gas constant per molecule.
Here it uses Physlib's `BoltzmannConstant` type. The displacement
measure uses nonnegative diffusivity and time. The density formula also has a real-time extension
for differentiation, with value zero at negative time. The density formula is totalized to zero when
either is zero; only positive diffusivity and time give a probability density.

This development does not derive the osmotic equilibrium condition from free energy, prove
Stokes drag from fluid mechanics, or justify the random-walk continuum approximation.
It makes no claim about inertial Langevin dynamics or the stationary velocity process.

## ii. Key results

- `einsteinRelation_of_density`: diffusion from the two equilibrium conditions at a spatial point
- `integral_displacementDensity`: normalization of the explicit density
- `mean_sq_displacement` and `integral_sq_mul_displacementDensity`: the second moment
- `rms_displacement` and `rms_displacement_stokes`: root-mean-square displacement
- `displacementDensity_eq_heatKernel`: agreement with the canonical heat kernel
- `displacementDensity_heatEquation`: the diffusion equation by time rescaling

## iii. Table of contents

- A. Equilibrium and transport
- B. The explicit displacement density
- C. Second moment and root-mean-square displacement
- D. Zero-time and zero-diffusivity boundaries
- E. Diffusion equation from the heat kernel

## iv. References

A. Einstein, *On the Motion of Small Particles Suspended in Liquids at Rest Required by the
Molecular-Kinetic Theory of Heat*, Annalen der Physik 17 (1905), 549–560, §§3–5,
[Translation](https://personal.lse.ac.uk/robert49/teaching/ph232/pdf/einstein-brownianmotion.pdf).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal Topology
open MathlibExt.Analysis.PDE.HeatKernel

namespace EinsteinBrownianMotion

/-! ## A. Equilibrium and transport -/

/-- Assume osmotic balance `ρ * F = kB * T * g` and zero net flux `ρ * F / ζ = D * g`,
with `ζ ≠ 0` and `g ≠ 0`. Then `D = kB * T / ζ`. Here `ρ` is number density, `F` force per
particle, `g` the local density gradient, and `ζ` linear drag. The balances are equations 18
and 23, with the Stokes drag `6πkP` in equation 23 generalized to `ζ`. The nonzero gradient
permits cancellation; uniform density does not determine `D`. -/
theorem einsteinRelation (kB : BoltzmannConstant) (T ρ F g D ζ : ℝ)
    (hζ : ζ ≠ 0) (hg : g ≠ 0)
    (hosmotic : -F * ρ + (kB : ℝ) * T * g = 0)
    (hflux : ρ * F / ζ - D * g = 0) : D = (kB : ℝ) * T / ζ := by
  apply (eq_div_iff hζ).2
  apply mul_right_cancel₀ hg
  have hforce : ρ * F = (kB : ℝ) * T * g := by nlinarith [hosmotic]
  have hdrag : ρ * F = D * g * ζ := (div_eq_iff hζ).mp (sub_eq_zero.mp hflux)
  nlinarith [hforce, hdrag]

/-- At a spatial point `x`, assume `ρ(x) * F = kB * T * ρ'(x)` and
`ρ(x) * F / ζ = D * ρ'(x)`, with `ζ ≠ 0` and `ρ'(x) ≠ 0`. Then `D = kB * T / ζ`.
The derivative is `deriv ρ x`; its nonzero value excludes uniform density and Lean's zero
default for a nonexistent derivative. The balances are equations 18 and 23, with the Stokes
drag `6πkP` in equation 23 generalized to `ζ`. -/
theorem einsteinRelation_of_density (kB : BoltzmannConstant) (T : ℝ) (ρ : ℝ → ℝ)
    (x F D ζ : ℝ) (hζ : ζ ≠ 0) (hgradient : deriv ρ x ≠ 0)
    (hosmotic : -F * ρ x + (kB : ℝ) * T * deriv ρ x = 0)
    (hflux : ρ x * F / ζ - D * deriv ρ x = 0) : D = (kB : ℝ) * T / ζ := by
  exact einsteinRelation kB T (ρ x) F (deriv ρ x) D ζ hζ hgradient hosmotic hflux

/-- Assume `ρ * F = kB * T * g`, `ρ * F / ζ = D * g`, `ζ ≠ 0`, `g ≠ 0`, and the Stokes
drag law `ζ = 6πηa`. Then `D = kB * T / (6πηa)`, the sphere formula of equation 24.
Here `η` is fluid viscosity and `a` sphere radius in consistent units. The constitutive drag
law is assumed, not derived from fluid mechanics. -/
theorem stokesEinsteinRelation (kB : BoltzmannConstant) (T ρ F g D ζ η a : ℝ)
    (hζ : ζ ≠ 0) (hg : g ≠ 0)
    (hosmotic : -F * ρ + (kB : ℝ) * T * g = 0)
    (hflux : ρ * F / ζ - D * g = 0)
    (hStokes : ζ = 6 * Real.pi * η * a) :
    D = (kB : ℝ) * T / (6 * Real.pi * η * a) := by
  rw [einsteinRelation kB T ρ F g D ζ hζ hg hosmotic hflux, hStokes]

/-! ## B. The explicit displacement density -/

/-- The normalized one-dimensional displacement density of equation 36 is
`displacementDensity D t x = exp (-x² / (4Dt)) / sqrt (4πDt)` for `D > 0`, `t > 0`.
Here `D` is nonnegative and `t` is real, allowing time differentiation. Lean's totalized
formula is zero when `D = 0` or `t ≤ 0`; at those values it is not a probability density. -/
noncomputable def displacementDensity (D : ℝ≥0) (t x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (4 * (D : ℝ) * t)) / Real.sqrt (4 * Real.pi * D * t)

/-- For nonnegative `D` and `t`,
`displacementDensity D t x = gaussianPDFReal 0 (2 * D * t) x`: the explicit density has the
canonical Gaussian formula with mean zero and variance parameter `2Dt`. At a zero boundary
both functions are zero; normalization and moment calculations are separate results. -/
lemma displacementDensity_eq_gaussianPDFReal (D t : ℝ≥0) (x : ℝ) :
    displacementDensity D t x = gaussianPDFReal 0 (2 * D * t) x := by
  unfold displacementDensity gaussianPDFReal
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, sub_zero]
  rw [show 2 * Real.pi * (2 * (D : ℝ) * t) = 4 * Real.pi * D * t by ring,
    show 2 * (2 * (D : ℝ) * t) = 4 * D * t by ring]
  rw [div_eq_mul_inv, mul_comm]

/-- For nonnegative `D` and real `t`, the combined-root expression equals the paper's
split-root formula with particle count one:
`displacementDensity D t x = exp (-x²/(4Dt)) / (sqrt (4πD) * sqrt t)` (equation 36).
Both sides are totalized to zero for `D = 0` or `t ≤ 0`. -/
lemma displacementDensity_paper_formula (D : ℝ≥0) (t x : ℝ) :
    displacementDensity D t x =
      1 / Real.sqrt (4 * Real.pi * D) *
        Real.exp (-x ^ 2 / (4 * (D : ℝ) * t)) / Real.sqrt t := by
  unfold displacementDensity
  rw [Real.sqrt_mul (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) D.coe_nonneg)]
  simp only [div_eq_mul_inv, mul_inv, one_mul]
  ring

/-- For nonnegative diffusivity `D`, nonnegative time `t`, and every real `x`,
`0 ≤ displacementDensity D t x`, including the zero-diffusivity and zero-time boundaries. -/
lemma displacementDensity_nonneg (D t : ℝ≥0) (x : ℝ) :
    0 ≤ displacementDensity D t x := by
  rw [displacementDensity_eq_gaussianPDFReal]
  exact gaussianPDFReal_nonneg 0 (2 * D * t) x

/-- For nonnegative `D` and `t`, `x ↦ displacementDensity D t x` is Lebesgue integrable:
its absolute value has finite integral. At either zero boundary the function is zero,
so integrability there does not assert normalization to one. -/
lemma integrable_displacementDensity (D t : ℝ≥0) :
    Integrable (displacementDensity D t) := by
  rw [show displacementDensity D t = gaussianPDFReal 0 (2 * D * t) from
    funext (displacementDensity_eq_gaussianPDFReal D t)]
  exact integrable_gaussianPDFReal 0 (2 * D * t)

/-- For `D > 0` and `t > 0`, `∫ x, displacementDensity D t x = 1` with respect to Lebesgue
measure. This is the unit-mass condition in equation 35, with particle count `n = 1`,
for the density formula of equation 36. -/
theorem integral_displacementDensity (D t : ℝ≥0) (hD : 0 < D) (ht : 0 < t) :
    ∫ x, displacementDensity D t x = 1 := by
  simp_rw [displacementDensity_eq_gaussianPDFReal]
  exact integral_gaussianPDFReal_eq_one 0
    (mul_ne_zero (mul_ne_zero two_ne_zero hD.ne') ht.ne')

/-- For `D > 0` and `t > 0`,
`gaussianReal 0 (2 * D * t) = volume.withDensity (fun x => ofReal (displacementDensity D t x))`,
where `ofReal` takes values in the extended nonnegative reals. Thus the Gaussian law has
Lebesgue density `exp (-x²/(4Dt))/sqrt (4πDt)`. At zero time or zero diffusivity the law
instead has a point mass at the origin. -/
lemma displacementLaw_eq_withDensity (D t : ℝ≥0) (hD : 0 < D) (ht : 0 < t) :
    gaussianReal 0 (2 * D * t) =
      volume.withDensity (fun x => ENNReal.ofReal (displacementDensity D t x)) := by
  rw [gaussianReal_of_var_ne_zero 0
    (mul_ne_zero (mul_ne_zero two_ne_zero hD.ne') ht.ne')]
  congr 1
  funext x
  exact congrArg ENNReal.ofReal (displacementDensity_eq_gaussianPDFReal D t x).symm

/-! ## C. Second moment and root-mean-square displacement -/

/-- For nonnegative `D` and `t`, the squared displacement `x ↦ x²` is integrable under
`gaussianReal 0 (2 * D * t)`, so its absolute second moment is finite. This includes both
Dirac boundaries `D = 0` and `t = 0`. -/
lemma integrable_sq_displacement (D t : ℝ≥0) :
    Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 (2 * D * t)) := by
  exact (memLp_id_gaussianReal (μ := 0) (v := 2 * D * t) 2).integrable_sq

/-- For nonnegative `D` and `t`, the actual second moment is
`∫ x, x² ∂gaussianReal 0 (2 * D * t) = 2Dt` (equation 37), including both zero boundaries.
The proof uses Mathlib's calculated Gaussian variance and calculated zero mean. -/
theorem mean_sq_displacement (D t : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (2 * D * t) = 2 * (D : ℝ) * t := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 2 * D * t)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
  simpa only [sub_zero, NNReal.coe_mul, NNReal.coe_ofNat] using h

/-- For `D > 0` and `t > 0`, `x ↦ x² * displacementDensity D t x` is Lebesgue integrable,
so the density-weighted squared displacement has a finite absolute integral. -/
lemma integrable_sq_mul_displacementDensity (D t : ℝ≥0) (hD : 0 < D) (ht : 0 < t) :
    Integrable (fun x : ℝ => x ^ 2 * displacementDensity D t x) := by
  have h := integrable_sq_displacement D t
  rw [displacementLaw_eq_withDensity D t hD ht] at h
  have hw := (integrable_withDensity_iff_integrable_smul'
    (show Measurable (fun x => ENNReal.ofReal (displacementDensity D t x)) by
      unfold displacementDensity
      fun_prop)
    (ae_of_all volume (fun _ => ENNReal.ofReal_lt_top))).mp h
  simpa [ENNReal.toReal_ofReal, displacementDensity_nonneg, smul_eq_mul, mul_comm] using hw

/-- For `D > 0` and `t > 0`,
`∫ x, x² * displacementDensity D t x = 2Dt` with respect to Lebesgue measure.
This calculates the second moment in equation 37 from the normalized density of equation 36. -/
theorem integral_sq_mul_displacementDensity (D t : ℝ≥0) (hD : 0 < D) (ht : 0 < t) :
    ∫ x : ℝ, x ^ 2 * displacementDensity D t x = 2 * (D : ℝ) * t := by
  have h := integral_gaussianReal_eq_integral_smul (μ := 0) (v := 2 * D * t)
    (f := fun x : ℝ => x ^ 2)
    (mul_ne_zero (mul_ne_zero two_ne_zero hD.ne') ht.ne')
  rw [mean_sq_displacement] at h
  simp only [smul_eq_mul] at h
  calc
    _ = ∫ x : ℝ, gaussianPDFReal 0 (2 * D * t) x * x ^ 2 := by
      apply integral_congr_ae
      exact ae_of_all volume (fun x => by
        change x ^ 2 * displacementDensity D t x = gaussianPDFReal 0 (2 * D * t) x * x ^ 2
        rw [displacementDensity_eq_gaussianPDFReal, mul_comm])
    _ = 2 * (D : ℝ) * t := h.symm

/-- For nonnegative `D` and `t`, the root-mean-square displacement is
`sqrt (∫ x, x² ∂gaussianReal 0 (2 * D * t)) = sqrt (2Dt)` (equations 37 and 39).
This is the square root of the actual second moment and includes both zero boundaries. -/
theorem rms_displacement (D t : ℝ≥0) :
    Real.sqrt (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (2 * D * t)) =
      Real.sqrt (2 * (D : ℝ) * t) := by
  rw [mean_sq_displacement]

/-- Assume `ρ * F = kB * T * g`, `ρ * F / ζ = D * g`, `ζ ≠ 0`, `g ≠ 0`, and Stokes drag
`ζ = 6πηa`, with nonnegative `D` and `t`. Then the actual root-mean-square displacement is
`sqrt (∫ x, x² ∂gaussianReal 0 (2 * D * t)) = sqrt t * sqrt (kB * T / (3πηa))` (equation 40).
Here `η` is fluid viscosity and `a` sphere radius in consistent units. -/
theorem rms_displacement_stokes (kB : BoltzmannConstant) (T ρ F g ζ η a : ℝ) (D t : ℝ≥0)
    (hζ : ζ ≠ 0) (hg : g ≠ 0)
    (hosmotic : -F * ρ + (kB : ℝ) * T * g = 0)
    (hflux : ρ * F / ζ - (D : ℝ) * g = 0) (hStokes : ζ = 6 * Real.pi * η * a) :
    Real.sqrt (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (2 * D * t)) =
      Real.sqrt (t : ℝ) * Real.sqrt ((kB : ℝ) * T / (3 * Real.pi * η * a)) := by
  rw [rms_displacement]
  have h := stokesEinsteinRelation kB T ρ F g D ζ η a hζ hg hosmotic hflux hStokes
  rw [h]
  have hfactor : 2 * ((kB : ℝ) * T / (6 * Real.pi * η * a)) * t =
      (t : ℝ) * ((kB : ℝ) * T / (3 * Real.pi * η * a)) := by
    rw [show 6 * Real.pi * η * a = 2 * (3 * Real.pi * η * a) by ring,
      div_mul_eq_div_div]
    ring
  rw [hfactor, Real.sqrt_mul t.coe_nonneg]

/-! ## D. Zero-time and zero-diffusivity boundaries -/

/-- For nonnegative `D`, `gaussianReal 0 (2 * D * 0) = Measure.dirac 0`:
all zero-time displacement probability is concentrated at the origin. The point-source
initial condition of equation 35 is a measure and has no Lebesgue density. -/
lemma displacementLaw_zero_time (D : ℝ≥0) :
    gaussianReal 0 (2 * D * 0) = Measure.dirac 0 := by
  simp

/-- For nonnegative `t`, `gaussianReal 0 (2 * 0 * t) = Measure.dirac 0`:
zero diffusivity leaves all displacement probability concentrated at the origin. -/
lemma displacementLaw_zero_diffusivity (t : ℝ≥0) :
    gaussianReal 0 (2 * 0 * t) = Measure.dirac 0 := by
  simp

/-- For nonnegative `D` and every real `x`, `displacementDensity D 0 x = 0`.
This totalized zero-time formula is not a density for the Dirac probability law. -/
lemma displacementDensity_zero_time (D : ℝ≥0) (x : ℝ) :
    displacementDensity D 0 x = 0 := by
  simp [displacementDensity]

/-- For nonnegative `t` and every real `x`, `displacementDensity 0 t x = 0`.
This totalized zero-diffusivity formula is not a probability density. -/
lemma displacementDensity_zero_diffusivity (t : ℝ≥0) (x : ℝ) :
    displacementDensity 0 t x = 0 := by
  simp [displacementDensity]

/-- For `D > 0` and real `t > 0`,
`displacementDensity D t x = heatKernel ℝ (D * t) x = exp (-x²/(4Dt))/sqrt (4πDt)`.
This identifies Einstein's normalized formula with the canonical one-dimensional heat
kernel at rescaled time `D * t`. It makes no claim about the heat kernel at negative time. -/
lemma displacementDensity_eq_heatKernel (D : ℝ≥0) (t x : ℝ) (hD : 0 < D) (ht : 0 < t) :
    displacementDensity D t x = heatKernel ℝ ((D : ℝ) * t) x := by
  unfold displacementDensity heatKernel
  simp only [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs]
  rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring,
    Real.rpow_neg (show 0 ≤ 4 * Real.pi * ((D : ℝ) * t) by positivity),
    ← Real.sqrt_eq_rpow]
  simp only [mul_assoc]
  rw [div_eq_mul_inv, mul_comm]

/-! ## E. Diffusion equation from the heat kernel -/

/-- For `D > 0` and real `t > 0`, the explicit density `f(x,t) = displacementDensity D t x`
satisfies `∂t f = D * ∂x² f` (equation 34), with the spatial side represented by
`D * deriv (deriv (displacementDensity D t)) x`. The proof reuses the canonical heat kernel's
heat equation along the time rescaling `s ↦ D * s`. It asserts neither uniqueness nor a
continuum limit from discrete displacements. -/
theorem displacementDensity_heatEquation (D : ℝ≥0) (t x : ℝ)
    (hD : 0 < D) (ht : 0 < t) :
    deriv (fun s : ℝ => displacementDensity D s x) t =
      (D : ℝ) * deriv (deriv (displacementDensity D t)) x := by
  have htime : (fun s : ℝ => displacementDensity D s x) =ᶠ[𝓝 t]
      (fun s => heatKernel ℝ ((D : ℝ) * s) x) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact displacementDensity_eq_heatKernel D s x hD hs
  have hspace : displacementDensity D t = heatKernel ℝ ((D : ℝ) * t) :=
    funext (fun y => displacementDensity_eq_heatKernel D t y hD ht)
  have h := (heatKernel_hasDerivAt_time_eq_laplacian
    (mul_pos (NNReal.coe_pos.mpr hD) ht) x).comp t ((hasDerivAt_id t).const_mul (D : ℝ))
  rw [htime.deriv_eq, hspace]
  simpa only [Function.comp_def, InnerProductSpace.laplacian_eq_iteratedDeriv_real,
    iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero, mul_one, mul_comm] using h.deriv

end EinsteinBrownianMotion
