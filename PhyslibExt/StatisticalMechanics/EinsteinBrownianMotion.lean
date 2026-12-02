/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Physlib.StatisticalMechanics.BoltzmannConstant
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Einstein's Brownian displacement law

The equilibrium diffusion coefficient and the one-dimensional displacement law of 1905.

## i. Overview

Local osmotic equilibrium and zero net particle flux determine the diffusion coefficient
when the drag coefficient and density gradient are nonzero. Stokes drag is an explicit
constitutive assumption.
The positive-time displacement density is connected to Mathlib's Gaussian probability measure;
its second moment is an actual integral, rather than a definition of variance.
The zero-time law is a Dirac measure, with no Lebesgue density.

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
- `displacementDensity_heatEquation`: direct diffusion-equation verification

## iii. Table of contents

- A. Equilibrium and transport
- B. The explicit displacement density
- C. Second moment and root-mean-square displacement
- D. Zero-time and zero-diffusivity boundaries
- E. Direct heat-equation verification

## iv. References

A. Einstein, *On the Motion of Small Particles Suspended in Liquids at Rest Required by the
Molecular-Kinetic Theory of Heat*, Annalen der Physik 17 (1905), 549–560, §§3–5,
[Translation](https://personal.lse.ac.uk/robert49/teaching/ph232/pdf/einstein-brownianmotion.pdf).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace EinsteinBrownianMotion

/-! ## A. Equilibrium and transport -/

/-- Einstein's relation follows from osmotic equilibrium (equation 18) and vanishing total
particle flux (equation 23, with the Stokes drag `6πkP` replaced by general linear drag `ζ`).
Assumes a nonzero drag coefficient `ζ` and a nonzero density gradient `g`. Here `ρ` is number
density and `F` is force per particle. The nonzero gradient is needed for cancellation:
uniform density does not identify the diffusion coefficient. -/
theorem einsteinRelation (kB : BoltzmannConstant) (T ρ F g D ζ : ℝ)
    (hζ : ζ ≠ 0) (hg : g ≠ 0)
    (hosmotic : -F * ρ + (kB : ℝ) * T * g = 0)
    (hflux : ρ * F / ζ - D * g = 0) : D = (kB : ℝ) * T / ζ := by
  apply (eq_div_iff hζ).2
  apply mul_right_cancel₀ hg
  have hforce : ρ * F = (kB : ℝ) * T * g := by nlinarith [hosmotic]
  have hdrag : ρ * F = D * g * ζ := (div_eq_iff hζ).mp (sub_eq_zero.mp hflux)
  nlinarith [hforce, hdrag]

/-- The equilibrium derivation with an actual spatial number-density function. Assumes osmotic
equilibrium and zero net particle flux, evaluated at `x`, with nonzero drag coefficient `ζ` and
nonzero spatial derivative `deriv ρ x`. The flux balance generalizes equation 23 by replacing
Stokes drag `6πkP` with `ζ`. The nonzero derivative excludes uniform density and rules out Lean's
zero default for a nonexistent derivative. -/
theorem einsteinRelation_of_density (kB : BoltzmannConstant) (T : ℝ) (ρ : ℝ → ℝ)
    (x F D ζ : ℝ) (hζ : ζ ≠ 0) (hgradient : deriv ρ x ≠ 0)
    (hosmotic : -F * ρ x + (kB : ℝ) * T * deriv ρ x = 0)
    (hflux : ρ x * F / ζ - D * deriv ρ x = 0) : D = (kB : ℝ) * T / ζ := by
  exact einsteinRelation kB T (ρ x) F (deriv ρ x) D ζ hζ hgradient hosmotic hflux

/-- Given osmotic equilibrium and zero net particle flux, with nonzero drag coefficient `ζ`
and nonzero density gradient `g`, substitution of the constitutive Stokes drag law
`ζ = 6πηa` gives the sphere formula (equation 24). This theorem assumes that drag law;
it does not derive it from fluid mechanics. -/
theorem stokesEinsteinRelation (kB : BoltzmannConstant) (T ρ F g D ζ η a : ℝ)
    (hζ : ζ ≠ 0) (hg : g ≠ 0)
    (hosmotic : -F * ρ + (kB : ℝ) * T * g = 0)
    (hflux : ρ * F / ζ - D * g = 0)
    (hStokes : ζ = 6 * Real.pi * η * a) :
    D = (kB : ℝ) * T / (6 * Real.pi * η * a) := by
  rw [einsteinRelation kB T ρ F g D ζ hζ hg hosmotic hflux, hStokes]

/-! ## B. The explicit displacement density -/

/-- The normalized density of equation 36, in combined-root form. It is a probability density
only for `D > 0` and `t > 0`. For nonpositive time or zero diffusivity its totalized value is
zero, whereas at the physical zero boundaries the
probability law is a Dirac measure. -/
noncomputable def displacementDensity (D : ℝ≥0) (t x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (4 * (D : ℝ) * t)) / Real.sqrt (4 * Real.pi * D * t)

/-- The explicit displacement density is the canonical Gaussian density with variance `2Dt`.
This identity is algebraic; normalization and moment calculations are proved separately. -/
lemma displacementDensity_eq_gaussianPDFReal (D t : ℝ≥0) (x : ℝ) :
    displacementDensity D t x = gaussianPDFReal 0 (2 * D * t) x := by
  unfold displacementDensity gaussianPDFReal
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, sub_zero]
  rw [show 2 * Real.pi * (2 * (D : ℝ) * t) = 4 * Real.pi * D * t by ring,
    show 2 * (2 * (D : ℝ) * t) = 4 * D * t by ring]
  rw [div_eq_mul_inv, mul_comm]

/-- The combined-root density agrees with the split-root expression in equation 36 after
normalizing the number of particles to one. -/
lemma displacementDensity_paper_formula (D : ℝ≥0) (t x : ℝ) :
    displacementDensity D t x =
      1 / Real.sqrt (4 * Real.pi * D) *
        Real.exp (-x ^ 2 / (4 * (D : ℝ) * t)) / Real.sqrt t := by
  unfold displacementDensity
  rw [Real.sqrt_mul (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) D.coe_nonneg)]
  simp only [div_eq_mul_inv, mul_inv, one_mul]
  ring

/-- The explicit displacement density is nonnegative, including its zero boundaries. -/
lemma displacementDensity_nonneg (D t : ℝ≥0) (x : ℝ) :
    0 ≤ displacementDensity D t x := by
  rw [displacementDensity_eq_gaussianPDFReal]
  exact gaussianPDFReal_nonneg 0 (2 * D * t) x

/-- The explicit displacement density is Lebesgue integrable. At a zero boundary it is
integrable as the zero function, but does not normalize to a probability density. -/
lemma integrable_displacementDensity (D t : ℝ≥0) :
    Integrable (displacementDensity D t) := by
  rw [show displacementDensity D t = gaussianPDFReal 0 (2 * D * t) from
    funext (displacementDensity_eq_gaussianPDFReal D t)]
  exact integrable_gaussianPDFReal 0 (2 * D * t)

/-- At positive diffusivity and time, the explicit density integrates to one (equation 36). -/
theorem integral_displacementDensity (D t : ℝ≥0) (hD : 0 < D) (ht : 0 < t) :
    ∫ x, displacementDensity D t x = 1 := by
  simp_rw [displacementDensity_eq_gaussianPDFReal]
  exact integral_gaussianPDFReal_eq_one 0
    (mul_ne_zero (mul_ne_zero two_ne_zero hD.ne') ht.ne')

/-- At strictly positive diffusivity and time, the Gaussian displacement law has the paper's
explicit density with respect to Lebesgue measure. At zero time or zero diffusivity the law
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

/-- The square of displacement is integrable under its Gaussian probability law, at positive
time and at the Dirac boundaries alike. -/
lemma integrable_sq_displacement (D t : ℝ≥0) :
    Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 (2 * D * t)) := by
  exact (memLp_id_gaussianReal (μ := 0) (v := 2 * D * t) 2).integrable_sq

/-- The actual expected squared displacement is `2Dt` (equation 37), including zero time.
The proof uses Mathlib's calculated Gaussian variance and its calculated zero mean. -/
theorem mean_sq_displacement (D t : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (2 * D * t) = 2 * (D : ℝ) * t := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 2 * D * t)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
  simpa only [sub_zero, NNReal.coe_mul, NNReal.coe_ofNat] using h

/-- The density-weighted squared displacement is Lebesgue integrable for positive `D` and `t`.
This prevents a totalized nonintegrable integral from masquerading as a moment calculation. -/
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

/-- For strictly positive diffusivity and time, integration against the paper's explicit
density gives the actual second moment `2Dt`. This is a Lebesgue integral of `x²` times the
normalized density in equation 36. -/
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

/-- The root-mean-square displacement is the square root of the actual second moment,
namely `sqrt (2Dt)` (equations 37 and 39), including zero time. -/
theorem rms_displacement (D t : ℝ≥0) :
    Real.sqrt (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (2 * D * t)) =
      Real.sqrt (2 * (D : ℝ) * t) := by
  rw [mean_sq_displacement]

/-- Eliminating the equilibrium diffusion coefficient gives the sphere's RMS formula
in equation 40. Assumes osmotic equilibrium and zero net particle flux, with nonzero drag
coefficient `ζ` and nonzero density gradient `g`, and the Stokes drag law `ζ = 6πηa`.
Diffusivity and time are nonnegative. The quantity under the square root is the actual
second-moment integral of the Gaussian displacement law. -/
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

/-- At time zero the entire displacement probability is concentrated at the origin.
The point-source initial condition is a measure, not a Lebesgue density. -/
lemma displacementLaw_zero_time (D : ℝ≥0) :
    gaussianReal 0 (2 * D * 0) = Measure.dirac 0 := by
  simp

/-- Zero diffusivity also leaves the displacement concentrated at the origin. -/
lemma displacementLaw_zero_diffusivity (t : ℝ≥0) :
    gaussianReal 0 (2 * 0 * t) = Measure.dirac 0 := by
  simp

/-- The totalized formula at zero time is zero; it is not the density of the Dirac law. -/
lemma displacementDensity_zero_time (D : ℝ≥0) (x : ℝ) :
    displacementDensity D 0 x = 0 := by
  simp [displacementDensity]

/-- The totalized formula at zero diffusivity is zero, not a probability density. -/
lemma displacementDensity_zero_diffusivity (t : ℝ≥0) (x : ℝ) :
    displacementDensity 0 t x = 0 := by
  simp [displacementDensity]

/-! ## E. Direct heat-equation verification -/

private lemma hasDerivAt_density_space (D : ℝ≥0) (t x : ℝ) (hD : 0 < D) (ht : 0 < t) :
    HasDerivAt (displacementDensity D t)
      (-x / (2 * (D : ℝ) * t) * displacementDensity D t x) x := by
  have h := ((((hasDerivAt_id x).pow 2).neg.div_const (4 * (D : ℝ) * t)).exp).div_const
    (Real.sqrt (4 * Real.pi * D * t))
  have hd : (D : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hD).ne'
  have hq : Real.sqrt (4 * Real.pi * D * t) ≠ 0 :=
    (Real.sqrt_pos.2 (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (NNReal.coe_pos.mpr hD)) ht)).ne'
  convert h using 1 <;> try rfl
  dsimp [displacementDensity, Pi.pow_apply, Pi.neg_apply]
  field_simp
  ring

private lemma hasDerivAt_deriv_density_space (D : ℝ≥0) (t x : ℝ)
    (hD : 0 < D) (ht : 0 < t) :
    HasDerivAt (deriv (displacementDensity D t))
      ((x ^ 2 / (4 * (D : ℝ) ^ 2 * t ^ 2) - 1 / (2 * (D : ℝ) * t)) *
        displacementDensity D t x) x := by
  have heq : deriv (displacementDensity D t) =
      fun y => -y / (2 * (D : ℝ) * t) * displacementDensity D t y :=
    funext (fun y => (hasDerivAt_density_space D t y hD ht).deriv)
  rw [heq]
  have h := ((hasDerivAt_id x).neg.div_const (2 * (D : ℝ) * t)).mul
    (hasDerivAt_density_space D t x hD ht)
  have hd : (D : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hD).ne'
  have ht' : t ≠ 0 := ht.ne'
  convert h using 1 <;> try rfl
  dsimp
  field_simp
  ring

private lemma hasDerivAt_density_time (D : ℝ≥0) (t x : ℝ) (hD : 0 < D) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => displacementDensity D s x)
      ((x ^ 2 / (4 * (D : ℝ) * t ^ 2) - 1 / (2 * t)) *
        displacementDensity D t x) t := by
  have hd : (D : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hD).ne'
  have ht' : t ≠ 0 := ht.ne'
  have hq : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have ha : Real.sqrt (4 * Real.pi * D) ≠ 0 :=
    (Real.sqrt_pos.2 (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (NNReal.coe_pos.mpr hD))).ne'
  have hden : 4 * (D : ℝ) * t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hd) ht'
  have he := ((hasDerivAt_const t (-x ^ 2)).div
    ((hasDerivAt_id t).const_mul (4 * (D : ℝ))) hden).exp
  have h := (he.const_mul (1 / Real.sqrt (4 * Real.pi * D))).div
    (Real.hasDerivAt_sqrt ht') hq
  rw [show (fun s : ℝ => displacementDensity D s x) =
    (fun s => 1 / Real.sqrt (4 * Real.pi * D) *
      Real.exp (-x ^ 2 / (4 * (D : ℝ) * s)) / Real.sqrt s) from
        funext (fun s => displacementDensity_paper_formula D s x)]
  rw [displacementDensity_paper_formula]
  convert h using 1 <;> try rfl
  dsimp
  field_simp
  rw [Real.sq_sqrt ht.le]
  ring

/-- At strictly positive diffusivity `D` and time `t`, the explicit density solves the
diffusion equation (equation 34). The proof establishes both time and twice-space derivatives
before comparing them; it does not assert uniqueness or derive a continuum limit from
discrete displacements. -/
theorem displacementDensity_heatEquation (D : ℝ≥0) (t x : ℝ)
    (hD : 0 < D) (ht : 0 < t) :
    deriv (fun s : ℝ => displacementDensity D s x) t =
      (D : ℝ) * deriv (deriv (displacementDensity D t)) x := by
  rw [(hasDerivAt_density_time D t x hD ht).deriv,
    (hasDerivAt_deriv_density_space D t x hD ht).deriv]
  have hd : (D : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hD).ne'
  have ht' : t ≠ 0 := ht.ne'
  field_simp

end EinsteinBrownianMotion
