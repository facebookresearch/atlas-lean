/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.WrappedGaussianScore
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import CSLibExt.Crypto.CircularRegression
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Wrapped Gaussian and von Mises models for angular diffusion

Equation (12) of García-Portugués et al. describes the two-time law of **wrapped Euclidean OU**
with stationary initial winding. It is an approximation, not a transition semigroup for the
wrapped-normal Langevin diffusion (8). The von Mises model (1) has its own sinusoidal drift.
-/

@[expose] public section

open MeasureTheory Matrix WithLp ProbabilityTheory ProbabilityTheory.AngularGaussian
open Cslib.Crypto.CircularRegression (vonMisesDensity besselI0)
open scoped ENNReal

namespace Biology.ToroidalLangevin

variable {p : ℕ}

/-- For elapsed time `t`, drift matrix `A`, centre `μ`, initial angular lift `x`, and winding
`m`, the Euclidean OU mean is `μ + exp(-tA)(x+2πm-μ)`. The formula is defined for real `t`;
the transition model uses `t ≥ 0`.

Sources: García-Portugués et al., *Toroidal Diffusions and Protein Structure Evolution*,
arXiv:1804.00285v2, §2.2.2, equation (12). -/
noncomputable def ouWindingMean (t : ℝ) (A : Matrix (Fin p) (Fin p) ℝ) (μ x : Fin p → ℝ)
    (m : Fin p → ℤ) : Fin p → ℝ :=
  μ + NormedSpace.exp ((-t) • A) *ᵥ (liftAngle x m - μ)

/-- The integrated OU noise covariance `Γₜ = ∫₀ᵗ exp(-sA) S exp(-sA)ᵀ ds`. The integral
is oriented for negative `t`; the transition model takes `t > 0` and `S` positive definite.

Sources: García-Portugués et al., arXiv:1804.00285v2, §2.2.2, just before equation (12). -/
noncomputable def ouNoiseCovariance (t : ℝ) (A S : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  fun i j => ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((-s) • A) * S * (NormedSpace.exp ((-s) • A))ᵀ) i j

/-- For `A,S,μ`, real time `t`, initial representative `x` and final representative `y`, this
is `∑ₘ wₘ(x) fWN(y; μₜᵐ, Γₜ)` in nonnegative extended reals. The weights use
`C = ½ A⁻¹S`. As a conditional density the formula applies to stationary wrapped OU, for
positive definite `C` and `Γₜ` at positive time, not to the Langevin diffusion itself. Outside
this domain it denotes only the totalized series (`ofReal` clips negative summands to zero).

Sources: García-Portugués et al., arXiv:1804.00285v2, §2.2.2, equation (12). -/
noncomputable def wrappedOUConditional (t : ℝ) (A S : Matrix (Fin p) (Fin p) ℝ)
    (μ x y : Fin p → ℝ) : ℝ≥0∞ :=
  ∑' m, ENNReal.ofReal (windingWeight μ ((1 / 2 : ℝ) • (A⁻¹ * S)) x m) *
    ENNReal.ofReal (wrappedNormalDensity (ouWindingMean t A μ x m) (ouNoiseCovariance t A S) y)

/-- Given `A,S,μ`, initial angle `x`, and time `t` for which the integrated OU covariance `Γₜ`
is positive definite, integrating the wrapped OU series over the angular cell against any
measurable nonnegative extended-real test `g` invariant under all windings is the weighted sum
of the ordinary Gaussian expectations with means `μₜᵐ` and covariance `Γₜ`. This identity does
not need positivity of `½A⁻¹S`; those coefficients are probability weights when it is positive
definite. It proves the integration formula for the winding sampling procedure in (12).

Sources: García-Portugués et al., arXiv:1804.00285v2, §2.2.2, equation (12) and sampling steps. -/
theorem wrappedOUConditional_lintegral (t : ℝ) (A S : Matrix (Fin p) (Fin p) ℝ)
    (μ x : Fin p → ℝ) (hΓ : (ouNoiseCovariance t A S).PosDef)
    {g : EuclideanSpace ℝ (Fin p) → ℝ≥0∞} (hg : Measurable g)
    (hper : ∀ y k, g (toLp 2 (liftAngle (ofLp y) k)) = g y) :
    ∫⁻ y in angleCell p, wrappedOUConditional t A S μ x (ofLp y) * g y =
      ∑' m, ENNReal.ofReal (windingWeight μ ((1 / 2 : ℝ) • (A⁻¹ * S)) x m) *
        ∫⁻ y, g y ∂multivariateGaussian (toLp 2 (ouWindingMean t A μ x m))
          (ouNoiseCovariance t A S) := by
  let w := fun m => ENNReal.ofReal (windingWeight μ ((1 / 2 : ℝ) • (A⁻¹ * S)) x m)
  let f := fun m (y : EuclideanSpace ℝ (Fin p)) => ENNReal.ofReal
    (wrappedNormalDensity (ouWindingMean t A μ x m) (ouNoiseCovariance t A S) (ofLp y))
  have hmeas (m : Fin p → ℤ) : Measurable (f m) := by
    apply ENNReal.measurable_ofReal.comp
    unfold wrappedNormalDensity
    apply Measurable.tsum
    intro k
    unfold liftAngle MetaMathlibExt.multivariateGaussianPDFReal
    fun_prop
  change ∫⁻ y in angleCell p, (∑' m, w m * f m y) * g y = _
  simp_rw [← ENNReal.tsum_mul_right, mul_assoc]
  have hm (m) : Measurable fun y => w m * (f m y * g y) :=
    measurable_const.mul ((hmeas m).mul hg)
  rw [lintegral_tsum (fun m => (hm m).aemeasurable)]
  apply tsum_congr
  intro m
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact congrArg (w m * ·) (lintegral_wrappedNormalDensity _ hΓ hg hper)

/-- At every real angle `θ`, the stationary flux of the sinusoidal drift `α sin(μ-θ)` with
constant noise `σ ≠ 0` vanishes for the von Mises density of mean `μ` and concentration
`2α/σ²`. This differential identity, in particular for `α,σ > 0` as in the model, is separate
from the wrapped normal law.

Sources: García-Portugués et al., arXiv:1804.00285v2, §2, equations (1) and (4). -/
theorem vonMises_zeroFlux (α σ μ θ : ℝ) (hσ : σ ≠ 0) :
    α * Real.sin (μ - θ) * vonMisesDensity μ (2 * α / σ ^ 2) θ -
      σ ^ 2 / 2 * deriv (vonMisesDensity μ (2 * α / σ ^ 2)) θ = 0 := by
  let κ := 2 * α / σ ^ 2
  have hd := (((((hasDerivAt_id θ).sub_const μ).cos).const_mul κ).exp).div_const
    (2 * Real.pi * besselI0 κ)
  change _ - _ * deriv (fun u => Real.exp (κ * Real.cos (u - μ)) /
    (2 * Real.pi * besselI0 κ)) θ = 0
  simp only [id_eq] at hd
  rw [hd.deriv]
  unfold vonMisesDensity
  rw [show μ - θ = -(θ - μ) by ring, Real.sin_neg]
  dsimp [κ]
  field_simp [hσ]
  ring

/-- Suppose `A` has invertible determinant and `C = ½A⁻¹S` is positive definite. For every
centre `μ`, angle representative `x` and coordinate `i`, half the directional log-density
derivative along row `i` of `S` is the winding-weighted mean of `[A(μ-x-2πk)]ᵢ`. This is the
`i`th component of the constant-diffusivity Langevin drift of the wrapped normal. The statement
is a density derivative and does not assert existence of sample paths.

Sources: García-Portugués et al., arXiv:1804.00285v2, §2.1, equations (6)–(8). -/
theorem wrappedNormal_langevinDrift (A S : Matrix (Fin p) (Fin p) ℝ) (hA : IsUnit A.det)
    (hC : ((1 / 2 : ℝ) • (A⁻¹ * S)).PosDef) (μ x : Fin p → ℝ) (i : Fin p) :
    let C := (1 / 2 : ℝ) • (A⁻¹ * S)
    HasDerivAt (fun s : ℝ => Real.log (wrappedNormalDensity μ C (x + s • S i)) / 2)
      (∑' k, windingWeight μ C x k * (A *ᵥ (μ - liftAngle x k)) i) 0 := by
  intro C
  have hAC : A * C = (1 / 2 : ℝ) • S := by
    dsimp [C]
    rw [Matrix.mul_smul, Matrix.mul_nonsing_inv_cancel_left _ _ hA]
  have hCS : ((1 / 2 : ℝ) • S) * C⁻¹ = A := by
    rw [← hAC, Matrix.mul_nonsing_inv_cancel_right _ _
      ((Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit)]
  have hrow (z : Fin p → ℝ) : (1 / 2 : ℝ) * (S i ⬝ᵥ C⁻¹ *ᵥ z) = (A *ᵥ z) i := by
    have h := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => (M *ᵥ z) i) hCS
    change (1 / 2 : ℝ) * (S *ᵥ C⁻¹ *ᵥ z) i = (A *ᵥ z) i
    simpa only [← mulVec_mulVec, smul_mulVec, Pi.smul_apply, smul_eq_mul] using h
  apply ((hasDerivAt_log_wrappedNormalDensity μ x (S i) hC).div_const 2).congr_deriv
  rw [← tsum_div_const]
  apply tsum_congr
  intro k
  rw [show μ - liftAngle x k = -(liftAngle x k - μ) by abel, mulVec_neg, Pi.neg_apply, ← hrow]
  ring

/-- For real `A,S` with invertible `A` and positive definite `C=½A⁻¹S`, all coordinates of the
constant-covariance Fokker–Planck flux vanish for the wrapped Gaussian of centre `μ`. At angle
`x`, the winding-averaged OU drift times the density equals half the derivative of that density
along row `i` of `S`. This is the zero-current stationary equation, not an ergodic limit.

Sources: García-Portugués et al., arXiv:1804.00285v2, §2, equations (4), (6), and (8). -/
theorem wrappedNormal_zeroFlux (A S : Matrix (Fin p) (Fin p) ℝ) (hA : IsUnit A.det)
    (hC : ((1 / 2 : ℝ) • (A⁻¹ * S)).PosDef) (μ x : Fin p → ℝ) (i : Fin p) :
    let C := (1 / 2 : ℝ) • (A⁻¹ * S)
    let b := ∑' k, windingWeight μ C x k * (A *ᵥ (μ - liftAngle x k)) i
    b * wrappedNormalDensity μ C x -
      deriv (fun s : ℝ => wrappedNormalDensity μ C (x + s • S i)) 0 / 2 = 0 := by
  intro C b
  have h := ((wrappedNormal_langevinDrift A S hA hC μ x i).const_mul 2).exp
  have he (s : ℝ) : Real.exp (2 * (Real.log (wrappedNormalDensity μ C (x + s • S i)) / 2)) =
      wrappedNormalDensity μ C (x + s • S i) := by
    rw [show ∀ a : ℝ, 2 * (a / 2) = a by intro; ring,
      Real.exp_log (wrappedNormalDensity_pos μ _ hC)]
  have hd : HasDerivAt (fun s : ℝ => wrappedNormalDensity μ C (x + s • S i))
      (wrappedNormalDensity μ C x * (2 * b)) 0 := by
    change HasDerivAt (fun s : ℝ => Real.exp (2 * (Real.log
      (wrappedNormalDensity μ C (x + s • S i)) / 2)))
      (Real.exp (2 * (Real.log (wrappedNormalDensity μ C (x + 0 • S i)) / 2)) * (2 * b)) 0 at h
    simp only [he] at h
    simpa only [zero_smul, add_zero] using h
  rw [hd.deriv]
  ring

/-- For a differentiable real profile `f`, any centre `μ`, real strength `α`, and nonzero noise
`σ`, the current for the drift `α sin(μ-θ)` is zero everywhere if and only if
`f(θ) = c exp((2α/σ²) cos(θ-μ))` for one constant `c`. No normalization is assumed;
normalization of a positive profile gives the von Mises density rather than the wrapped normal.

Sources: García-Portugués et al., arXiv:1804.00285v2, §2, equations (1) and (4);
the unnormalized zero-current equivalence is derived here by an integrating factor. -/
theorem vonMisesDrift_zeroFlux_iff (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (α σ μ : ℝ) (hσ : σ ≠ 0) :
    (∀ θ, α * Real.sin (μ - θ) * f θ - σ ^ 2 / 2 * deriv f θ = 0) ↔
      ∃ c : ℝ, ∀ θ, f θ = c * Real.exp ((2 * α / σ ^ 2) * Real.cos (θ - μ)) := by
  let κ := 2 * α / σ ^ 2
  let q := fun θ => Real.exp (κ * Real.cos (θ - μ))
  have hq (θ : ℝ) : 0 < q θ := Real.exp_pos _
  have hqd (θ : ℝ) : HasDerivAt q (κ * Real.sin (μ - θ) * q θ) θ := by
    have h := ((((hasDerivAt_id θ).sub_const μ).cos).const_mul κ).exp
    simp only [id_eq, mul_one] at h
    apply h.congr_deriv
    rw [show μ - θ = -(θ - μ) by ring, Real.sin_neg]
    dsimp [q]
    ring
  constructor
  · intro h
    have hd (θ) : deriv f θ = κ * Real.sin (μ - θ) * f θ := by
      dsimp [κ]
      field_simp [hσ]
      linarith [h θ]
    have hc : ∀ θ, deriv (fun t => f t / q t) θ = 0 := by
      intro θ
      have hh := (hf θ).hasDerivAt.div (hqd θ) (hq θ).ne'
      simpa only [Pi.div_def, hd, mul_assoc, mul_left_comm, sub_self, zero_div] using hh.deriv
    refine ⟨f 0 / q 0, fun θ => (div_eq_iff (hq θ).ne').mp ?_⟩
    exact is_const_of_deriv_eq_zero (fun θ => (hf θ).div (hqd θ).differentiableAt (hq θ).ne')
      hc θ 0
  · rintro ⟨c, h⟩ θ
    have he : f = fun t => c * q t := funext h
    rw [he, deriv_const_mul c (hqd θ).differentiableAt, (hqd θ).deriv]
    dsimp [κ]
    field_simp [hσ]
    ring

end Biology.ToroidalLangevin
