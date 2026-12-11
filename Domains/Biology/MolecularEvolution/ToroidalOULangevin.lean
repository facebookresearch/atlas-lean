/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.WrappedGaussianScore
public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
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
open MathlibExt.Probability.FokkerPlanck (pderiv)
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
  ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • A) * S * (NormedSpace.exp ((-s) • A))ᵀ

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
  rw [lintegral_tsum (fun m => ((hmeas m).mul hg |>.const_mul (w m)).aemeasurable)]
  apply tsum_congr
  intro m
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact congrArg (w m * ·) (lintegral_wrappedNormalDensity _ hΓ hg hper)

/-- At a point `x` where the real density `f` is positive and differentiable, and where each
entry of a real diffusion matrix field `V` is differentiable, the probability flux of a drift
vector `b` vanishes in every coordinate iff `bᵢ = ½∑ⱼ(Vᵢⱼ ∂ⱼ log f + ∂ⱼVᵢⱼ)` there. This is a
pointwise identity for Lebesgue densities, not an assertion of uniqueness of a stochastic law.

Sources: García-Portugués et al., arXiv:1804.00285v2, §2, Fokker–Planck equation (4);
the zero-current Lebesgue form here follows from (4) by the product rule. -/
theorem zeroFlux_iff_scoreDrift (f : (Fin p → ℝ) → ℝ)
    (V : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ) (x b : Fin p → ℝ)
    (hpos : 0 < f x) (hf : DifferentiableAt ℝ f x)
    (hV : ∀ i j, DifferentiableAt ℝ (fun y => V y i j) x) :
    (∀ i, b i * f x - (∑ j, pderiv j (fun y => V y i j * f y) x) / 2 = 0) ↔
      ∀ i, b i = (∑ j, (V x i j * pderiv j (fun y => Real.log (f y)) x +
        pderiv j (fun y => V y i j) x)) / 2 := by
  have hp (i j) : pderiv j (fun y => V y i j * f y) x =
      V x i j * pderiv j f x + f x * pderiv j (fun y => V y i j) x := by
    unfold pderiv
    rw [fderiv_fun_mul (hV i j) hf]
    simp [smul_eq_mul]
  have hl (j) : pderiv j (fun y => Real.log (f y)) x = pderiv j f x / f x := by
    unfold pderiv
    rw [(hf.hasFDerivAt.log hpos.ne').fderiv]
    simp [smul_eq_mul, div_eq_inv_mul]
  have hs (i) : (∑ j, (V x i j * pderiv j (fun y => Real.log (f y)) x +
      pderiv j (fun y => V y i j) x)) * f x = ∑ j, pderiv j (fun y => V y i j * f y) x := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [hp, hl]
    field_simp [hpos.ne']
    <;> ring
  constructor
  · intro h i
    apply (mul_right_cancel₀ hpos.ne')
    rw [div_mul_eq_mul_div, hs]
    linarith [h i]
  · intro h i
    rw [h, div_mul_eq_mul_div, hs, sub_self]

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
  <;> ring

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
    simpa only [← mulVec_mulVec, smul_mulVec, Pi.smul_apply, smul_eq_mul] using h
  apply ((hasDerivAt_log_wrappedNormalDensity μ x (S i) hC).div_const 2).congr_deriv
  rw [← tsum_div_const]
  apply tsum_congr
  intro k
  rw [show μ - liftAngle x k = -(liftAngle x k - μ) by abel, mulVec_neg, Pi.neg_apply, ← hrow]
  ring

end Biology.ToroidalLangevin
