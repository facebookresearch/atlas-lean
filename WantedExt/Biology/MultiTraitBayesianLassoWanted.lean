/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.GaussianDensity
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gamma

/-!
# Full conditionals of the multiple-trait Bayesian LASSO

`T` traits are observed on `N` individuals genotyped at `p` markers: `y i t` is the observation of
trait `t` on individual `i`, `X i j` the genotype code of marker `j` in individual `i`, `mu` the
intercept vector, `B j` the effect vector of marker `j`, and `R` the residual covariance matrix.
`jointDensity` is the unnormalized joint density of the data and the parameters under the priors
of Gianola and Fernando: flat in `mu` and Jeffreys in `R`, the multivariate Laplace prior on each
`B j` in its normal scale-mixture form with scale matrix `Sig` and mixing variances `v j`, and an
inverse-Wishart kernel on `Sig`. Its Gaussian factors are
`MetaMathlibExt.multivariateGaussianPDFReal`, the density of Mathlib's multivariate Gaussian law
(`MetaMathlibExt.multivariateGaussian_eq_withDensity`). The priors on `mu` and `R` are improper, so
the model carries no joint probability measure and each full conditional is stated as a density
kernel: the joint density equals one positive constant times that kernel, for every value of the
parameter the kernel describes.

## Main results

* `multiTraitBayesianLasso_fullConditionals`: the full conditionals of the Gibbs sampler, namely
  the inverse-Wishart kernels of `R` and of `Sig`, the generalized inverse Gaussian kernels of the
  mixing variances, and the Gaussian kernel of the location parameters, together with the
  Kronecker form of the column-stacked residual and effect covariances.

## References

* D. Gianola and R. L. Fernando, "A multiple-trait Bayesian Lasso for genome-enabled analysis and
  prediction of complex traits", Genetics 214 (2020), Equations (1)–(29),
  https://doi.org/10.1534/genetics.119.302934.
-/

@[expose] public section

namespace WantedExt.Biology.MultiTraitBayesianLassoWanted

open Matrix MetaMathlibExt ProbabilityTheory WithLp
open scoped Kronecker

/-- **Residual of the multiple-trait regression.** The residual
`y i - mu - ∑ j, X i j • B j` of individual `i`, at trait `t`.

Source: D. Gianola and R. L. Fernando, "A multiple-trait Bayesian Lasso for genome-enabled
analysis and prediction of complex traits", Genetics 214 (2020), Equation (1),
https://doi.org/10.1534/genetics.119.302934. -/
def residual {N T p : ℕ} (y : Fin N → Fin T → ℝ) (X : Matrix (Fin N) (Fin p) ℝ)
    (mu : Fin T → ℝ) (B : Fin p → Fin T → ℝ) (i : Fin N) (t : Fin T) : ℝ :=
  y i t - mu t - ∑ j, X i j * B j t

/-- **Residual scatter matrix of the multiple-trait regression.** The matrix
`S_e = ∑ i, rᵢ rᵢᵀ` of sums of squares and products of the residuals `rᵢ`.

Source: D. Gianola and R. L. Fernando, "A multiple-trait Bayesian Lasso for genome-enabled
analysis and prediction of complex traits", Genetics 214 (2020), Equation (3),
https://doi.org/10.1534/genetics.119.302934. -/
def residualScatter {N T p : ℕ} (y : Fin N → Fin T → ℝ) (X : Matrix (Fin N) (Fin p) ℝ)
    (mu : Fin T → ℝ) (B : Fin p → Fin T → ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  ∑ i, vecMulVec (residual y X mu B i) (residual y X mu B i)

/-- **Effect scatter matrix of the multiple-trait Bayesian LASSO.** The matrix
`S_β = Om + ∑ j, βⱼ βⱼᵀ / vⱼ` built from the marker effects, their mixing variances and the
prior scale matrix `Om`.

Source: D. Gianola and R. L. Fernando, "A multiple-trait Bayesian Lasso for genome-enabled
analysis and prediction of complex traits", Genetics 214 (2020), Equation (28),
https://doi.org/10.1534/genetics.119.302934. -/
noncomputable def effectScatter {T p : ℕ} (B : Fin p → Fin T → ℝ) (v : Fin p → ℝ)
    (Om : Matrix (Fin T) (Fin T) ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  Om + ∑ j, (v j)⁻¹ • vecMulVec (B j) (B j)

/-- **Inverse-Wishart kernel.** The value at `W` of
`|W| ^ (-(nu + T + 1) / 2) * exp (-tr (W⁻¹ * S) / 2)`, the kernel in the parametrization by
`nu` degrees of freedom and scale matrix `S`.

Source: D. Gianola and R. L. Fernando, "A multiple-trait Bayesian Lasso for genome-enabled
analysis and prediction of complex traits", Genetics 214 (2020), Equations (16), (25) and (27),
https://doi.org/10.1534/genetics.119.302934. -/
noncomputable def iwKernel {T : ℕ} (nu : ℝ) (S W : Matrix (Fin T) (Fin T) ℝ) : ℝ :=
  W.det ^ (-(nu + (T : ℝ) + 1) / 2) * Real.exp (-(W⁻¹ * S).trace / 2)

/-- **Mixing-variance kernel of the multiple-trait Bayesian LASSO.** The value
`w ^ (-1 / 2) * exp (-a / (2 * w) - w / 8)` at a mixing variance `w` whose marker contributes the
Mahalanobis form `a`; it is a generalized inverse Gaussian kernel.

Source: D. Gianola and R. L. Fernando, "A multiple-trait Bayesian Lasso for genome-enabled
analysis and prediction of complex traits", Genetics 214 (2020), Equation (29),
https://doi.org/10.1534/genetics.119.302934. The source does not name this family: it calls that
density "not in a recognizable form". -/
noncomputable def gigKernel (a w : ℝ) : ℝ :=
  w ^ (-(1 : ℝ) / 2) * Real.exp (-a / (2 * w) - w / 8)

/-- **Joint density of the multiple-trait Bayesian LASSO.** The unnormalized joint density of the
data `y` and the parameters `mu`, `B`, `R`, `Sig` and `v`: the Gaussian likelihood of the
residuals, the improper prior `|R| ^ (-(T + 1) / 2)` on the location and residual covariance, the
normal scale mixture `B j ∼ N (0, v j • Sig)` with `v j ∼ Gamma (shape (T + 1) / 2, rate 1 / 8)`,
and the inverse-Wishart kernel with `nub` degrees of freedom and scale matrix `Om` on `Sig`.

Source: D. Gianola and R. L. Fernando, "A multiple-trait Bayesian Lasso for genome-enabled
analysis and prediction of complex traits", Genetics 214 (2020), Equation (17), with its factors
from Equations (2), (6), (10), (13) and (16), https://doi.org/10.1534/genetics.119.302934. -/
noncomputable def jointDensity {N T p : ℕ} (y : Fin N → Fin T → ℝ)
    (X : Matrix (Fin N) (Fin p) ℝ) (nub : ℝ) (Om : Matrix (Fin T) (Fin T) ℝ)
    (mu : Fin T → ℝ) (B : Fin p → Fin T → ℝ) (R Sig : Matrix (Fin T) (Fin T) ℝ)
    (v : Fin p → ℝ) : ℝ :=
  (∏ i, multivariateGaussianPDFReal 0 R (toLp 2 (residual y X mu B i))) *
    R.det ^ (-((T : ℝ) + 1) / 2) *
    (∏ j, multivariateGaussianPDFReal 0 (v j • Sig) (toLp 2 (B j))) *
    (∏ j, gammaPDFReal (((T : ℝ) + 1) / 2) (1 / 8) (v j)) * iwKernel nub Om Sig

/-- **Column-stacked residuals.** The residuals sorted by individuals within trait: the `N`
residuals of trait `1`, then those of trait `2`, and so on.

Source: D. Gianola and R. L. Fernando, "A multiple-trait Bayesian Lasso for genome-enabled
analysis and prediction of complex traits", Genetics 214 (2020), Equation (4),
https://doi.org/10.1534/genetics.119.302934. -/
def stackedResidual {N T p : ℕ} (y : Fin N → Fin T → ℝ) (X : Matrix (Fin N) (Fin p) ℝ)
    (mu : Fin T → ℝ) (B : Fin p → Fin T → ℝ) : Fin T × Fin N → ℝ :=
  fun z => residual y X mu B z.2 z.1

/-- **Column-stacked marker effects.** The vector `vec B` of marker effects sorted by markers
within trait: the `p` effects on trait `1`, then those on trait `2`, and so on.

Source: D. Gianola and R. L. Fernando, "A multiple-trait Bayesian Lasso for genome-enabled
analysis and prediction of complex traits", Genetics 214 (2020), Equation (4),
https://doi.org/10.1534/genetics.119.302934. -/
def stackedEffects {T p : ℕ} (B : Fin p → Fin T → ℝ) : Fin T × Fin p → ℝ :=
  fun z => B z.2 z.1

/-- **Location parameters of the multiple-trait Bayesian LASSO.** The intercept and the
column-stacked marker effects, `(mu, vec B)`, as one vector.

Source: D. Gianola and R. L. Fernando, "A multiple-trait Bayesian Lasso for genome-enabled
analysis and prediction of complex traits", Genetics 214 (2020), Equations (4) and (19),
https://doi.org/10.1534/genetics.119.302934. -/
def locationVector {T p : ℕ} (mu : Fin T → ℝ) (B : Fin p → Fin T → ℝ) :
    Fin T ⊕ (Fin T × Fin p) → ℝ :=
  Sum.elim mu (stackedEffects B)

/-- **Precision matrix of the location parameters.** The matrix `C` with blocks `N • R⁻¹`,
`R⁻¹ ⊗ 1ᵀX`, `R⁻¹ ⊗ Xᵀ1` and `R⁻¹ ⊗ XᵀX + Sig⁻¹ ⊗ D⁻¹`, where `D = diagonal v`.

Source: D. Gianola and R. L. Fernando, "A multiple-trait Bayesian Lasso for genome-enabled
analysis and prediction of complex traits", Genetics 214 (2020), Equations (19) and (20),
https://doi.org/10.1534/genetics.119.302934. -/
noncomputable def locationPrecision {N T p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ)
    (R Sig : Matrix (Fin T) (Fin T) ℝ) (v : Fin p → ℝ) :
    Matrix (Fin T ⊕ (Fin T × Fin p)) (Fin T ⊕ (Fin T × Fin p)) ℝ :=
  fromBlocks ((N : ℝ) • R⁻¹) (Matrix.of fun t z => R⁻¹ t z.1 * ∑ i, X i z.2)
    (Matrix.of fun z t => R⁻¹ z.1 t * ∑ i, X i z.2)
    (R⁻¹ ⊗ₖ (Xᵀ * X) + Sig⁻¹ ⊗ₖ (diagonal v)⁻¹)

/-- **Shift vector of the location parameters.** The vector
`((R⁻¹ ⊗ 1ᵀ) y*, (R⁻¹ ⊗ Xᵀ) y*)` of the column-stacked data `y*`.

Source: D. Gianola and R. L. Fernando, "A multiple-trait Bayesian Lasso for genome-enabled
analysis and prediction of complex traits", Genetics 214 (2020), Equation (19), which prints the
second block with a stray transpose, as `(R₀⁻¹ ⊗ X′)′ y*`,
https://doi.org/10.1534/genetics.119.302934. -/
noncomputable def locationShift {N T p : ℕ} (y : Fin N → Fin T → ℝ)
    (X : Matrix (Fin N) (Fin p) ℝ) (R : Matrix (Fin T) (Fin T) ℝ) :
    Fin T ⊕ (Fin T × Fin p) → ℝ :=
  Sum.elim (fun t => ∑ s, R⁻¹ t s * ∑ i, y i s)
    (fun z => ∑ s, R⁻¹ z.1 s * ∑ i, X i z.2 * y i s)

/-- **Conditional mean of the location parameters.** The vector
`C⁻¹ ((R⁻¹ ⊗ 1ᵀ) y*, (R⁻¹ ⊗ Xᵀ) y*)`, for the precision matrix `C` of `locationPrecision`.

Source: D. Gianola and R. L. Fernando, "A multiple-trait Bayesian Lasso for genome-enabled
analysis and prediction of complex traits", Genetics 214 (2020), Equation (19),
https://doi.org/10.1534/genetics.119.302934. -/
noncomputable def locationMean {N T p : ℕ} (y : Fin N → Fin T → ℝ)
    (X : Matrix (Fin N) (Fin p) ℝ) (R Sig : Matrix (Fin T) (Fin T) ℝ) (v : Fin p → ℝ) :
    Fin T ⊕ (Fin T × Fin p) → ℝ :=
  (locationPrecision X R Sig v)⁻¹ *ᵥ locationShift y X R

/-- **Full conditionals of the multiple-trait Bayesian LASSO.** `T` traits are observed on
`N ≥ 1` individuals genotyped at `p` markers, the residual covariance `R`, the marker-effect
scale matrix `Sig` and the prior scale matrix `Om` are positive definite, and the mixing
variances `v j` are positive.

In `jointDensity`, with the other parameters held fixed: `R` has the inverse-Wishart kernel with
`N` degrees of freedom and scale matrix the residual scatter `residualScatter`; `Sig` has the
inverse-Wishart kernel with `p + nub` degrees of freedom and scale matrix the effect scatter
`effectScatter`; and the mixing variances are independent, with the generalized inverse Gaussian
kernels `gigKernel (βⱼᵀ Sig⁻¹ βⱼ)`, which the source samples by Metropolis–Hastings. Each of
these proportionalities holds with a single positive constant, uniformly in the parameter the
kernel describes. The residual scatter is singular when `N < T`, while the effect scatter is
positive definite whenever `Om` is.

Stacking by columns, that is observations within each trait, the residual factors of the
likelihood are the Gaussian density with covariance `R ⊗ₖ 1`, and the marker-effect prior
factors are the Gaussian density with covariance `Sig ⊗ₖ diagonal v`; the location parameters
`(mu, vec B)` have the Gaussian kernel with the positive definite precision matrix
`locationPrecision` and the mean `locationMean`. The source labels the two inverse-Wishart laws
`IW (N + T, S_e)` and `IW (p + T + nub, S_β)`.

Source: D. Gianola and R. L. Fernando, "A multiple-trait Bayesian Lasso for genome-enabled
analysis and prediction of complex traits", Genetics 214 (2020), sections "Multi-Trait Regression
Model" and "Joint posterior and fully conditional distributions", Equations (1)–(29),
https://doi.org/10.1534/genetics.119.302934. The source does not prove that the residual scatter
is singular when `N < T`, that the effect scatter and `locationPrecision` are positive definite,
or that the mixing-variance kernels are generalized inverse Gaussian: it calls Equation (29)
"not in a recognizable form". -/
public theorem_wanted multiTraitBayesianLasso_fullConditionals (N T p : ℕ) (hN : 1 ≤ N)
    (y : Fin N → Fin T → ℝ) (X : Matrix (Fin N) (Fin p) ℝ) (nub : ℝ)
    (Om : Matrix (Fin T) (Fin T) ℝ) (hOm : Om.PosDef) (mu : Fin T → ℝ) (B : Fin p → Fin T → ℝ)
    (R Sig : Matrix (Fin T) (Fin T) ℝ) (hR : R.PosDef) (hSig : Sig.PosDef) (v : Fin p → ℝ)
    (hv : ∀ j, 0 < v j) :
    (∃ c : ℝ, 0 < c ∧ ∀ R' : Matrix (Fin T) (Fin T) ℝ, R'.PosDef →
      jointDensity y X nub Om mu B R' Sig v =
        c * iwKernel (N : ℝ) (residualScatter y X mu B) R') ∧
    (∃ c : ℝ, 0 < c ∧ ∀ Sig' : Matrix (Fin T) (Fin T) ℝ, Sig'.PosDef →
      jointDensity y X nub Om mu B R Sig' v =
        c * iwKernel ((p : ℝ) + nub) (effectScatter B v Om) Sig') ∧
    (∃ c : ℝ, 0 < c ∧ ∀ v' : Fin p → ℝ, (∀ j, 0 < v' j) →
      jointDensity y X nub Om mu B R Sig v' =
        c * ∏ j, gigKernel (B j ⬝ᵥ Sig⁻¹ *ᵥ B j) (v' j)) ∧
    (N < T → (residualScatter y X mu B).det = 0) ∧
    (effectScatter B v Om).PosDef ∧
    (∏ i, multivariateGaussianPDFReal 0 R (toLp 2 (residual y X mu B i))) =
      multivariateGaussianPDFReal 0 (R ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))
        (toLp 2 (stackedResidual y X mu B)) ∧
    (∏ j, multivariateGaussianPDFReal 0 (v j • Sig) (toLp 2 (B j))) =
      multivariateGaussianPDFReal 0 (Sig ⊗ₖ diagonal v) (toLp 2 (stackedEffects B)) ∧
    (locationPrecision X R Sig v).PosDef ∧
    (∃ c : ℝ, 0 < c ∧ ∀ (mu' : Fin T → ℝ) (B' : Fin p → Fin T → ℝ),
      jointDensity y X nub Om mu' B' R Sig v =
        c * Real.exp (-((locationVector mu' B' - locationMean y X R Sig v) ⬝ᵥ
          locationPrecision X R Sig v *ᵥ
            (locationVector mu' B' - locationMean y X R Sig v)) / 2))

end WantedExt.Biology.MultiTraitBayesianLassoWanted
