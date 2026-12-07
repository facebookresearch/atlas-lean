/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianDensity
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Differences of independent Gaussian vectors and the isotropic Gaussian density

* `ProbabilityTheory.IndepFun.hasLaw_sub_multivariateGaussian`: if `X ~ N(a, S)` and
  `Y ~ N(b, T)` are independent random vectors in `ℝⁿ` with positive semidefinite covariance
  matrices, then `X - Y ~ N(a - b, S + T)`. The proof compares characteristic functions.
* `MetaMathlibExt.multivariateGaussianPDFReal_smul_one`: for `c > 0` the density function
  `MetaMathlibExt.multivariateGaussianPDFReal μ (c • 1)` of the isotropic covariance matrix `c I`
  on `ℝⁿ` takes the value `(2π c)^(-n/2) exp (-‖x - μ‖² / (2c))` at `x`. That this function is a
  Lebesgue density of `N(μ, c I)` is `MetaMathlibExt.multivariateGaussian_eq_withDensity`.

Together with `MetaMathlibExt.multivariateGaussian_eq_withDensity` they give the Lebesgue density
of the difference of two independent isotropic Gaussian vectors.

`MetaMathlibExt.map_linear_add_of_indepFun` gives the law of `F x + w` for independent measurable
Gaussian vectors `x` and `w`. The difference here asks only for the almost-everywhere measurability
that `HasLaw` carries, and is proved directly, without the conditioning machinery.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Complex Matrix WithLp
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Difference of independent Gaussian vectors.** Let $\iota$ be a finite set, and let $X$ and
$Y$ be independent random vectors in the Euclidean space $\mathbb{R}^\iota$ on a probability
space, where $X$ has the multivariate Gaussian law $N(a, S)$ and $Y$ has the multivariate Gaussian
law $N(b, T)$ for positive semidefinite real $\iota \times \iota$ matrices $S$ and $T$. Then
$X - Y$ has the multivariate Gaussian law $N(a - b, S + T)$. -/
theorem IndepFun.hasLaw_sub_multivariateGaussian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → EuclideanSpace ℝ ι}
    {a b : EuclideanSpace ℝ ι} {S T : Matrix ι ι ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef)
    (hX : HasLaw X (multivariateGaussian a S) P) (hY : HasLaw Y (multivariateGaussian b T) P)
    (hXY : IndepFun X Y P) :
    HasLaw (fun ω => X ω - Y ω) (multivariateGaussian (a - b) (S + T)) P := by
  have hYm : AEMeasurable (fun ω => -Y ω) P := hY.aemeasurable.neg
  refine ⟨hX.aemeasurable.sub hY.aemeasurable, Measure.ext_of_charFun (funext fun u => ?_)⟩
  have hind : IndepFun X (fun ω => -Y ω) P := hXY.comp measurable_id measurable_neg
  have hneg : P.map (fun ω => -Y ω) = (P.map Y).map (fun y => (-1 : ℝ) • y) := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hY.aemeasurable]
    congr 1
    funext ω
    simp
  have hsub : (fun ω => X ω - Y ω) = fun ω => X ω + -Y ω := by
    funext ω
    exact sub_eq_add_neg _ _
  rw [hsub, hind.charFun_map_fun_add_eq_mul hX.aemeasurable hYm, Pi.mul_apply, hneg,
    charFun_map_smul, hX.map_eq, hY.map_eq, charFun_multivariateGaussian hS,
    charFun_multivariateGaussian hT, charFun_multivariateGaussian (hS.add hT), ← Complex.exp_add]
  congr 1
  simp only [inner_sub_right, neg_one_smul, inner_neg_left, Matrix.add_mulVec, dotProduct_add,
    WithLp.ofLp_neg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  push_cast
  ring

end ProbabilityTheory

namespace MetaMathlibExt

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The multivariate Gaussian density function at an isotropic covariance.** Let $\iota$ be a
finite set of size $n$ and let $c > 0$. For $\mu, x$ in the Euclidean space $\mathbb{R}^\iota$,
the value at $x$ of the multivariate Gaussian density function `multivariateGaussianPDFReal` with
mean $\mu$ and covariance matrix $c I$ is the real number
$$\frac{1}{(2\pi c)^{n/2}} \exp\left(-\frac{\|x - \mu\|^2}{2c}\right).$$
That this function is a Lebesgue density of the Gaussian law $N(\mu, c I)$ is a separate theorem,
`multivariateGaussian_eq_withDensity`. -/
theorem multivariateGaussianPDFReal_smul_one {c : ℝ} (hc : 0 < c) (μ x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal μ (c • (1 : Matrix ι ι ℝ)) x =
      ((√(2 * Real.pi * c)) ^ Fintype.card ι)⁻¹ * Real.exp (-‖x - μ‖ ^ 2 / (2 * c)) := by
  have hinv : (c • (1 : Matrix ι ι ℝ))⁻¹ = c⁻¹ • (1 : Matrix ι ι ℝ) :=
    Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc.ne', one_mul, one_smul])
  have hq : ofLp (x - μ) ⬝ᵥ (c⁻¹ • (1 : Matrix ι ι ℝ)) *ᵥ ofLp (x - μ) = c⁻¹ * ‖x - μ‖ ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  have hsqrt : √(c ^ Fintype.card ι) = √c ^ Fintype.card ι := by
    rw [show c ^ Fintype.card ι = (√c ^ Fintype.card ι) ^ 2 by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hc.le],
      Real.sqrt_sq (by positivity)]
  rw [multivariateGaussianPDFReal, hinv, hq, Matrix.det_smul, det_one, mul_one, hsqrt,
    Real.sqrt_mul (by positivity) c, mul_pow, mul_inv]
  congr 2
  field_simp

end MetaMathlibExt
