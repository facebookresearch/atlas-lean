/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.GLM.NegativeBinomial
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import MathlibExt.Probability.Statistics.Slutsky
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Negative binomial regression with an estimated shape

`MathlibExt.Probability.Statistics.GLM.NegativeBinomial` treats the log-link negative binomial
regression `yᵢ ~ NB(θ, μᵢ)`, `μᵢ = exp ((X β)ᵢ + oᵢ)`, with the shape (size) `θ` known. This file
estimates `θ` jointly with `β`. The shape is called `θ` as in `negBinomialReal`; it is the `k` of
the NB2 variance `μ + μ² / k` (the dispersion is `1 / θ`).

## Joint score and information of one count

* `nbLogPmf θ y η` is the full log mass function, shape terms included;
  `log_negBinomialReal_exp_eq_nbLogPmf` identifies it with `log NB(y; θ, e^η)`.
* `hasFDerivAt_nbLogPmf`: the joint score in `(θ, η)` is `(nbShapeScore, nbScore)`, with
  `nbShapeScore θ y η = ∑_{j<y} 1 / (θ + j) + log θ + 1 - log (θ + μ) - (y + θ) / (θ + μ)`.
* `hasFDerivAt_nbScore_prod`, `hasFDerivAt_nbShapeScore`: the Hessian in `(θ, η)` is
  `[[-nbShapeObsInfo, nbCross], [nbCross, -nbObsWeight]]` with mixed partial
  `nbCross θ y η = (y - μ) μ / (θ + μ)²`.
* `hasSum_nbCross_mul_negBinomialReal`: the mixed partial has mean zero, so `β` and `θ` are
  orthogonal. `hasSum_nbShapeObsInfo_mul_negBinomialReal`: the observed shape information has mean
  `nbShapeFisherInfo θ η` (a trigamma series, no closed form).
* `nbObsInfoRow`, `nbFisherInfoRow`, `hasSum_nbObsInfoRow`: the observed information of one count
  as a matrix over `κ ⊕ Unit` (coefficients, then the shape) has mean the block-diagonal Fisher
  information.

## The regression

* `nbJointLogLik`, `hasFDerivAt_nbJointLogLik`: the joint score is the fixed-shape score vector
  `nbGradient` in the `β`-block and `nbJointShapeScore` in the `θ`-block.
* `nbJointObsInfo`, `hasDerivAt_nbJointScore_line`: the second derivative of the log-likelihood
  along any direction `d` is `-dᵀ J d`, so `J` is the observed information.
  `nbObsInfoRow_quadratic` expands `dᵀ J d`.
* `nbJointFisherInfo_eq_fromBlocks`: the joint Fisher information is
  `[[Xᵀ diag(F) X, 0], [0, ∑ᵢ nbShapeFisherInfo θ ηᵢ]]`.
* `inv_nbJointFisherInfo`, `toBlocks₁₁_inv_nbJointFisherInfo`: the `β`-block of its inverse is
  `(Xᵀ diag(F) X)⁻¹`, the known-shape value. Estimating `θ` does not change the information-based
  covariance of `β̂`. `tendstoInMeasure_nbFisherWeight_plugIn`: the plug-in Fisher weights at a
  consistent `(β̂, θ̂)` are consistent.

## Consistency

`tendstoInMeasure_nbJointMLE`: a near-maximizer of the averaged joint log-likelihood
`nbAvgLogLik` over a compact set `K` converges in probability to `p₀`. The hypotheses are explicit:
`M` is continuous on `K`, `p₀` is its unique maximizer on `K` (identifiability), the uniform law
of large numbers holds on `K` in probability, and every shape in `K` is positive
(`∀ p ∈ K, 0 < p.2`), so the maximizer stays inside the model domain where
`nbLogPmf` is the negative-binomial log mass function. `tendstoInMeasure_snd_of_nbJointMLE`: the estimated
shape is consistent.

## Not proved here

* None of the consistency hypotheses is derived from a sampling model: there is no uniform LLN
  for `nbLogPmf` over compacts, and no proof that the expected log-likelihood is uniquely maximized
  at the true parameter.
* Positivity of `nbShapeFisherInfo` (`E[(∂_θ ℓ)²] > 0`) is not proved. It needs the Bartlett
  identity `E ∂_θ ℓ = 0`, which needs differentiation under the series. `inv_nbJointFisherInfo`
  therefore assumes that the total shape information is nonzero.
* Asymptotic normality of `(β̂, θ̂)`, and plug-in Wald inference with the estimated joint
  information, are not proved. The block-diagonal form shows only that the `β`-block of the
  inverse Fisher information is unchanged.
* The joint log-likelihood is not concave in `(β, θ)`: the observed shape information can be
  negative (at `θ = 1`, `y = 0`, `μ = 1` it is `-1/4`). So no uniqueness or existence of the joint
  maximizer is claimed.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Probability.Statistics.GLM.NegativeBinomial

open Finset Real Matrix ProbabilityTheory MeasureTheory Filter Topology
open scoped Nat

/-! ### The full log mass function in `(θ, η)` -/

/-- **Negative binomial log mass function in shape and linear predictor.** For a shape $\theta$, a
count $y$ and a linear predictor $\eta$ (mean $\mu = e^\eta$), the negative binomial log mass
function is $\sum_{j < y}\log(\theta + j) - \log y! + \theta\log\theta$ plus
$y\eta - (y + \theta)\log(\theta + e^\eta)$. Here $\log$ is the real logarithm extended by
$\log 0 = 0$ and $\log x = \log|x|$ for $x < 0$. See `log_negBinomialReal_exp_eq_nbLogPmf` (the
negative binomial log mass function in shape and linear predictor). -/
noncomputable def nbLogPmf (θ : ℝ) (y : ℕ) (η : ℝ) : ℝ :=
  ∑ j ∈ range y, log (θ + j) - log (y ! : ℝ) + θ * log θ + nbKernel θ y η

/-- **Shape score of a negative binomial count.** For a shape $\theta$, a count $y$ and a linear
predictor $\eta$, the score with respect to the shape is
$\sum_{j<y}\frac1{\theta+j}+\log\theta+1-\log(\theta+\mu)-\frac{y+\theta}{\theta+\mu}$ with
$\mu = e^\eta$. For any real $\theta$; real division and inversion use $x/0 = 0$ and $0^{-1} = 0$.
Here $\log$ is the real logarithm extended by $\log 0 = 0$ and $\log x = \log|x|$ for $x < 0$. -/
noncomputable def nbShapeScore (θ : ℝ) (y : ℕ) (η : ℝ) : ℝ :=
  ∑ j ∈ range y, (θ + j)⁻¹ + log θ + 1 - log (θ + exp η) - (y + θ) / (θ + exp η)

/-- **Mixed second derivative of the negative binomial log mass function.** For a real shape
$\theta$, response $y$ and linear predictor $\eta$, the cross term is
$(y - \mu)\mu/(\theta + \mu)^2$ with $\mu = e^\eta$ ($0$ when $\theta + \mu = 0$). For $\theta > 0$
it appears as a partial derivative in the companion results `hasFDerivAt_nbScore_prod` and
`hasFDerivAt_nbShapeScore`. -/
noncomputable def nbCross (θ y η : ℝ) : ℝ := (y - exp η) * exp η / (θ + exp η) ^ 2

/-- **Observed shape information of a negative binomial count.** For a shape $\theta$, a count $y$
and a linear predictor $\eta$, the observed shape information is
$\sum_{j<y}\frac1{(\theta+j)^2}-\frac1\theta+\frac1{\theta+\mu}-\frac{y-\mu}{(\theta+\mu)^2}$ with
$\mu = e^\eta$. For any real $\theta$; real division and inversion use $x/0 = 0$ and $0^{-1} = 0$.
-/
noncomputable def nbShapeObsInfo (θ : ℝ) (y : ℕ) (η : ℝ) : ℝ :=
  ∑ j ∈ range y, ((θ + j) ^ 2)⁻¹ - θ⁻¹ + (θ + exp η)⁻¹ - (y - exp η) / (θ + exp η) ^ 2

private lemma ascPochhammer_eval_eq_prod (θ : ℝ) (k : ℕ) :
    (ascPochhammer ℝ k).eval θ = ∏ j ∈ range k, (θ + j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

/-- **The negative binomial log mass function in shape and linear predictor.** For $\theta > 0$,
every $\eta$ and every count $y$, the mass $\mathrm{NB}(y; \theta, e^\eta)$ at $y$ of the negative
binomial law with shape $\theta$ and mean $e^\eta$ has logarithm
$\sum_{j<y}\log(\theta+j) - \log y! + \theta\log\theta + y\eta - (y+\theta)\log(\theta+e^\eta)$. -/
theorem log_negBinomialReal_exp_eq_nbLogPmf {θ : ℝ} (hθ : 0 < θ) (η : ℝ) (y : ℕ) :
    log (negBinomialReal θ (exp η) y) = nbLogPmf θ y η := by
  rw [log_negBinomialReal_exp hθ, ascPochhammer_eval_eq_prod,
    log_div (prod_ne_zero_iff.2 fun j _ => by positivity) (by positivity),
    log_prod fun j _ => by positivity]
  rfl

/-! ### Joint derivatives in `(θ, η)` -/

private lemma hasFDerivAt_shape_add_exp (θ η : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => q.1 + exp q.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + exp η • ContinuousLinearMap.snd ℝ ℝ ℝ) (θ, η) := by
  have h : HasFDerivAt (fun q : ℝ × ℝ => exp q.2) (exp η • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (θ, η) :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (θ, η)) (E := ℝ) (F := ℝ)).exp
  exact hasFDerivAt_fst.add h

private lemma hasFDerivAt_inv_shape_add_exp {θ : ℝ} (hθ : 0 < θ) (η : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => (q.1 + exp q.2)⁻¹)
      (-((θ + exp η) ^ 2)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ +
        exp η • ContinuousLinearMap.snd ℝ ℝ ℝ)) (θ, η) :=
  (hasDerivAt_inv (by positivity : θ + exp η ≠ 0)).comp_hasFDerivAt (θ, η)
    (hasFDerivAt_shape_add_exp θ η)

/-- **Joint score of a negative binomial count.** For $\theta > 0$, a count $y$ and every $\eta$,
the function
$\sum_{j<y}\log(\theta+j) - \log y! + \theta\log\theta + y\eta - (y+\theta)\log(\theta+e^\eta)$ of
$(\theta, \eta)$ (for $\theta > 0$ the negative binomial log mass function at $y$ with shape
$\theta$ and mean $e^\eta$; see `log_negBinomialReal_exp_eq_nbLogPmf`) is differentiable with
partial derivatives the shape score
$\sum_{j<y}\frac1{\theta+j} + \log\theta + 1 - \log(\theta+\mu) - \frac{y+\theta}{\theta+\mu}$ and
the score $\theta(y - \mu)/(\theta + \mu)$, with $\mu = e^\eta$. -/
theorem hasFDerivAt_nbLogPmf {θ : ℝ} (hθ : 0 < θ) (y : ℕ) (η : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => nbLogPmf q.1 y q.2)
      (nbShapeScore θ y η • ContinuousLinearMap.fst ℝ ℝ ℝ +
        nbScore θ y η • ContinuousLinearMap.snd ℝ ℝ ℝ) (θ, η) := by
  have hpos : 0 < θ + exp η := by positivity
  have hA : HasDerivAt (fun t : ℝ => ∑ j ∈ range y, log (t + j) - log (y ! : ℝ) + t * log t)
      (∑ j ∈ range y, (θ + j)⁻¹ + (1 * log θ + θ * θ⁻¹)) θ := by
    refine ((HasDerivAt.fun_sum fun j _ => ?_).sub_const _).add
      ((hasDerivAt_id θ).mul (hasDerivAt_log hθ.ne'))
    simpa using ((hasDerivAt_id' (x := θ)).add_const (j : ℝ)).log (by positivity)
  have hL := (hasFDerivAt_shape_add_exp θ η).log hpos.ne'
  have hK := (hasFDerivAt_snd.const_mul (y : ℝ)).sub
    ((hasFDerivAt_fst.const_add (y : ℝ)).mul hL)
  have h := (hA.comp_hasFDerivAt (θ, η) hasFDerivAt_fst).add hK
  convert h using 1
  · funext q
    simp [nbLogPmf, nbKernel]
  · ext <;>
    · simp [nbShapeScore, nbScore]
      field_simp
      ring

/-- **Joint derivative of the `η`-score.** For `θ > 0`, `nbScore θ y η = θ (y - μ) / (θ + μ)` has
partial derivatives `nbCross θ y η` in the shape and `-nbObsWeight θ y η` in `η`. -/
theorem hasFDerivAt_nbScore_prod {θ : ℝ} (hθ : 0 < θ) (y η : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => nbScore q.1 y q.2)
      (nbCross θ y η • ContinuousLinearMap.fst ℝ ℝ ℝ -
        nbObsWeight θ y η • ContinuousLinearMap.snd ℝ ℝ ℝ) (θ, η) := by
  have hpos : 0 < θ + exp η := by positivity
  have h := (hasFDerivAt_fst.mul (hasFDerivAt_snd.exp.const_sub y)).mul
    (hasFDerivAt_inv_shape_add_exp hθ η)
  convert h using 1
  · funext q
    simp [nbScore, div_eq_mul_inv]
  · ext <;>
    · simp [nbCross, nbObsWeight]
      field_simp
      ring

/-- **Joint derivative of the negative binomial shape score.** For $\theta > 0$, a count $y$ and
every $\eta$, the shape score is differentiable in $(\theta, \eta)$ with partial derivatives minus
the observed shape information in $\theta$ and $(y - \mu)\mu/(\theta + \mu)^2$ in $\eta$ (with
$\mu = e^\eta$). Compare `hasFDerivAt_nbScore_prod`. -/
theorem hasFDerivAt_nbShapeScore {θ : ℝ} (hθ : 0 < θ) (y : ℕ) (η : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => nbShapeScore q.1 y q.2)
      (-nbShapeObsInfo θ y η • ContinuousLinearMap.fst ℝ ℝ ℝ +
        nbCross θ y η • ContinuousLinearMap.snd ℝ ℝ ℝ) (θ, η) := by
  have hpos : 0 < θ + exp η := by positivity
  have hS : HasFDerivAt (fun q : ℝ × ℝ => ∑ j ∈ range y, (q.1 + j)⁻¹)
      (∑ j ∈ range y, (-((θ + j) ^ 2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) (θ, η) :=
    HasFDerivAt.fun_sum fun j _ => (hasDerivAt_inv (by positivity : θ + j ≠ 0)).comp_hasFDerivAt
      (θ, η) (hasFDerivAt_fst.add_const (j : ℝ))
  have h := ((((hS.add (hasFDerivAt_fst.log hθ.ne')).add_const 1).sub
    ((hasFDerivAt_shape_add_exp θ η).log hpos.ne')).sub
    ((hasFDerivAt_fst.const_add (y : ℝ)).mul (hasFDerivAt_inv_shape_add_exp hθ η)))
  convert h using 1
  · funext q
    simp [nbShapeScore, div_eq_mul_inv]
  · ext <;>
    · simp [nbShapeObsInfo, nbCross]
      field_simp
      ring

/-! ### Expected information of one count -/

/-- **The mixed second derivative has mean zero.** For `θ > 0`,
`∑ₖ nbCross θ k η · NB(k; θ, e^η) = 0`: the shape and the regression coefficients are
orthogonal parameters. -/
theorem hasSum_nbCross_mul_negBinomialReal {θ : ℝ} (hθ : 0 < θ) (η : ℝ) :
    HasSum (fun k : ℕ => nbCross θ k η * negBinomialReal θ (exp η) k) 0 := by
  have hμ := (exp_pos η).le
  set c := exp η / (θ + exp η) ^ 2
  have h := ((hasSum_mul_negBinomialReal hθ hμ).mul_left c).add
    ((hasSum_negBinomialReal hθ hμ).mul_left (-(c * exp η)))
  convert h using 1
  · funext k
    simp only [nbCross, c]
    ring
  · ring

/-- The trigamma-type part `∑_{j<k} 1 / (θ + j)²` of the observed shape information is at most
`k / θ²`. -/
private lemma sum_inv_sq_le {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    ∑ j ∈ range k, ((θ + j) ^ 2)⁻¹ ≤ k * (θ ^ 2)⁻¹ := by
  calc ∑ j ∈ range k, ((θ + j) ^ 2)⁻¹ ≤ ∑ _j ∈ range k, (θ ^ 2)⁻¹ :=
        sum_le_sum fun j _ => inv_anti₀ (by positivity)
          (pow_le_pow_left₀ hθ.le (by simp) 2)
    _ = k * (θ ^ 2)⁻¹ := by simp

private lemma summable_sum_inv_sq_mul {θ : ℝ} (hθ : 0 < θ) (η : ℝ) :
    Summable fun k : ℕ => (∑ j ∈ range k, ((θ + j) ^ 2)⁻¹) * negBinomialReal θ (exp η) k := by
  have hμ := (exp_pos η).le
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (sum_nonneg fun j _ => by positivity)
    (negBinomialReal_nonneg hθ hμ k)) (fun k => ?_)
    (((hasSum_mul_negBinomialReal hθ hμ).mul_right (θ ^ 2)⁻¹).summable)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (sum_inv_sq_le hθ k) (negBinomialReal_nonneg hθ hμ k)

/-- **Fisher shape information of a negative binomial count.** For a shape $\theta$ and a linear
predictor $\eta$, the expected shape information is
$\mathbb{E}\big[\sum_{j<Y}(\theta + j)^{-2}\big] - \frac1\theta + \frac1{\theta + \mu}$ for
$Y \sim \mathrm{NB}(\theta, \mu)$, with $\mu = e^\eta$. Inverses of zero are read as $0^{-1} = 0$.
The expectation is the series $\sum_k(\cdot)\,\mathrm{NB}(\theta, \mu)\{k\}$, taken as $0$ if it is
not summable. -/
noncomputable def nbShapeFisherInfo (θ η : ℝ) : ℝ :=
  ∑' k : ℕ, (∑ j ∈ range k, ((θ + j) ^ 2)⁻¹) * negBinomialReal θ (exp η) k - θ⁻¹ +
    (θ + exp η)⁻¹

/-- **Expected observed shape information.** For $\theta > 0$ and every $\eta$, the observed shape
information averaged over $Y$ negative binomial with shape $\theta$ and mean $e^\eta$ equals the
Fisher shape information
$\mathbb{E}[\sum_{j<Y}(\theta + j)^{-2}] - \frac1\theta + \frac1{\theta + e^\eta}$. -/
theorem hasSum_nbShapeObsInfo_mul_negBinomialReal {θ : ℝ} (hθ : 0 < θ) (η : ℝ) :
    HasSum (fun k : ℕ => nbShapeObsInfo θ k η * negBinomialReal θ (exp η) k)
      (nbShapeFisherInfo θ η) := by
  have hμ := (exp_pos η).le
  set c := (θ + exp η) ^ 2
  have h := (((summable_sum_inv_sq_mul hθ η).hasSum.add
    ((hasSum_negBinomialReal hθ hμ).mul_left (-θ⁻¹ + (θ + exp η)⁻¹ + exp η / c))).add
    ((hasSum_mul_negBinomialReal hθ hμ).mul_left (-c⁻¹)))
  convert h using 1
  · funext k
    simp only [nbShapeObsInfo, c]
    ring
  · simp only [nbShapeFisherInfo, c]
    field_simp
    ring

/-! ### Information matrices

Parameters are `(β, θ)`; matrices are indexed by `κ ⊕ Unit`, with `Sum.inl j` the coefficient
`βⱼ` and `Sum.inr ()` the shape `θ`. -/

variable {ι κ : Type*}

/-- **Observed information of one negative binomial regression observation.** For a shape $\theta$,
a covariate row $x$, a count $y$ and a linear predictor $\eta$, the observed information in
$(\beta, \theta)$ is the block matrix
$\begin{pmatrix}w\,xx^\top & -c\,x\\ -c\,x^\top & v\end{pmatrix}$ with $w$ the observed weight
$\theta(y + \theta)\mu/(\theta + \mu)^2$, $c = (y - \mu)\mu/(\theta + \mu)^2$ and $v$ the observed
shape information, with $\mu = e^\eta$. -/
noncomputable def nbObsInfoRow (θ : ℝ) (x : κ → ℝ) (y : ℕ) (η : ℝ) :
    Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℝ :=
  fromBlocks (nbObsWeight θ y η • vecMulVec x x) (of fun j _ => -(nbCross θ y η * x j))
    (of fun _ k => -(nbCross θ y η * x k)) (of fun _ _ => nbShapeObsInfo θ y η)

/-- The expected (Fisher) information of one count with covariate row `x` and linear predictor
`η`: `[[F x xᵀ, 0], [0, nbShapeFisherInfo θ η]]` with `F = nbFisherWeight θ η`. It is block
diagonal (`hasSum_nbObsInfoRow`). -/
noncomputable def nbFisherInfoRow (θ : ℝ) (x : κ → ℝ) (η : ℝ) :
    Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℝ :=
  fromBlocks (nbFisherWeight θ η • vecMulVec x x) 0 0 (of fun _ _ => nbShapeFisherInfo θ η)

/-- **Expected information of one negative binomial regression observation.** For $\theta > 0$, a
covariate row $x$ and every $\eta$, the observed information matrix of one observation averaged over
$Y$ negative binomial with shape $\theta$ and mean $\mu = e^\eta$ is the block-diagonal Fisher
information $\begin{pmatrix}F\,xx^\top & 0\\ 0 & v_F\end{pmatrix}$, with
$F = \theta\mu/(\theta + \mu)$ and $v_F$ the Fisher shape information (see `nbShapeFisherInfo`). -/
theorem hasSum_nbObsInfoRow {θ : ℝ} (hθ : 0 < θ) (x : κ → ℝ) (η : ℝ) :
    HasSum (fun k : ℕ => negBinomialReal θ (exp η) k • nbObsInfoRow θ x k η)
      (nbFisherInfoRow θ x η) := by
  refine Pi.hasSum.2 fun a => Pi.hasSum.2 fun b => ?_
  rcases a with j | _ <;> rcases b with l | _
  · simpa [nbObsInfoRow, nbFisherInfoRow, vecMulVec, mul_comm, mul_left_comm, mul_assoc] using
      (hasSum_nbObsWeight_mul_negBinomialReal hθ η).mul_right (x j * x l)
  · simpa [nbObsInfoRow, nbFisherInfoRow, mul_comm, mul_left_comm, mul_assoc] using
      ((hasSum_nbCross_mul_negBinomialReal hθ η).mul_right (-x j))
  · simpa [nbObsInfoRow, nbFisherInfoRow, mul_comm, mul_left_comm, mul_assoc] using
      ((hasSum_nbCross_mul_negBinomialReal hθ η).mul_right (-x l))
  · simpa [nbObsInfoRow, nbFisherInfoRow, mul_comm] using
      hasSum_nbShapeObsInfo_mul_negBinomialReal hθ η

/-- **Quadratic form of the negative binomial observed information.** For a shape $\theta$, a
covariate row $x$, a count $y$, a linear predictor $\eta$ and a direction $(u, s)$, the
observed-information matrix $J$ of one negative binomial regression observation (see `nbObsInfoRow`)
satisfies $(u, s)^\top J\,(u, s) = w(x^\top u)^2 - 2sc\,(x^\top u) + s^2v$, with $w$, $c$ and $v$
the observed weight, mixed term and observed shape information that define that matrix. -/
theorem nbObsInfoRow_quadratic [Fintype κ] (θ : ℝ) (x : κ → ℝ) (y : ℕ) (η : ℝ) (u : κ → ℝ)
    (s : ℝ) :
    Sum.elim u (fun _ : Unit => s) ⬝ᵥ (nbObsInfoRow θ x y η *ᵥ Sum.elim u (fun _ : Unit => s)) =
      nbObsWeight θ y η * (x ⬝ᵥ u) ^ 2 - 2 * s * nbCross θ y η * (x ⬝ᵥ u) +
        s ^ 2 * nbShapeObsInfo θ y η := by
  rw [nbObsInfoRow, fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
    Function.comp_def, smul_mulVec, vecMulVec_mulVec, mulVec, of_apply, Finset.univ_unique,
    Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  have h1 : ∀ (w c A : ℝ) (a : κ), u a * (w * (x a * A) + -(c * x a) * s) =
      x a * u a * (w * A - c * s) := fun w c A a => by ring
  have h2 : ∀ (c : ℝ) (a : κ), -(c * x a) * u a = x a * u a * -c := fun c a => by ring
  simp_rw [h1, h2, ← Finset.sum_mul]
  ring

variable [Fintype ι] [Fintype κ]

/-- **Joint negative binomial regression log-likelihood.** For a design $X$, offset $o$ and counts
$y$, the joint log-likelihood in $(\beta, \theta)$ is
$\sum_i\big(c_i + y_i\eta_i - (y_i + \theta)\log(\theta + e^{\eta_i})\big)$ with $\eta = X\beta + o$
and $c_i = \sum_{j < y_i}\log(\theta + j) - \log y_i! + \theta\log\theta$, each summand being the
negative binomial log mass function in shape and linear predictor (see `nbLogPmf`) at $\theta$,
$y_i$ and $\eta_i$. -/
noncomputable def nbJointLogLik (X : Matrix ι κ ℝ) (o : ι → ℝ) (y : ι → ℕ) (p : (κ → ℝ) × ℝ) :
    ℝ :=
  ∑ i, nbLogPmf p.2 (y i) ((X *ᵥ p.1) i + o i)

/-- The shape component of the joint score, `∑ᵢ nbShapeScore θ yᵢ ηᵢ`. -/
noncomputable def nbJointShapeScore (X : Matrix ι κ ℝ) (o : ι → ℝ) (y : ι → ℕ)
    (p : (κ → ℝ) × ℝ) : ℝ :=
  ∑ i, nbShapeScore p.2 (y i) ((X *ᵥ p.1) i + o i)

/-- **Joint observed information of negative binomial regression.** For a shape $\theta$, design
$X$, offset $o$, counts $y$ and coefficients $\beta$, the joint observed information is the sum over
observations of the one-observation observed-information matrices (see `nbObsInfoRow`) at
$\eta_i = (X\beta)_i + o_i$. See `hasDerivAt_nbJointScore_line` (the joint observed information is
minus the Hessian). -/
noncomputable def nbJointObsInfo (θ : ℝ) (X : Matrix ι κ ℝ) (o : ι → ℝ) (y : ι → ℕ)
    (β : κ → ℝ) : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℝ :=
  ∑ i, nbObsInfoRow θ (X i) (y i) ((X *ᵥ β) i + o i)

/-- The joint expected (Fisher) information `∑ᵢ nbFisherInfoRow θ (X i) ηᵢ` of the regression: the
sum over observations of the per-count means of `nbObsInfoRow` (`hasSum_nbObsInfoRow`). -/
noncomputable def nbJointFisherInfo (θ : ℝ) (X : Matrix ι κ ℝ) (o : ι → ℝ) (β : κ → ℝ) :
    Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℝ :=
  ∑ i, nbFisherInfoRow θ (X i) ((X *ᵥ β) i + o i)

omit [Fintype ι] in
private lemma hasFDerivAt_predictor_prod (X : Matrix ι κ ℝ) (o : ι → ℝ)
    (p : (κ → ℝ) × ℝ) (i : ι) :
    HasFDerivAt (fun q : (κ → ℝ) × ℝ => (q.2, (X *ᵥ q.1) i + o i))
      ((ContinuousLinearMap.snd ℝ (κ → ℝ) ℝ).prod
        ((Real.dotL (X i)).comp (ContinuousLinearMap.fst ℝ (κ → ℝ) ℝ))) p := by
  refine hasFDerivAt_snd.prodMk ?_
  have h : (fun q : (κ → ℝ) × ℝ => (X *ᵥ q.1) i + o i) =
      fun q => Real.dotL (X i) (ContinuousLinearMap.fst ℝ (κ → ℝ) ℝ q) + o i := by
    funext q
    simp [mulVec, dotProduct_comm]
  rw [h]
  exact (((Real.dotL (X i)).comp (ContinuousLinearMap.fst ℝ (κ → ℝ) ℝ)).hasFDerivAt).add_const _

/-- **The joint score.** For `θ > 0`, the joint log-likelihood is differentiable at `(β, θ)` with
derivative `(v, s) ↦ ⟪v, Xᵀ s(β, θ)⟫ + s · ∑ᵢ nbShapeScore θ yᵢ ηᵢ`: the `β`-block is the
fixed-shape score vector `nbGradient`, the `θ`-block is `nbJointShapeScore`. -/
theorem hasFDerivAt_nbJointLogLik (X : Matrix ι κ ℝ) (o : ι → ℝ) (y : ι → ℕ)
    {p : (κ → ℝ) × ℝ} (hθ : 0 < p.2) :
    HasFDerivAt (nbJointLogLik X o y)
      ((Real.dotL (nbGradient p.2 X o (fun i => (y i : ℝ)) p.1)).comp
          (ContinuousLinearMap.fst ℝ (κ → ℝ) ℝ) +
        nbJointShapeScore X o y p • ContinuousLinearMap.snd ℝ (κ → ℝ) ℝ) p := by
  have h : HasFDerivAt (nbJointLogLik X o y) (∑ i,
      (nbShapeScore p.2 (y i) ((X *ᵥ p.1) i + o i) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        nbScore p.2 (y i) ((X *ᵥ p.1) i + o i) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ (κ → ℝ) ℝ).prod
        ((Real.dotL (X i)).comp (ContinuousLinearMap.fst ℝ (κ → ℝ) ℝ)))) p := by
    unfold nbJointLogLik
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have := (hasFDerivAt_nbLogPmf hθ (y i) ((X *ᵥ p.1) i + o i)).comp p
      (hasFDerivAt_predictor_prod X o p i)
    exact this
  convert h using 1
  ext v
  · simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.snd_comp_inl, smul_zero, add_zero, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.coe_fst', Real.dotL_apply,
      ContinuousLinearMap.fst_comp_prod, ContinuousLinearMap.snd_comp_prod, _root_.sum_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero,
      zero_add, nbGradient, dotProduct, mulVec, transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · simp [nbJointShapeScore]

/-- **The joint observed information is minus the Hessian.** For a design $X$, offset $o$ and counts
$y$, let $\ell(\beta, \theta) = \sum_i\log\mathrm{NB}(y_i; \theta, e^{\eta_i})$ with
$\eta = X\beta + o$ be the joint negative binomial log-likelihood. For $\theta > 0$ and a direction
$d = (u, s)$, the derivative at $t = 0$ of $t \mapsto \nabla\ell((\beta, \theta) + td)\cdot d$ is
$-d^\top Jd$, where $J = \sum_i J_i$ is the joint observed information (see `nbJointObsInfo`) and
$J_i$ is the explicit one-observation block matrix at $\eta_i = (X\beta)_i + o_i$ (see
`nbObsInfoRow`). -/
theorem hasDerivAt_nbJointScore_line (X : Matrix ι κ ℝ) (o : ι → ℝ) (y : ι → ℕ)
    {p : (κ → ℝ) × ℝ} (hθ : 0 < p.2) (d : (κ → ℝ) × ℝ) :
    HasDerivAt (fun t : ℝ =>
        nbGradient (p + t • d).2 X o (fun i => (y i : ℝ)) (p + t • d).1 ⬝ᵥ d.1 +
          nbJointShapeScore X o y (p + t • d) * d.2)
      (-(Sum.elim d.1 (fun _ : Unit => d.2) ⬝ᵥ
        (nbJointObsInfo p.2 X o y p.1 *ᵥ Sum.elim d.1 (fun _ : Unit => d.2)))) 0 := by
  obtain ⟨β, θ⟩ := p
  obtain ⟨u, s⟩ := d
  simp only at hθ ⊢
  have hfun : (fun t : ℝ => nbGradient ((β, θ) + t • (u, s)).2 X o (fun i => (y i : ℝ))
      ((β, θ) + t • (u, s)).1 ⬝ᵥ u + nbJointShapeScore X o y ((β, θ) + t • (u, s)) * s) =
      fun t => ∑ i, (nbScore (θ + t * s) (y i) ((X *ᵥ β) i + o i + t * (X *ᵥ u) i) * (X *ᵥ u) i +
        nbShapeScore (θ + t * s) (y i) ((X *ᵥ β) i + o i + t * (X *ᵥ u) i) * s) := by
    funext t
    rw [Finset.sum_add_distrib, nbJointShapeScore, Finset.sum_mul, nbGradient, dotProduct_comm,
      dotProduct_transpose_mulVec]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, dotProduct,
      mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply]
    congr 1
    · exact sum_congr rfl fun i _ => by ring_nf
    · exact sum_congr rfl fun i _ => by ring_nf
  rw [hfun, nbJointObsInfo, sum_mulVec, dotProduct_sum, ← sum_neg_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  rw [nbObsInfoRow_quadratic]
  have hline : HasDerivAt (fun t : ℝ => (θ + t * s, (X *ᵥ β) i + o i + t * (X *ᵥ u) i))
      (s, (X *ᵥ u) i) 0 := by
    refine HasDerivAt.prodMk ?_ ?_
    · simpa using ((hasDerivAt_id' (x := (0 : ℝ))).mul_const s).const_add θ
    · simpa using ((hasDerivAt_id' (x := (0 : ℝ))).mul_const ((X *ᵥ u) i)).const_add
        ((X *ᵥ β) i + o i)
  have h1 := (hasFDerivAt_nbScore_prod hθ (y i) ((X *ᵥ β) i + o i)).comp_hasDerivAt_of_eq
    (0 : ℝ) hline (by simp)
  have h2 := (hasFDerivAt_nbShapeScore hθ (y i) ((X *ᵥ β) i + o i)).comp_hasDerivAt_of_eq
    (0 : ℝ) hline (by simp)
  convert (h1.mul_const ((X *ᵥ u) i)).add (h2.mul_const s) using 1
  · rfl
  · simp [mulVec, dotProduct]
    ring

/-! ### Block-diagonal Fisher information and inference for `β` -/

/-- **The joint Fisher information is block diagonal**: the `β`-block is the fixed-shape Fisher
information `Xᵀ diag(F) X` with weights `Fᵢ = nbFisherWeight θ ηᵢ`, the `θ`-block is
`∑ᵢ nbShapeFisherInfo θ ηᵢ`, and the cross blocks vanish (`hasSum_nbCross_mul_negBinomialReal`). -/
theorem nbJointFisherInfo_eq_fromBlocks [DecidableEq ι] (θ : ℝ) (X : Matrix ι κ ℝ) (o : ι → ℝ)
    (β : κ → ℝ) :
    nbJointFisherInfo θ X o β =
      fromBlocks (Xᵀ * diagonal (fun i => nbFisherWeight θ ((X *ᵥ β) i + o i)) * X) 0 0
        (of fun _ _ => ∑ i, nbShapeFisherInfo θ ((X *ᵥ β) i + o i)) := by
  ext (j | _) (l | _)
  · rw [fromBlocks_apply₁₁, Matrix.mul_apply]
    simp only [nbJointFisherInfo, nbFisherInfoRow, Matrix.sum_apply, fromBlocks_apply₁₁,
      Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, mul_diagonal, transpose_apply]
    exact sum_congr rfl fun _ _ => by ring
  all_goals simp [nbJointFisherInfo, nbFisherInfoRow, Matrix.sum_apply]

/-- **Estimating the shape does not change the coefficient information.** For a shape $\theta$, a
real design matrix $X$ with finitely many rows $i$ and columns, offset $o$ and coefficients $\beta$,
let $\eta_i = (X\beta)_i + o_i$, $\mu_i = e^{\eta_i}$, $F_i = \theta\mu_i/(\theta + \mu_i)$ and
$v_{F,i}$ the Fisher shape information at $\eta_i$ (see `nbShapeFisherInfo`). If
$A = X^\top\operatorname{diag}(F_i)X$ is invertible and the total shape information
$D = \sum_iv_{F,i}$ is nonzero, then the inverse of the joint Fisher information is
$\begin{pmatrix}A^{-1} & 0\\ 0 & D^{-1}\end{pmatrix}$. -/
theorem inv_nbJointFisherInfo [DecidableEq ι] [DecidableEq κ] (θ : ℝ) (X : Matrix ι κ ℝ) (o : ι → ℝ)
    (β : κ → ℝ) (hA : IsUnit (Xᵀ * diagonal (fun i => nbFisherWeight θ ((X *ᵥ β) i + o i)) * X))
    (hD : ∑ i, nbShapeFisherInfo θ ((X *ᵥ β) i + o i) ≠ 0) :
    (nbJointFisherInfo θ X o β)⁻¹ =
      fromBlocks (Xᵀ * diagonal (fun i => nbFisherWeight θ ((X *ᵥ β) i + o i)) * X)⁻¹ 0 0
        (of fun _ _ => (∑ i, nbShapeFisherInfo θ ((X *ᵥ β) i + o i))⁻¹) := by
  rw [nbJointFisherInfo_eq_fromBlocks]
  refine inv_eq_right_inv ?_
  rw [fromBlocks_multiply, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hA)]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← fromBlocks_one]
  congr 1
  ext
  simp [Matrix.mul_apply, hD]

/-- **Coefficient block of the inverse joint Fisher information.** For a shape $\theta$, design $X$,
offset $o$ and coefficients $\beta$, if $A = X^\top\operatorname{diag}(F_i)X$, with Fisher weights
$F_i = \theta\mu_i/(\theta + \mu_i)$ and $\mu_i = e^{(X\beta)_i + o_i}$ (see `nbFisherWeight`), is
invertible and the total shape information $D = \sum_i d_i$ is nonzero, $d_i$ being the Fisher shape
information of a count with shape $\theta$ and linear predictor $(X\beta)_i + o_i$ (see
`nbShapeFisherInfo`), the coefficient block of the inverse joint Fisher information is $A^{-1}$, the
inverse fixed-shape information. -/
theorem toBlocks₁₁_inv_nbJointFisherInfo [DecidableEq ι] [DecidableEq κ] (θ : ℝ) (X : Matrix ι κ ℝ)
    (o : ι → ℝ) (β : κ → ℝ)
    (hA : IsUnit (Xᵀ * diagonal (fun i => nbFisherWeight θ ((X *ᵥ β) i + o i)) * X))
    (hD : ∑ i, nbShapeFisherInfo θ ((X *ᵥ β) i + o i) ≠ 0) :
    (nbJointFisherInfo θ X o β)⁻¹.toBlocks₁₁ =
      (Xᵀ * diagonal (fun i => nbFisherWeight θ ((X *ᵥ β) i + o i)) * X)⁻¹ := by
  rw [inv_nbJointFisherInfo θ X o β hA hD, toBlocks_fromBlocks₁₁]

/-! ### Consistency with an estimated shape -/

/-- **Averaged joint negative binomial log-likelihood.** For covariate rows $x_i$ with finitely many
entries, offsets $o_i$ and counts $y_i$ of a sample and $p = (\beta, \theta)$, the averaged joint
log-likelihood of the first $n$ observations is
$n^{-1}\sum_{i<n}\ell_\theta(y_i, x_i^\top\beta + o_i)$, where $\ell_\theta(y, \eta)$ denotes
$\sum_{j<y}\log(\theta+j) - \log y! + \theta\log\theta + y\eta - (y+\theta)\log(\theta+e^\eta)$ (for
$\theta > 0$ the log mass function at $y$ of the negative binomial law with shape $\theta$ and mean
$e^\eta$; see `log_negBinomialReal_exp_eq_nbLogPmf`). For $n = 0$ the average is $0$ ($0^{-1} = 0$).
Here $\log$ is the real logarithm extended by $\log 0 = 0$ and $\log x = \log|x|$ for $x < 0$. -/
noncomputable def nbAvgLogLik {Ω : Type*} (x : ℕ → Ω → κ → ℝ) (o : ℕ → Ω → ℝ) (y : ℕ → Ω → ℕ)
    (n : ℕ) (ω : Ω) (p : (κ → ℝ) × ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ range n, nbLogPmf p.2 (y i ω) (x i ω ⬝ᵥ p.1 + o i ω)

omit [Fintype ι] in
/-- **Averaged and joint negative binomial log-likelihoods.** For a sample whose covariate rows have
finitely many entries, and every $n$ and $p$, the averaged joint log-likelihood of the first $n$
observations equals $n^{-1}$ times the joint log-likelihood of the design with rows
$x_0, \dots, x_{n-1}$. -/
theorem nbAvgLogLik_eq_nbJointLogLik {Ω : Type*} (x : ℕ → Ω → κ → ℝ) (o : ℕ → Ω → ℝ)
    (y : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) (p : (κ → ℝ) × ℝ) :
    nbAvgLogLik x o y n ω p = (n : ℝ)⁻¹ *
      nbJointLogLik (of fun i : Fin n => x i ω) (fun i => o i ω) (fun i => y i ω) p := by
  simp only [nbAvgLogLik, nbJointLogLik, mulVec, of_apply]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun i => nbLogPmf p.2 (y i ω) (x i ω ⬝ᵥ p.1 + o i ω)) n).symm

/-- A unique maximizer of a continuous function on a compact set is well separated. -/
private lemma exists_sub_le_of_isCompact {Θ : Type*} [PseudoMetricSpace Θ] {M : Θ → ℝ}
    {K : Set Θ} (hK : IsCompact K) (hM : ContinuousOn M K) {p₀ : Θ}
    (hident : ∀ p ∈ K, p ≠ p₀ → M p < M p₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ K, ε ≤ dist p p₀ → M p ≤ M p₀ - δ := by
  set C := K ∩ {p | ε ≤ dist p p₀}
  rcases C.eq_empty_or_nonempty with hC | hC
  · refine ⟨1, one_pos, fun p hp hpε => ?_⟩
    exact absurd (show p ∈ C from ⟨hp, hpε⟩) (hC ▸ Set.notMem_empty p)
  have hCc : IsCompact C := hK.inter_right (isClosed_le continuous_const
    (continuous_id.dist continuous_const))
  obtain ⟨q, hq, hmax⟩ := hCc.exists_isMaxOn hC (hM.mono Set.inter_subset_left)
  have hq0 : q ≠ p₀ := by
    rintro rfl
    have := hq.2
    simp only [Set.mem_ofPred_eq, dist_self] at this
    linarith
  refine ⟨M p₀ - M q, sub_pos.2 (hident q hq.1 hq0), fun p hp hpε => ?_⟩
  have := isMaxOn_iff.1 hmax p ⟨hp, hpε⟩
  linarith

/-- **Consistency of the joint negative binomial maximum-likelihood estimate.** Let $K$ be a compact
set of pairs $(\beta, \theta)$, all with $\theta > 0$, and $M$ a criterion continuous on $K$ with
unique maximizer $p_0 \in K$. Suppose the averaged joint negative binomial log-likelihood
$\bar\ell_n$ of a sample converges to $M$ uniformly on $K$ in probability, and $\hat p_n \in K$ with
probability tending to one with $P(\bar\ell_n(\hat p_n) < \bar\ell_n(p_0) - \delta) \to 0$ for every
$\delta > 0$ (outer probabilities). Then $\hat p_n \to p_0$ in probability. -/
theorem tendstoInMeasure_nbJointMLE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (x : ℕ → Ω → κ → ℝ) (o : ℕ → Ω → ℝ) (y : ℕ → Ω → ℕ) {M : (κ → ℝ) × ℝ → ℝ}
    {K : Set ((κ → ℝ) × ℝ)} (hK : IsCompact K) (hM : ContinuousOn M K) {p₀ : (κ → ℝ) × ℝ}
    (hp₀ : p₀ ∈ K) (hKpos : ∀ p ∈ K, 0 < p.2)
    (hident : ∀ p ∈ K, p ≠ p₀ → M p < M p₀)
    (hunif : ∀ ε > 0, Tendsto (fun n : ℕ =>
      P {ω | ∃ p ∈ K, ε ≤ |nbAvgLogLik x o y n ω p - M p|}) atTop (𝓝 0))
    {phat : ℕ → Ω → (κ → ℝ) × ℝ} (hphatK : Tendsto (fun n => P {ω | phat n ω ∉ K}) atTop (𝓝 0))
    (hmax : ∀ δ > 0, Tendsto (fun n => P {ω |
      nbAvgLogLik x o y n ω (phat n ω) < nbAvgLogLik x o y n ω p₀ - δ}) atTop (𝓝 0)) :
    TendstoInMeasure P phat atTop (fun _ => p₀) := by
  -- The target shape is in the model domain; the rest of the proof is the
  -- abstract compact-maximizer argument, which does not need positivity.
  have _hθ₀ : 0 < p₀.2 := hKpos p₀ hp₀
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  obtain ⟨δ, hδ, hsep⟩ := exists_sub_le_of_isCompact hK hM hident hε
  have hsum := ((hphatK.add (hmax (δ / 3) (by positivity))).add
    (hunif (δ / 3) (by positivity)))
  rw [add_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
      (add_le_add_left (measure_union_le _ _) _))
  simp only [Set.mem_ofPred_eq] at hω
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_exists, not_and, not_le] at hcon
  obtain ⟨⟨hK', hmx⟩, hu⟩ := hcon
  have h1 := hsep _ (not_not.1 hK') hω
  have h2 := (abs_lt.1 (hu _ (not_not.1 hK'))).2
  have h3 := (abs_lt.1 (hu _ hp₀)).1
  linarith

/-- **The estimated shape is consistent** whenever the joint estimator is
(`tendstoInMeasure_nbJointMLE`). -/
theorem tendstoInMeasure_snd_of_nbJointMLE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {phat : ℕ → Ω → (κ → ℝ) × ℝ} {p₀ : (κ → ℝ) × ℝ}
    (h : TendstoInMeasure P phat atTop (fun _ => p₀)) :
    TendstoInMeasure P (fun n ω => (phat n ω).2) atTop (fun _ => p₀.2) :=
  h.comp_const_of_continuousAt continuous_snd.continuousAt

/-- **Plug-in Fisher weights.** If `(β̂, θ̂) → (β₀, θ₀)` in probability with `θ₀ > 0`, then the
plug-in Fisher weights `nbFisherWeight θ̂ ((X β̂)ᵢ + oᵢ)` converge in probability to the weights at
`(β₀, θ₀)`. The entries of the plug-in `β`-block follow in
`tendstoInMeasure_nbFisherInfo_plugIn`. -/
theorem tendstoInMeasure_nbFisherWeight_plugIn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : Matrix ι κ ℝ) (o : ι → ℝ) {phat : ℕ → Ω → (κ → ℝ) × ℝ} {p₀ : (κ → ℝ) × ℝ}
    (hθ : 0 < p₀.2) (h : TendstoInMeasure P phat atTop (fun _ => p₀)) :
    TendstoInMeasure P (fun n ω i => nbFisherWeight (phat n ω).2 ((X *ᵥ (phat n ω).1) i + o i))
      atTop (fun _ i => nbFisherWeight p₀.2 ((X *ᵥ p₀.1) i + o i)) := by
  refine h.comp_const_of_continuousAt (f := fun p : (κ → ℝ) × ℝ => fun i =>
    nbFisherWeight p.2 ((X *ᵥ p.1) i + o i)) ?_
  refine continuousAt_pi.2 fun i => ?_
  have hη : Continuous fun p : (κ → ℝ) × ℝ => (X *ᵥ p.1) i + o i := by
    simp only [mulVec, dotProduct]
    fun_prop
  unfold nbFisherWeight
  refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
  positivity

/-- **Plug-in `β`-block of the Fisher information.** If `(β̂, θ̂) → (β₀, θ₀)` in probability with
`θ₀ > 0`, then every entry of the plug-in `β`-block `Xᵀ diag(F(β̂, θ̂)) X` converges in
probability to the corresponding entry at `(β₀, θ₀)`. By `toBlocks₁₁_inv_nbJointFisherInfo` this
block is the information for `β` whether or not the shape is estimated. -/
theorem tendstoInMeasure_nbFisherInfo_plugIn [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (X : Matrix ι κ ℝ) (o : ι → ℝ) {phat : ℕ → Ω → (κ → ℝ) × ℝ}
    {p₀ : (κ → ℝ) × ℝ} (hθ : 0 < p₀.2) (h : TendstoInMeasure P phat atTop (fun _ => p₀))
    (j l : κ) :
    TendstoInMeasure P (fun n ω =>
        (Xᵀ * diagonal (fun i => nbFisherWeight (phat n ω).2 ((X *ᵥ (phat n ω).1) i + o i)) *
          X) j l)
      atTop (fun _ =>
        (Xᵀ * diagonal (fun i => nbFisherWeight p₀.2 ((X *ᵥ p₀.1) i + o i)) * X) j l) := by
  refine (tendstoInMeasure_nbFisherWeight_plugIn X o hθ h).comp_const_of_continuousAt
    (f := fun w : ι → ℝ => (Xᵀ * diagonal w * X) j l) ?_
  have hw : (fun w : ι → ℝ => (Xᵀ * diagonal w * X) j l) = fun w => ∑ i, X i j * w i * X i l := by
    funext w
    rw [Matrix.mul_apply]
    simp only [mul_diagonal, transpose_apply]
  rw [hw]
  exact (by fun_prop : Continuous fun w : ι → ℝ => ∑ i, X i j * w i * X i l).continuousAt

end MathlibExt.Probability.Statistics.GLM.NegativeBinomial
