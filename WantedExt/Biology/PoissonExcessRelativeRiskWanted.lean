/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.CovarianceMatrix
public import MathlibExt.Probability.Statistics.FisherInformation
public import MathlibExt.Probability.Statistics.MonotoneLikelihoodRatio
public import MathlibExt.Probability.Statistics.PCA
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Covariance

/-! # Poisson excess relative risk and SUMA dose-error correction -/

@[expose] public section

namespace WantedExt.Biology.PoissonExcessRelativeRiskWanted

open MeasureTheory ProbabilityTheory Filter Matrix
open MathlibExt.Probability.Finance.PortfolioVariance (covMatrix)
open scoped BigOperators Topology

/-- Fixed person-year design: follow-up times, three background covariates, two effect
modifiers, and the known second exposure. -/
structure ERRDesign (n : ℕ) where
  time : Fin n → ℝ
  background : Fin 3 → Fin n → ℝ
  modifier : Fin 2 → Fin n → ℝ
  knownDose : Fin n → ℝ

/-- Background hazard $e^{a_0 + a_1 C_{1,i} + a_2 C_{2,i} + a_3 C_{3,i}}$ of person-year $i$, with
the parameter order $\theta = (a_0, a_1, a_2, a_3, b_1, a_4, a_5, b_2)$. -/
noncomputable def backgroundRate {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (i : Fin n) : ℝ :=
  Real.exp (θ 0 + θ 1 * d.background 0 i + θ 2 * d.background 1 i +
    θ 3 * d.background 2 i)

/-- Multiplicative effect modifier $e^{a_4 A_{1,i} + a_5 A_{2,i}}$ of the uncertain first dose
for person-year $i$. -/
noncomputable def effectModifier {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (i : Fin n) : ℝ :=
  Real.exp (θ 5 * d.modifier 0 i + θ 6 * d.modifier 1 i)

/-- Excess relative risk hazard of person-year $i$ at the first-exposure vector $x$:
the background rate $r_i$ (`backgroundRate`) times $1 + b_1 x_i m_i + b_2 X_{2,i}$, where
$m_i = e^{a_4 A_{1,i} + a_5 A_{2,i}}$ is the effect modifier and $X_{2,i}$ the known dose. -/
noncomputable def hazard {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  backgroundRate d θ i * (1 + θ 4 * x i * effectModifier d θ i + θ 7 * d.knownDose i)

/-- The Poisson mean $t_i h_i$ of person-year $i$: its follow-up time times its hazard. -/
noncomputable def countMean {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => d.time i * hazard d θ x i

/-- Independent Poisson event counts with means $t_i h_i$, conditional on a fixed dose vector;
a negative mean is read as $0$. -/
noncomputable def countLaw {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (x : Fin n → ℝ) : Measure (Fin n → ℕ) :=
  Measure.pi fun i => poissonMeasure (Real.toNNReal (countMean d θ x i))

/-- Product Poisson likelihood $\prod_i e^{-\mu_i} \mu_i^{y_i} / y_i!$ of the counts $y$, with means
$\mu_i = t_i h_i$. -/
noncomputable def likelihood {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (x : Fin n → ℝ) (y : Fin n → ℕ) : ℝ :=
  ∏ i, poissonLik (fun _ => countMean d θ x i) (y i) 0

/-- The piecewise-exponential survival likelihood $\prod_i h_i^{y_i}\, e^{-t_i h_i}$ of the counts
$y$, with hazards $h_i$ at the dose vector $x$ and follow-up times $t_i$. -/
noncomputable def survivalLikelihood {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (x : Fin n → ℝ) (y : Fin n → ℕ) : ℝ :=
  ∏ i, hazard d θ x i ^ y i * Real.exp (-countMean d θ x i)

/-- The SUMA dose-error relations under the law $P$ of the dose errors, given the Monte Carlo
mean vector $z$: the shared errors $\epsilon_{SM}, \epsilon_{SA}$ and the unshared errors
$\epsilon_{M,i}, \epsilon_{A,i}$ are integrable, with $E\epsilon_{SM} = E\epsilon_{M,i} = 1$ and
$E\epsilon_{SA} = E\epsilon_{A,i} = 0$; almost surely
$x_i = \epsilon_{SM}\,\epsilon_{M,i}\,z_i + \epsilon_{SA} + \epsilon_{A,i}$; and $E x_i = z_i$ (the
Berkson condition). -/
def IsSUMA {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (x : Ω → Fin n → ℝ) (z : Fin n → ℝ) (sm sa : Ω → ℝ)
    (um ua : Fin n → Ω → ℝ) : Prop :=
  Integrable sm P ∧ Integrable sa P ∧
  (∀ i, Integrable (um i) P ∧ Integrable (ua i) P) ∧
  (∫ ω, sm ω ∂P) = 1 ∧ (∫ ω, sa ω ∂P) = 0 ∧
  (∀ i, (∫ ω, um i ω ∂P) = 1 ∧ (∫ ω, ua i ω ∂P) = 0) ∧
  (∀ᵐ ω ∂P, ∀ i, x ω i = sm ω * um i ω * z i + sa ω + ua i ω) ∧
  (∀ i, (∫ ω, x ω i ∂P) = z i)

/-- The law of the event counts averaged over the dose errors: the mixture under $P$ of the
independent Poisson laws at the doses $x(\omega)$. -/
noncomputable def mixtureLaw {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (d : ERRDesign n) (θ : Fin 8 → ℝ) (x : Ω → Fin n → ℝ) :
    Measure (Fin n → ℕ) :=
  P.bind fun ω => countLaw d θ (x ω)

/-- The $8 \times n$ matrix $Q$ with $Q_{ji} = \partial_{\theta_j} \log h_i(z)$: the derivative of
the log hazard of person-year $i$ at the mean doses $z$ in the parameter $\theta_j$. -/
noncomputable def logRateDerivatives {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (z : Fin n → ℝ) : Matrix (Fin 8) (Fin n) ℝ :=
  fun j i => deriv (fun (s : ℝ) => Real.log (hazard d (θ + s • Pi.single j 1) z i)) 0

/-- The Poisson score $S(y) = Q\,(y - \mu)$ at the mean-dose fit, with $\mu_i = t_i h_i(z)$, for
real count vectors $y$. -/
noncomputable def score {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (z y : Fin n → ℝ) : Fin 8 → ℝ :=
  (logRateDerivatives d θ z).mulVec (y - countMean d θ z)

/-- The Fisher information of the Poisson model at the mean doses along the line $\theta + s v$, at
$s = 0$. -/
noncomputable def directionalInformation {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (z : Fin n → ℝ) (v : Fin 8 → ℝ) : ℝ :=
  MathlibExt.Probability.Statistics.FisherInformation.fisherInformation Measure.count
    (fun (s : ℝ) y => likelihood d (θ + s • v) z y) 0

/-- The Fisher information matrix with entries $I_{jl} = (I(e_j + e_l) - I(e_j - e_l)) / 4$,
where $I(v)$ is the directional Fisher information along $v$. -/
noncomputable def information {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (z : Fin n → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  fun j l => (directionalInformation d θ z (Pi.single j 1 + Pi.single l 1) -
    directionalInformation d θ z (Pi.single j 1 - Pi.single l 1)) / 4

/-- The diagonal matrix $G = \operatorname{diag}(t_i\, r_i\, m_i)$, with the background rate
$r_i = e^{a_0 + a_1 C_{1,i} + a_2 C_{2,i} + a_3 C_{3,i}}$ and the effect modifier
$m_i = e^{a_4 A_{1,i} + a_5 A_{2,i}}$. The source prints it without the factor
$m_i$. -/
noncomputable def doseSensitivity {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => d.time i * backgroundRate d θ i * effectModifier d θ i

/-- The first-order estimator $\theta + I^{-1} S(y)$. -/
noncomputable def linearizedEstimate {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (z y : Fin n → ℝ) : Fin 8 → ℝ :=
  θ + (information d θ z)⁻¹.mulVec (score d θ z y)

/-- Arithmetic work of dense `p × n` by `n × k` multiplication using a zero-initialized
accumulator: one multiplication and one addition per summand. -/
def productWork (p n k : ℕ) : ℕ :=
  ∑ _r : Fin p, ∑ _c : Fin k, ∑ _i : Fin n, 2

/-- The arithmetic work $2 + p(2k + 1) + p^2(2k + 1)$ of the unbiased sample covariance of $k$
samples with $p$ coordinates. -/
def covarianceWork (p k : ℕ) : ℕ :=
  2 + (∑ _r : Fin p, k + 1 + k) +
    ∑ _r : Fin p, ∑ _s : Fin p, 2 * k + 1

/-- The work `productWork p n k + covarianceWork p k` of first transforming the replicates by a
$p \times n$ matrix, then taking their covariance. -/
def efficientWork (p n k : ℕ) : ℕ :=
  productWork p n k + covarianceWork p k

/-- The work `covarianceWork n k + 3 p² n²` of taking the $n \times n$ dose covariance, then
evaluating each of the $p^2$ entries of the double contraction as a sum of $n^2$ terms, each
with two multiplications and one addition. -/
def directWork (p n k : ℕ) : ℕ :=
  covarianceWork n k +
    ∑ _r : Fin p, ∑ _s : Fin p, ∑ _i : Fin n, ∑ _j : Fin n, 3

/-- **SUMA-corrected variance for the Poisson excess relative risk model.**
Let the follow-up times $t_i$ and the fitted hazards $h_i(z)$ at the Monte Carlo mean doses $z$
be positive, the count means $t_i h_i(x)$ be nonnegative at every dose vector $x(\omega)$, the
doses be measurable and square-integrable and satisfy the SUMA and Berkson relations under $P$,
and the fitted Fisher information $I$ be nonsingular, and let the map from doses to count laws
be measurable, with $\mu_i = t_i h_i(z)$, $Q$ the matrix of
log-rate derivatives and $G$ the dose sensitivity. Then:

* at every dose vector $v$ with $t_i h_i(v) \ge 0$ for all $i$, the independent Poisson counts
  have the product Poisson likelihood, which equals the piecewise-exponential survival
  likelihood up to the factor $\prod_i y_i! / t_i^{y_i}$;
* $I = Q \operatorname{diag}(\mu) Q^{\mathsf T}$ (the source's S1 File);
* under the count law averaged over the dose errors, the score has covariance
  $I + b_1^2 M \operatorname{Cov}(X_1 \mid Z_1) M^{\mathsf T}$ with $M = Q G$, and the first-order
  estimator $\theta + I^{-1} S$ has covariance
  $I^{-1} + b_1^2 I^{-1} M \operatorname{Cov}(X_1 \mid Z_1) M^{\mathsf T} I^{-1}$;
* any score-solving fit through the mean counts, differentiable there, differs from
  $\theta + I^{-1} S$ by $o(\lVert y - \mu \rVert)$;
* the derivative of $t_i h_i$ in the first dose $x_i$ at $z$ is $b_1 G_{ii}$, and $G$ is the
  source's background-only matrix $\operatorname{diag}(t_i r_i)$, with background rates
  $r_i = e^{a_0 + a_1 C_{1,i} + a_2 C_{2,i} + a_3 C_{3,i}}$, when every modifier exponent
  $a_4 A_{1,i} + a_5 A_{2,i}$ is zero.

The source prints $G$ without the factor $e^{a_4 A_{1,i} + a_5 A_{2,i}}$. Its
approximation $\hat\theta - \theta \approx I^{-1} S$ is read here as the first-order expansion
above; no exact covariance identity for the nonlinear fit is asserted.

Source: Z. Zhang et al., "Correction of confidence intervals in excess relative risk
models using Monte Carlo dosimetry systems with shared errors", PLoS ONE 12(4) (2017),
e0174641, Data and methods, Eq (1), the SUMA model and Eq (2), and S1 File,
https://doi.org/10.1371/journal.pone.0174641. -/
theorem_wanted poisson_err_suma_corrected_variance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) (d : ERRDesign n)
    (θ : Fin 8 → ℝ) (z : Fin n → ℝ) (x : Ω → Fin n → ℝ)
    (sm sa : Ω → ℝ) (um ua : Fin n → Ω → ℝ)
    (ht : ∀ i, 0 < d.time i) (hz : ∀ i, 0 < hazard d θ z i)
    (hx : Measurable x) (hx₂ : ∀ i, MemLp (fun ω => x ω i) 2 P)
    (hmean : ∀ ω i, 0 ≤ countMean d θ (x ω) i)
    (hsuma : IsSUMA P x z sm sa um ua)
    (hI : (information d θ z).det ≠ 0)
    (hkernel : Measurable (fun ω => countLaw d θ (x ω))) :
    let μ := countMean d θ z
    let Q := logRateDerivatives d θ z
    let I := information d θ z
    let G := doseSensitivity d θ
    let M := Q * G
    let V := covMatrix P (fun i ω => x ω i)
    let N := mixtureLaw P d θ x
    (∀ (v : Fin n → ℝ), (∀ i, 0 ≤ countMean d θ v i) → ∀ y : Fin n → ℕ,
      (countLaw d θ v).real {y} = likelihood d θ v y ∧
      survivalLikelihood d θ v y =
        (∏ i, (y i).factorial / d.time i ^ y i) * likelihood d θ v y) ∧
    I = Q * Matrix.diagonal μ * Qᵀ ∧
    covMatrix N (fun j y => score d θ z (fun i => (y i : ℝ)) j) =
      I + (θ 4 ^ 2) • (M * V * Mᵀ) ∧
    covMatrix N (fun j y => linearizedEstimate d θ z (fun i => (y i : ℝ)) j) =
      I⁻¹ + (θ 4 ^ 2) • (I⁻¹ * M * V * Mᵀ * I⁻¹) ∧
    (∀ fit : (Fin n → ℝ) → (Fin 8 → ℝ), fit μ = θ →
      DifferentiableAt ℝ fit μ →
      (∀ᶠ y in 𝓝 μ, score d (fit y) z y = 0) →
      (fun y => fit y - θ - I⁻¹.mulVec (score d θ z y)) =o[𝓝 μ] (fun y => y - μ)) ∧
    (∀ i, deriv (fun u => countMean d θ (Function.update z i u) i) (z i) =
      θ 4 * G i i) ∧
    ((∀ i, θ 5 * d.modifier 0 i + θ 6 * d.modifier 1 i = 0) →
      G = Matrix.diagonal (fun i => d.time i * backgroundRate d θ i))

/-- **Efficient computation of the transformed dose covariance.** For $p \ge 1$, a $p \times n$
matrix $A$ and an $n \times k$ matrix $R$ of $k \ge 2$ dose replicates (columns are samples), the
unbiased sample covariance of the transformed replicates $A R$ is
$A \widehat{\operatorname{Cov}}(R) A^{\mathsf T}$.
Counted in unit-cost real operations over dense loops, transforming first and then taking the
covariance takes $\Theta(p n k + p^2 k)$ work, against $\Theta(n^2 k + p^2 n^2)$ for taking the dose
covariance first and contracting it directly, as all three dimensions grow.

Source: Z. Zhang et al., "Correction of confidence intervals in excess relative risk
models using Monte Carlo dosimetry systems with shared errors", PLoS ONE 12(4) (2017),
e0174641, Data and methods, the efficient calculation of the correction term,
https://doi.org/10.1371/journal.pone.0174641. -/
theorem_wanted suma_covariance_computation (n : ℕ) :
    (∀ (p k : ℕ), 0 < p → 2 ≤ k →
      ∀ (A : Matrix (Fin p) (Fin n) ℝ) (R : Matrix (Fin n) (Fin k) ℝ),
        MathlibExt.Probability.Statistics.PCA.sampleCov (A * R)ᵀ =
          A * MathlibExt.Probability.Statistics.PCA.sampleCov Rᵀ * Aᵀ) ∧
    (Asymptotics.IsTheta (atTop : Filter (ℕ × ℕ × ℕ))
      (fun s => (efficientWork s.1 s.2.1 s.2.2 : ℝ))
      (fun s => ((s.1 * s.2.1 * s.2.2 + s.1 ^ 2 * s.2.2 : ℕ) : ℝ))) ∧
    (Asymptotics.IsTheta (atTop : Filter (ℕ × ℕ × ℕ))
      (fun s => (directWork s.1 s.2.1 s.2.2 : ℝ))
      (fun s => ((s.2.1 ^ 2 * s.2.2 + s.1 ^ 2 * s.2.1 ^ 2 : ℕ) : ℝ)))

end WantedExt.Biology.PoissonExcessRelativeRiskWanted
