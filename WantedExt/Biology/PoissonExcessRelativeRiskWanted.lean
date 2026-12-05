/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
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
open scoped BigOperators Topology

/-- Fixed person-year design: follow-up times, three background covariates, two effect
modifiers, and the known second exposure. -/
structure ERRDesign (n : ℕ) where
  time : Fin n → ℝ
  background : Fin 3 → Fin n → ℝ
  modifier : Fin 2 → Fin n → ℝ
  knownDose : Fin n → ℝ

/-- Background hazard, with parameter order `(a₀,a₁,a₂,a₃,b₁,a₄,a₅,b₂)`. -/
noncomputable def backgroundRate {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (i : Fin n) : ℝ :=
  Real.exp (θ 0 + θ 1 * d.background 0 i + θ 2 * d.background 1 i +
    θ 3 * d.background 2 i)

/-- Multiplicative effect modifier for the uncertain first dose. -/
noncomputable def effectModifier {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (i : Fin n) : ℝ :=
  Real.exp (θ 5 * d.modifier 0 i + θ 6 * d.modifier 1 i)

/-- Excess relative risk hazard at first-exposure vector `x`; it represents a hazard only
where the bracket is nonnegative. -/
noncomputable def hazard {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  backgroundRate d θ i * (1 + θ 4 * x i * effectModifier d θ i + θ 7 * d.knownDose i)

/-- The Poisson mean for a person-year. -/
noncomputable def countMean {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => d.time i * hazard d θ x i

/-- Independent Poisson event counts conditional on a fixed dose vector.
`Real.toNNReal` is harmless under the stated nonnegative-mean hypothesis. -/
noncomputable def countLaw {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (x : Fin n → ℝ) : Measure (Fin n → ℕ) :=
  Measure.pi fun i => poissonMeasure (Real.toNNReal (countMean d θ x i))

/-- Product Poisson likelihood, using the prerequisite likelihood family. -/
noncomputable def likelihood {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (x : Fin n → ℝ) (y : Fin n → ℕ) : ℝ :=
  ∏ i, poissonLik (fun _ => countMean d θ x i) (y i) 0

/-- Piecewise-exponential survival likelihood, omitting factors independent of the
parameters (event counts are held fixed). -/
noncomputable def survivalLikelihood {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (x : Fin n → ℝ) (y : Fin n → ℕ) : ℝ :=
  ∏ i, hazard d θ x i ^ y i * Real.exp (-countMean d θ x i)

/-- Shared/unshared multiplicative/additive dose errors and their means. The explicit
Berkson condition is retained: marginal error means alone do not imply it without a
condition on the dependence of the multiplicative errors. `P` is the dose-error law
conditional on the fixed Monte Carlo mean vector `z`. -/
def IsSUMA {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (x : Ω → Fin n → ℝ) (z : Fin n → ℝ) (sm sa : Ω → ℝ)
    (um ua : Fin n → Ω → ℝ) : Prop :=
  Integrable sm P ∧ Integrable sa P ∧
  (∀ i, Integrable (um i) P ∧ Integrable (ua i) P) ∧
  (∫ ω, sm ω ∂P) = 1 ∧ (∫ ω, sa ω ∂P) = 0 ∧
  (∀ i, (∫ ω, um i ω ∂P) = 1 ∧ (∫ ω, ua i ω ∂P) = 0) ∧
  (∀ᵐ ω ∂P, ∀ i, x ω i = sm ω * um i ω * z i + sa ω + ua i ω) ∧
  (∀ i, (∫ ω, x ω i ∂P) = z i)

/-- Event-count law averaged over dose errors, with `z` fixed. Independence is conditional
on the doses, so shared dose errors can induce dependence between the counts. -/
noncomputable def mixtureLaw {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (d : ERRDesign n) (θ : Fin 8 → ℝ) (x : Ω → Fin n → ℝ) :
    Measure (Fin n → ℕ) :=
  P.bind fun ω => countLaw d θ (x ω)

/-- Columns of `Q` are derivatives of log-rate at the mean-dose vector. -/
noncomputable def logRateDerivatives {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (z : Fin n → ℝ) : Matrix (Fin 8) (Fin n) ℝ :=
  fun j i => deriv (fun (s : ℝ) => Real.log (hazard d (θ + s • Pi.single j 1) z i)) 0

/-- Poisson score at the mean-dose fit, extended to real counts for Taylor expansion. -/
noncomputable def score {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (z y : Fin n → ℝ) : Fin 8 → ℝ :=
  (logRateDerivatives d θ z).mulVec (y - countMean d θ z)

/-- Directional Fisher information along `θ + s v`, reusing scalar `fisherInformation`. -/
noncomputable def directionalInformation {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (z : Fin n → ℝ) (v : Fin 8 → ℝ) : ℝ :=
  MathlibExt.Probability.Statistics.FisherInformation.fisherInformation Measure.count
    (fun (s : ℝ) y => likelihood d (θ + s • v) z y) 0

/-- Multivariate Fisher information obtained by polarizing the directional information.
Thus this is the information of the fitted Poisson model, not an assumed score covariance. -/
noncomputable def information {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (z : Fin n → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  fun j l => (directionalInformation d θ z (Pi.single j 1 + Pi.single l 1) -
    directionalInformation d θ z (Pi.single j 1 - Pi.single l 1)) / 4

/-- Corrected diagonal dose sensitivity without the coefficient `b₁`. -/
noncomputable def doseSensitivity {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => d.time i * backgroundRate d θ i * effectModifier d θ i

/-- Covariance matrix, formed from Mathlib's scalar covariance. -/
noncomputable def covarianceMatrix {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => covariance (fun ω => x ω i) (fun ω => x ω j) P

/-- The first-order estimator in the frozen-information score expansion. -/
noncomputable def linearizedEstimate {n : ℕ} (d : ERRDesign n) (θ : Fin 8 → ℝ)
    (z y : Fin n → ℝ) : Fin 8 → ℝ :=
  θ + (information d θ z)⁻¹.mulVec (score d θ z y)

/-- Arithmetic work of dense `p × n` by `n × k` multiplication using a zero-initialized
accumulator: one multiplication and one addition per summand. -/
def productWork (p n k : ℕ) : ℕ :=
  ∑ _r : Fin p, ∑ _c : Fin k, ∑ _i : Fin n, 2

/-- Arithmetic work for covariance of `k` samples with `p` coordinates: sum and divide
for each mean, center each entry, form each centered dot product, then scale each entry.
The reciprocal of `k - 1` is computed once. -/
def covarianceWork (p k : ℕ) : ℕ :=
  2 + (∑ _r : Fin p, k + 1 + k) +
    ∑ _r : Fin p, ∑ _s : Fin p, 2 * k + 1

/-- Work of first transforming replicates, then taking their covariance. -/
def efficientWork (p n k : ℕ) : ℕ :=
  productWork p n k + covarianceWork p k

/-- Work of taking the dose covariance, then evaluating every entry of the double
contraction directly: two multiplications and an addition for each pair of dose indices.
This is the source's unoptimized `p² n²` contraction, with no intermediate matrix product. -/
def directWork (p n k : ℕ) : ℕ :=
  covarianceWork n k +
    ∑ _r : Fin p, ∑ _s : Fin p, ∑ _i : Fin n, ∑ _j : Fin n, 3

/-- **SUMA-corrected variance for the Poisson excess relative risk model.**
For positive follow-up times and fitted rates, square-integrable doses with the SUMA
and Berkson relations, and nonsingular fitted Fisher information, conditional independent
Poisson counts have score covariance `I + b₁² M Cov(X₁ | Z₁) Mᵀ`, with `M = Q G`.
The covariance of the first-order estimator is
`I⁻¹ + b₁² I⁻¹ M Cov(X₁ | Z₁) Mᵀ I⁻¹`.

The source's approximation is interpreted as a Taylor expansion: any differentiable local
score-solving fit through the mean counts has remainder `o(‖y - μ‖)` after subtracting
`I⁻¹ S`. The variance formula is exact for that linearization; no exact covariance identity
for the nonlinear fit is asserted. Differentiability, finite second moments, measurability,
and nonsingularity make the source's first-order calculation well-defined.

The corrected `G` includes `exp(a₄ A₁ + a₅ A₂)`, since the derivative of the count mean
with respect to the first dose is `b₁ Gᵢᵢ`. The printed background-only `G` is recovered
when every modifier exponent is zero. The conditional law is `P`, with `z` fixed.
Poisson and piecewise-exponential survival likelihoods differ by a factor independent of
`θ`. The generic Monte Carlo covariance identity uses the repository's unbiased sample
covariance (rows are samples), hence the transposes and `2 ≤ k`. The work bounds count
unit-cost real arithmetic in the dense loops specified above, allowing all three
positive dimensions to grow; in this ERR instance `p = 8`.

Source: Z. Zhang et al., "Correction of confidence intervals in excess relative risk
models using Monte Carlo dosimetry systems with shared errors", PLoS ONE 12(4) (2017),
e0174641, Data and methods, Eq. (1), SUMA model, Eqs. (2)–(4), and efficient calculation,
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
    let V := covarianceMatrix P x
    let N := mixtureLaw P d θ x
    (∀ (v : Fin n → ℝ), (∀ i, 0 ≤ countMean d θ v i) → ∀ y : Fin n → ℕ,
      (countLaw d θ v).real {y} = likelihood d θ v y ∧
      survivalLikelihood d θ v y =
        (∏ i, (y i).factorial / d.time i ^ y i) * likelihood d θ v y) ∧
    I = Q * Matrix.diagonal μ * Qᵀ ∧
    covarianceMatrix N (fun y => score d θ z (fun i => (y i : ℝ))) =
      I + (θ 4 ^ 2) • (M * V * Mᵀ) ∧
    covarianceMatrix N (fun y => linearizedEstimate d θ z (fun i => (y i : ℝ))) =
      I⁻¹ + (θ 4 ^ 2) • (I⁻¹ * M * V * Mᵀ * I⁻¹) ∧
    (∀ fit : (Fin n → ℝ) → (Fin 8 → ℝ), fit μ = θ →
      DifferentiableAt ℝ fit μ →
      (∀ᶠ y in 𝓝 μ, score d (fit y) z y = 0) →
      (fun y => fit y - θ - I⁻¹.mulVec (score d θ z y)) =o[𝓝 μ] (fun y => y - μ)) ∧
    (∀ i, deriv (fun u => countMean d θ (Function.update z i u) i) (z i) =
      θ 4 * G i i) ∧
    ((∀ i, θ 5 * d.modifier 0 i + θ 6 * d.modifier 1 i = 0) →
      G = Matrix.diagonal (fun i => d.time i * backgroundRate d θ i)) ∧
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
