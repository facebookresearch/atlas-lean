/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.Order.Star.Real
import MathlibExt.LinearAlgebra.Matrix.QuadraticFormHyperplane
public import MathlibExt.Probability.Statistics.ScalarGLS
public import MathlibExt.Probability.Statistics.CovarianceMatrix

/-!
# Multi-trait analysis of GWAS (MTAG)

For one SNP and a target trait `t`, MTAG fits the observed marginal effects against the
projection of the true effect vector on the target. `Ω` is the genetic covariance shared by
the SNPs in the homogeneous model; `Σ` is the sampling-error covariance of this SNP and need
not be diagonal. Standardization concerns the underlying genotypes and phenotypes, not the
scale of the entries of `Ω` or `Σ`.

The exact identities use the population matrices. Unbiasedness here is a statement about the
mean over random effects and sampling error, **not** conditional on all realized SNP effects.
Minimum MSE is among linear weights with unit response to the projection column, not among
arbitrary (possibly shrunken) predictors. Estimation of the sampling covariance from univariate
and bivariate LD-score intercepts is an input, not an assumption that the studies are disjoint.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.ScalarGLS

namespace Domains.Biology.StatisticalGenetics.MTAG

variable {ι : Type*}

/-- For genetic covariance `Ω` and target trait `t`, the loading of trait `i` is `Ωᵢₜ / Ωₜₜ`.
Division at zero is totalized to zero; the projection interpretation requires `Ωₜₜ ≠ 0`.
Sources: Turley et al., Nature Genetics 50 (2018), doi:10.1038/s41588-017-0009-4, Online Methods,
“Theory”, equation (1). -/
noncomputable def loading (Ω : Matrix ι ι ℝ) (t : ι) : ι → ℝ := fun i => Ω i t / Ω t t

/-- For real genetic and error covariance matrices `Ω, Σ` and target `t`, the moment-residual
covariance matrix is `Ω - ωₜ ωₜᵀ / Ωₜₜ + Σ`, with `ωₜ` the `t`-th column. The correction is
zero at a zero denominator. The probabilistic identity is proved in `covariance_residual`.
Sources: Turley et al., Nature Genetics 50 (2018), doi:10.1038/s41588-017-0009-4, Online Methods,
“Theory”, efficient weight following (2). -/
noncomputable def residualCov (Ω E : Matrix ι ι ℝ) (t : ι) : Matrix ι ι ℝ :=
  of fun i j => Ω i j - Ω i t * Ω j t / Ω t t + E i j

/-- For observations `y` on a finite trait set, genetic covariance `Ω`, error covariance `Σ`,
and target `t`, the MTAG estimate is `wᵀy` with `a = ωₜ / Ωₜₜ`, `V = Ω - ωₜωₜᵀ / Ωₜₜ + Σ`,
and `w = V⁻¹ a / (aᵀ V⁻¹ a)`. Zero denominators and singular matrix inverses are totalized
as zero. The efficient GMM interpretation uses `Ωₜₜ ≠ 0` and positive definite `V`.
Sources: Turley et al., Nature Genetics 50 (2018), doi:10.1038/s41588-017-0009-4, Results,
“MTAG Framework”, equation (1). -/
noncomputable def estimator [Fintype ι] [DecidableEq ι] (Ω E : Matrix ι ι ℝ) (t : ι)
    (y : ι → ℝ) : ℝ := weights (residualCov Ω E t) (loading Ω t) ⬝ᵥ y

/-- For `m` SNPs, with observed effects `yⱼ` and sampling-error covariances `Σⱼ`, the moment
estimate of the genetic covariance has entry `∑ⱼ (yⱼᵢ yⱼₖ - Σⱼᵢₖ) / m`. It returns zero for an
empty sample by total division; its statistical use requires at least one SNP.
Sources: Turley et al., Nature Genetics 50 (2018), doi:10.1038/s41588-017-0009-4, Online Methods,
“Theory”, sample-mean estimator of Ω. -/
noncomputable def geneticCovEstimate {m : ℕ} (y : Fin m → ι → ℝ) (E : Fin m → Matrix ι ι ℝ) :
    Matrix ι ι ℝ := of fun i k => (∑ j, (y j i * y j k - E j i k)) / m

private theorem loading_ne_zero {Ω : Matrix ι ι ℝ} {t : ι} (ht : Ω t t ≠ 0) :
    loading Ω t ≠ 0 := by
  intro h
  simpa [loading, ht] using congrFun h t

section Finite

variable [Fintype ι] [DecidableEq ι] {Ω E : Matrix ι ι ℝ} {t : ι}

/-- With positive definite residual covariance `V`, the MTAG estimator for finite observations
`y` and target `t` is `aᵀ V⁻¹ y / (aᵀ V⁻¹ a)`, where `a = ωₜ / Ωₜₜ`. Both expressions are zero
when `Ωₜₜ = 0`, by total division.
Sources: Turley et al., Nature Genetics 50 (2018), doi:10.1038/s41588-017-0009-4, Results,
“MTAG Framework”, equation (1); the zero-denominator convention is not a statistical claim. -/
theorem estimator_eq_quotient (hV : (residualCov Ω E t).PosDef) (y : ι → ℝ) :
    let a := loading Ω t
    let W := (residualCov Ω E t)⁻¹
    estimator Ω E t y = (a ⬝ᵥ W *ᵥ y) / (a ⬝ᵥ W *ᵥ a) := weights_dot hV _ _

/-- For a finite trait set, `Ωₜₜ ≠ 0`, positive definite residual covariance `V`, and observations
`y`, MTAG uniquely minimizes `Q(b) = (y-ba)ᵀ V⁻¹ (y-ba)`, where `a = ωₜ / Ωₜₜ`:
`Q(b) ≤ Q(MTAG)` holds exactly when `b = MTAG`.
Sources: Turley et al., Nature Genetics 50 (2018), doi:10.1038/s41588-017-0009-4, Online Methods,
“Theory”, equation (2) and its solution. -/
theorem objective_le_iff (ht : Ω t t ≠ 0) (hV : (residualCov Ω E t).PosDef) (y : ι → ℝ) (b : ℝ) :
    let a := loading Ω t
    let W := (residualCov Ω E t)⁻¹
    let Q := fun s : ℝ => (y - s • a) ⬝ᵥ W *ᵥ (y - s • a)
    Q b ≤ Q (estimator Ω E t y) ↔ b = estimator Ω E t y := by
  dsimp only
  have hgap := objective_gap hV (loading_ne_zero ht) y b
  have hp := (hV.quadForm_min_on_dotProduct_eq (loading_ne_zero ht) 1).1
  constructor
  · intro h
    by_contra hn
    have hpos := mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
    exact (not_lt_of_ge (sub_nonpos.mpr h)) (hgap.symm ▸ hpos)
  · rintro rfl
    exact le_rfl

/-- If all observed GWAS measure the same trait, so all entries of the finite genetic covariance
matrix are a common nonzero `g`, then for positive definite sampling covariance `Σ`, MTAG is
`1ᵀ Σ⁻¹ y / (1ᵀ Σ⁻¹ 1)` for every target `t` and every observation `y`.
Sources: Turley et al., Nature Genetics 50 (2018), doi:10.1038/s41588-017-0009-4, Online Methods,
“Special Cases”, perfect genetic correlation and equal heritabilities. -/
theorem estimator_sameTrait {g : ℝ} (hg : g ≠ 0) (hE : E.PosDef) (t : ι) (y : ι → ℝ) :
    estimator (of fun _ _ : ι => g) E t y =
      ((1 : ι → ℝ) ⬝ᵥ E⁻¹ *ᵥ y) / ((1 : ι → ℝ) ⬝ᵥ E⁻¹ *ᵥ 1) := by
  have ha : loading (of fun _ _ : ι => g) t = 1 := by ext; simp [loading, hg]
  have hv : residualCov (of fun _ _ : ι => g) E t = E := by ext; simp [residualCov, hg]
  rw [estimator, ha, hv, weights_dot hE]

/-- For one common nonzero genetic variance `g`, a finite set of same-trait observations `y`, and
strictly positive diagonal sampling variances `vᵢ`, MTAG gives `∑ᵢ yᵢ/vᵢ / ∑ᵢ 1/vᵢ`.
Sources: Turley et al., Nature Genetics 50 (2018), doi:10.1038/s41588-017-0009-4, Results,
“MTAG Framework”, inverse-variance-weighted meta-analysis special case. -/
theorem estimator_sameTrait_diagonal {g : ℝ} (hg : g ≠ 0) (v : ι → ℝ) (hv : ∀ i, 0 < v i)
    (t : ι) (y : ι → ℝ) :
    estimator (of fun _ _ : ι => g) (diagonal v) t y = (∑ i, (v i)⁻¹ * y i) / ∑ i, (v i)⁻¹ := by
  have hE := Matrix.posDef_diagonal_iff.mpr hv
  have hu := Matrix.isUnit_diagonal.mp hE.isUnit
  have hi (i : ι) : (Ring.inverse v) i = (v i)⁻¹ := by
    have h := congrFun (Ring.inverse_mul_cancel v hu) i
    rw [← one_div, eq_div_iff (hv i).ne']
    exact h
  rw [estimator_sameTrait hg hE, inv_diagonal]
  simp [one_dotProduct, mulVec_diagonal, hi]

/-- For finite traits, diagonal genetic and sampling covariances with diagonals `p` and `s`,
nonzero target genetic variance `pₜ`, and positive definite residual covariance, the MTAG estimate
is the observed effect `yₜ` itself.
Sources: Turley et al., Nature Genetics 50 (2018), doi:10.1038/s41588-017-0009-4, Results,
“MTAG Framework”, uncorrelated traits with no sample overlap. -/
theorem estimator_diagonal (p s y : ι → ℝ) (t : ι) (ht : p t ≠ 0)
    (hV : (residualCov (diagonal p) (diagonal s) t).PosDef) :
    estimator (diagonal p) (diagonal s) t y = y t := by
  have ha : loading (diagonal p) t = Pi.single t 1 := by
    ext i
    by_cases h : i = t <;> simp [loading, h, ht]
  let d := fun i => residualCov (diagonal p) (diagonal s) t i i
  have hd : residualCov (diagonal p) (diagonal s) t = diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [d]
    · by_cases hit : i = t
      · subst i
        simp [residualCov, diagonal_apply, hij, Ne.symm hij]
      · simp [residualCov, diagonal_apply, hij, hit]
  have hpos := (hV.quadForm_min_on_dotProduct_eq (loading_ne_zero (by simpa using ht :
    diagonal p t t ≠ 0)) 1).1
  rw [estimator, weights_dot hV, ha, hd, inv_diagonal]
  rw [ha, hd, inv_diagonal] at hpos
  simp only [single_one_dotProduct, mulVec_diagonal, Pi.single_eq_same, mul_one]
    at hpos ⊢
  exact (div_eq_iff hpos.ne').mpr (mul_comm _ _)

end Finite

section Moments

open MathlibExt.Probability.Finance.PortfolioVariance

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}
variable {Ω E : Matrix ι ι ℝ} {β ε : ι → S → ℝ} {t : ι}

/-- The second-moment assumptions for one SNP under a measure `μ`: each true effect `βᵢ` and
error `εᵢ` is square integrable, their respective covariance matrices are `Ω` and `Σ`, and every
true effect is uncorrelated with every error. This does not impose zero means or conditional laws.
Sources: Turley et al., Nature Genetics 50 (2018), doi:10.1038/s41588-017-0009-4, Online Methods,
“Theory”, random effects and estimation error. -/
structure CovarianceModel (μ : Measure S) (Ω E : Matrix ι ι ℝ) (β ε : ι → S → ℝ) : Prop where
  /-- Each true effect is square integrable under `μ`.
Sources: Turley et al., doi:10.1038/s41588-017-0009-4, Online Methods, “Theory”. -/
  effectL2 : ∀ i, MemLp (β i) 2 μ
  /-- Each estimation error is square integrable under `μ`.
Sources: Turley et al., doi:10.1038/s41588-017-0009-4, Online Methods, “Theory”. -/
  errorL2 : ∀ i, MemLp (ε i) 2 μ
  /-- `Ωᵢⱼ` is the covariance of the true effects on traits `i` and `j` under `μ`.
Sources: Turley et al., doi:10.1038/s41588-017-0009-4, Online Methods, “Theory”. -/
  effectCov : ∀ i j, cov[β i, β j; μ] = Ω i j
  /-- `Σᵢⱼ` is the covariance of the GWAS estimation errors for traits `i` and `j` under `μ`.
Sources: Turley et al., doi:10.1038/s41588-017-0009-4, Online Methods, “Theory”. -/
  errorCov : ∀ i j, cov[ε i, ε j; μ] = E i j
  /-- Each true effect has zero covariance with each estimation error under `μ`.
Sources: Turley et al., doi:10.1038/s41588-017-0009-4, Online Methods, “Theory”. -/
  cross : ∀ i j, cov[β i, ε j; μ] = 0

/-- For genetic covariance `Ω`, target `t`, true effects `β` and errors `ε`, the moment residual
on trait `i` is the random variable `βᵢ + εᵢ - (Ωᵢₜ / Ωₜₜ) βₜ`, with division by zero set to zero.
Sources: Turley et al., Nature Genetics 50 (2018), doi:10.1038/s41588-017-0009-4, Online Methods,
“Theory”, equation (1). -/
noncomputable def momentResidual (Ω : Matrix ι ι ℝ) (t : ι) (β ε : ι → S → ℝ) (i : ι) : S → ℝ :=
  (β i + ε i) - loading Ω t i • β t

/-- For integrable, centered true effects `βᵢ` and errors `εᵢ`, each MTAG moment residual has
integral zero under `μ`, for any genetic covariance input and any target (including zero loading).
Sources: Turley et al., Nature Genetics 50 (2018), doi:10.1038/s41588-017-0009-4, Online Methods,
“Theory”, equation (1). -/
theorem integral_residual (Ω : Matrix ι ι ℝ) (t i : ι) (hβ : ∀ j, Integrable (β j) μ)
    (hε : Integrable (ε i) μ) (mβ : ∀ j, ∫ s, β j s ∂μ = 0) (mε : ∫ s, ε i s ∂μ = 0) :
    ∫ s, momentResidual Ω t β ε i s ∂μ = 0 := by
  change (∫ s, (β i s + ε i s) - loading Ω t i * β t s ∂μ) = 0
  have hi : Integrable (fun s => β i s + ε i s) μ := (hβ i).add hε
  rw [integral_sub hi ((hβ t).const_mul (loading Ω t i)), integral_add (hβ i) hε,
    integral_const_mul, mβ, mβ, mε]
  ring

variable [IsProbabilityMeasure μ]

/-- For a probability law, let the true effects and errors be centered, square integrable,
uncorrelated with each other, and have covariance matrices `Ω` and `Σ`. The expected product of
GWAS estimates `i,j` is `Ωᵢⱼ + Σᵢⱼ`: subtracting `Σᵢⱼ` yields the genetic covariance entry.
Sources: Turley et al., doi:10.1038/s41588-017-0009-4, Online Methods, “Theory”, moment used to
estimate Ω. -/
theorem observed_crossMoment (H : CovarianceModel μ Ω E β ε) (mβ : ∀ i, ∫ s, β i s ∂μ = 0)
    (mε : ∀ i, ∫ s, ε i s ∂μ = 0) (i j : ι) :
    (∫ s, (β i s + ε i s) * (β j s + ε j s) ∂μ) = Ω i j + E i j := by
  let Y := fun k => β k + ε k
  have hY (k) : MemLp (Y k) 2 μ := (H.effectL2 k).add (H.errorL2 k)
  have mY (k) : ∫ s, Y k s ∂μ = 0 := by
    change (∫ s, β k s + ε k s ∂μ) = 0
    rw [integral_add ((H.effectL2 k).integrable (by norm_num))
      ((H.errorL2 k).integrable (by norm_num)), mβ, mε, add_zero]
  have hm := covariance_eq_sub (hY i) (hY j)
  simp only [mY, mul_zero, sub_zero] at hm
  change (∫ s, (Y i * Y j) s ∂μ) = _
  rw [← hm, covariance_add_left (H.effectL2 i) (H.errorL2 i) (hY j),
    covariance_add_right (H.effectL2 i) (H.effectL2 j) (H.errorL2 j),
    covariance_add_right (H.errorL2 i) (H.effectL2 j) (H.errorL2 j), covariance_comm (ε i) (β j),
    H.effectCov, H.errorCov, H.cross, H.cross, add_zero, zero_add]

omit [IsProbabilityMeasure μ] in
private theorem residualL2 (H : CovarianceModel μ Ω E β ε) (t i : ι) :
    MemLp (momentResidual Ω t β ε i) 2 μ :=
  ((H.effectL2 i).add (H.errorL2 i)).sub ((H.effectL2 t).const_mul _)

/-- For square-integrable true effects and estimation errors on a probability space with
covariance matrices `Ω, Σ`, zero effect/error cross-covariances, and `Ωₜₜ ≠ 0`, every moment
residual is uncorrelated with the target effect. Thus `Ωᵢₜ / Ωₜₜ` is the slope of the best
linear prediction of the observation on the target **with an intercept**, or equivalently the
projection slope after centering both variables.
Sources: Turley et al., Nature Genetics 50 (2018), doi:10.1038/s41588-017-0009-4, Online Methods,
“Theory”, best linear prediction preceding (1); orthogonality is derived here. -/
theorem covariance_residual_target (H : CovarianceModel μ Ω E β ε) (ht : Ω t t ≠ 0) (i : ι) :
    cov[momentResidual Ω t β ε i, β t; μ] = 0 := by
  have hs : MemLp (loading Ω t i • β t) 2 μ := (H.effectL2 t).const_mul _
  rw [momentResidual, covariance_sub_left ((H.effectL2 i).add (H.errorL2 i)) hs (H.effectL2 t),
    covariance_add_left (H.effectL2 i) (H.errorL2 i) (H.effectL2 t), covariance_smul_left,
    covariance_comm (ε i), H.cross, H.effectCov, H.effectCov]
  simp [loading, ht]

/-- Under the square-integrable, uncorrelated effect/error model on a probability space, with
covariances `Ω, Σ` and nonzero target variance `Ωₜₜ`, the covariance of moment residuals `i,j`
is `Ωᵢⱼ - Ωᵢₜ Ωⱼₜ / Ωₜₜ + Σᵢⱼ`. No independence or joint normality is needed.
Sources: Turley et al., Nature Genetics 50 (2018), doi:10.1038/s41588-017-0009-4, Online Methods,
“Theory”, efficient weight following (2). -/
theorem covariance_residual (H : CovarianceModel μ Ω E β ε) (ht : Ω t t ≠ 0) (i j : ι) :
    cov[momentResidual Ω t β ε i, momentResidual Ω t β ε j; μ] = residualCov Ω E t i j := by
  have hrev (k l : ι) : cov[ε k, β l; μ] = 0 := (covariance_comm _ _).trans (H.cross l k)
  have hsym : Ω t j = Ω j t := by rw [← H.effectCov, covariance_comm, H.effectCov]
  have hs (k : ι) : MemLp (loading Ω t k • β t) 2 μ := (H.effectL2 t).const_mul _
  rw [momentResidual, momentResidual, covariance_sub_sub ((H.effectL2 i).add (H.errorL2 i))
    (hs i) ((H.effectL2 j).add (H.errorL2 j)) (hs j),
    covariance_add_left (H.effectL2 i) (H.errorL2 i) ((H.effectL2 j).add (H.errorL2 j)),
    covariance_add_right (H.effectL2 i) (H.effectL2 j) (H.errorL2 j),
    covariance_add_right (H.errorL2 i) (H.effectL2 j) (H.errorL2 j),
    covariance_smul_right, covariance_add_left (H.effectL2 i) (H.errorL2 i) (H.effectL2 t),
    covariance_smul_left, covariance_add_right (H.effectL2 t) (H.effectL2 j) (H.errorL2 j),
    covariance_smul_left, covariance_smul_right]
  simp only [H.effectCov, H.errorCov, H.cross, hrev, hsym, loading, residualCov, of_apply]
  field_simp [ht]
  ring

variable [Fintype ι]

/-- For finite traits, weights `c`, true effects `β`, estimation errors `ε` and target `t`, the
linear prediction error is `cᵀ(β+ε) - βₜ` at each outcome.
Sources: Turley et al., Nature Genetics 50 (2018), doi:10.1038/s41588-017-0009-4, Online Methods,
“MTAG’s Genome-Wide Mean Squared Error”; written here for arbitrary linear weights. -/
noncomputable def linearError (t : ι) (c : ι → ℝ) (β ε : ι → S → ℝ) (s : S) : ℝ :=
  (c ⬝ᵥ (fun i => β i s + ε i s)) - β t s

omit [IsProbabilityMeasure μ] in
/-- Under a measure `μ`, for any finite set of integrable true effects `βᵢ` and errors `εᵢ`,
all with mean zero, the error of any fixed linear weights `c` for any target `t` has mean zero.
This is marginal unbiasedness, not unbiasedness at each realized vector of effects.
Sources: Turley et al., Nature Genetics 50 (2018), doi:10.1038/s41588-017-0009-4, Online Methods,
“MTAG’s Genome-Wide Mean Squared Error”; linearity is used here for arbitrary weights. -/
theorem mean_error_zero (t : ι) (c : ι → ℝ) (hβ : ∀ i, Integrable (β i) μ)
    (hε : ∀ i, Integrable (ε i) μ) (mβ : ∀ i, ∫ s, β i s ∂μ = 0)
    (mε : ∀ i, ∫ s, ε i s ∂μ = 0) : ∫ s, linearError t c β ε s ∂μ = 0 := by
  have hi (i : ι) : Integrable (fun s => c i * (β i s + ε i s)) μ :=
    ((hβ i).add (hε i)).const_mul _
  unfold linearError dotProduct
  rw [integral_sub (integrable_finsetSum _ fun i _ => hi i) (hβ t),
    integral_finsetSum _ fun i _ => hi i]
  simp [integral_const_mul, integral_add (hβ _) (hε _), mβ, mε]

omit [MeasurableSpace S] in
private theorem linearError_eq {c : ι → ℝ} (hc : c ⬝ᵥ loading Ω t = 1) (s : S) :
    linearError t c β ε s = c ⬝ᵥ fun i => momentResidual Ω t β ε i s := by
  have he : (fun i => momentResidual Ω t β ε i s) =
      (fun i => β i s + ε i s) - β t s • loading Ω t := by
    funext i
    simp [momentResidual, mul_comm]
  rw [he, dotProduct_sub, dotProduct_smul, hc, smul_eq_mul, mul_one, linearError]

private theorem variance_error {c : ι → ℝ} (H : CovarianceModel μ Ω E β ε) (ht : Ω t t ≠ 0)
    (hc : c ⬝ᵥ loading Ω t = 1) :
    Var[linearError t c β ε; μ] = c ⬝ᵥ residualCov Ω E t *ᵥ c := by
  have he := funext (linearError_eq (β := β) (ε := ε) hc)
  have hcov : covMatrix μ (momentResidual Ω t β ε) = residualCov Ω E t :=
    Matrix.ext fun i j => covariance_residual H ht i j
  rw [he, ← hcov]
  exact portfolio_variance_eq_dotProduct_mulVec (residualL2 H t)

private theorem mse_eq_variance (H : CovarianceModel μ Ω E β ε) (t : ι) (c : ι → ℝ)
    (mβ : ∀ i, ∫ s, β i s ∂μ = 0) (mε : ∀ i, ∫ s, ε i s ∂μ = 0) :
    (∫ s, linearError t c β ε s ^ 2 ∂μ) = Var[linearError t c β ε; μ] := by
  have hL : MemLp (linearError t c β ε) 2 μ :=
    (memLp_finsetSum Finset.univ fun i _ => ((H.effectL2 i).add (H.errorL2 i)).const_mul (c i)).sub
      (H.effectL2 t)
  rw [variance_eq_integral hL.aemeasurable, mean_error_zero t c
    (fun i => (H.effectL2 i).integrable (by norm_num))
    (fun i => (H.errorL2 i).integrable (by norm_num)) mβ mε]
  simp

variable [DecidableEq ι]

omit [IsProbabilityMeasure μ] in
/-- For a measure `μ`, each observation is the sum of an integrable centered true effect
and an integrable centered error. For any finite trait set, target `t` and fixed matrix inputs,
the MTAG estimate minus the true effect has expectation zero, averaged over both effects and errors.
Sources: Turley et al., Nature Genetics 50 (2018), doi:10.1038/s41588-017-0009-4, Online Methods,
“MTAG’s Genome-Wide Mean Squared Error”. -/
theorem estimator_unbiased (Ω E : Matrix ι ι ℝ) (t : ι) (hβ : ∀ i, Integrable (β i) μ)
    (hε : ∀ i, Integrable (ε i) μ) (mβ : ∀ i, ∫ s, β i s ∂μ = 0)
    (mε : ∀ i, ∫ s, ε i s ∂μ = 0) :
    (∫ s, estimator Ω E t (fun i => β i s + ε i s) - β t s ∂μ) = 0 :=
  mean_error_zero t _ hβ hε mβ mε

/-- On a probability space with finite traits and square-integrable effects and errors of
covariances `Ω, Σ` and zero effect/error cross-covariances, let `Ωₜₜ ≠ 0` and `V` be the positive
definite residual covariance. The variance of MTAG minus the random target effect is
`(aᵀ V⁻¹ a)⁻¹`, where `a = ωₜ / Ωₜₜ`.
Sources: Turley et al., Nature Genetics 50 (2018), doi:10.1038/s41588-017-0009-4, Online Methods,
“Theory”, sampling variance following (2). -/
theorem variance_estimator_error (H : CovarianceModel μ Ω E β ε) (ht : Ω t t ≠ 0)
    (hV : (residualCov Ω E t).PosDef) :
    Var[fun s => estimator Ω E t (fun i => β i s + ε i s) - β t s; μ] =
      (loading Ω t ⬝ᵥ (residualCov Ω E t)⁻¹ *ᵥ loading Ω t)⁻¹ := by
  let w := weights (residualCov Ω E t) (loading Ω t)
  have hw : w ⬝ᵥ loading Ω t = 1 := weights_dot_design hV (loading_ne_zero ht)
  change Var[linearError t w β ε; μ] = _
  rw [variance_error H ht hw]
  apply sub_eq_zero.mp
  simpa [w] using variance_gap hV (loading_ne_zero ht) hw

/-- On a probability space with finite traits and centered square-integrable effects and errors,
assume genetic covariance `Ω`, error covariance `Σ`, zero cross-covariances, `Ωₜₜ ≠ 0`, and
positive definite `V = Ω - ωₜωₜᵀ / Ωₜₜ + Σ`. For every `c` with `cᵀ a = 1`, where `a = ωₜ/Ωₜₜ`,
the excess MSE over the MTAG MSE is exactly `(c-w)ᵀ V (c-w)` for the MTAG weights `w`.
Sources: Turley et al., Nature Genetics 50 (2018), doi:10.1038/s41588-017-0009-4, Online Methods,
“MTAG’s Genome-Wide Mean Squared Error”; the excess identity is derived here. -/
theorem mse_gap (H : CovarianceModel μ Ω E β ε) (mβ : ∀ i, ∫ s, β i s ∂μ = 0)
    (mε : ∀ i, ∫ s, ε i s ∂μ = 0) (ht : Ω t t ≠ 0) (hV : (residualCov Ω E t).PosDef)
    (c : ι → ℝ) (hc : c ⬝ᵥ loading Ω t = 1) :
    let V := residualCov Ω E t
    let w := weights V (loading Ω t)
    (∫ s, linearError t c β ε s ^ 2 ∂μ) -
        (∫ s, (estimator Ω E t (fun i => β i s + ε i s) - β t s) ^ 2 ∂μ) =
      (c - w) ⬝ᵥ V *ᵥ (c - w) := by
  dsimp only
  let w := weights (residualCov Ω E t) (loading Ω t)
  have hmt : (∫ s, (estimator Ω E t (fun i => β i s + ε i s) - β t s) ^ 2 ∂μ) =
      (loading Ω t ⬝ᵥ (residualCov Ω E t)⁻¹ *ᵥ loading Ω t)⁻¹ :=
    (mse_eq_variance H t w mβ mε).trans (variance_estimator_error H ht hV)
  rw [mse_eq_variance H t c mβ mε, hmt, variance_error H ht hc]
  exact variance_gap hV (loading_ne_zero ht) hc

/-- For a finite trait set on a probability space, suppose the true effects and errors are centered
and square integrable, have covariances `Ω, Σ` and zero effect/error cross-covariances. If
`Ωₜₜ ≠ 0` and the residual covariance is positive definite, a linear estimate calibrated by
`cᵀ a = 1` has MSE no greater than MTAG exactly when `c` equals the MTAG weights.
Sources: Turley et al., doi:10.1038/s41588-017-0009-4, Online Methods, “Theory” and “MTAG’s
Genome-Wide Mean Squared Error”; uniqueness within the calibrated class is derived here. -/
theorem mse_le_estimator_iff (H : CovarianceModel μ Ω E β ε) (mβ : ∀ i, ∫ s, β i s ∂μ = 0)
    (mε : ∀ i, ∫ s, ε i s ∂μ = 0) (ht : Ω t t ≠ 0) (hV : (residualCov Ω E t).PosDef)
    (c : ι → ℝ) (hc : c ⬝ᵥ loading Ω t = 1) :
    (∫ s, linearError t c β ε s ^ 2 ∂μ) ≤
      (∫ s, (estimator Ω E t (fun i => β i s + ε i s) - β t s) ^ 2 ∂μ) ↔
      c = weights (residualCov Ω E t) (loading Ω t) := by
  let w := weights (residualCov Ω E t) (loading Ω t)
  let risk := fun b => ∫ s, linearError t b β ε s ^ 2 ∂μ
  change risk c ≤ risk w ↔ c = w
  constructor
  · intro h
    by_contra hn
    have hp : 0 < (c - w) ⬝ᵥ residualCov Ω E t *ᵥ (c - w) := by
      simpa only [star_trivial] using hV.dotProduct_mulVec_pos (sub_ne_zero.mpr hn)
    have hg : risk c - risk w = (c - w) ⬝ᵥ residualCov Ω E t *ᵥ (c - w) :=
      mse_gap H mβ mε ht hV c hc
    exact (not_lt_of_ge (sub_nonpos.mpr h)) (hg.symm ▸ hp)
  · rintro rfl
    exact le_rfl

/-- For finite traits and centered square-integrable effects and errors on a probability space,
with covariances `Ω, Σ` and zero effect/error cross-covariances, nonzero `Ωₜₜ` and positive
definite residual covariance `V`, MTAG has MSE `(aᵀ V⁻¹ a)⁻¹ ≤ Σₜₜ`, the single-trait error
variance. No strict improvement is asserted.
Sources: Turley et al., Nature Genetics 50 (2018), doi:10.1038/s41588-017-0009-4, Online Methods,
“MTAG’s Genome-Wide Mean Squared Error”. -/
theorem mse_le_singleTrait (H : CovarianceModel μ Ω E β ε) (mβ : ∀ i, ∫ s, β i s ∂μ = 0)
    (mε : ∀ i, ∫ s, ε i s ∂μ = 0) (ht : Ω t t ≠ 0) (hV : (residualCov Ω E t).PosDef) :
    (∫ s, (estimator Ω E t (fun i => β i s + ε i s) - β t s) ^ 2 ∂μ) =
      (loading Ω t ⬝ᵥ (residualCov Ω E t)⁻¹ *ᵥ loading Ω t)⁻¹ ∧
    (loading Ω t ⬝ᵥ (residualCov Ω E t)⁻¹ *ᵥ loading Ω t)⁻¹ ≤ E t t := by
  constructor
  · exact (mse_eq_variance H t _ mβ mε).trans (variance_estimator_error H ht hV)
  · let e : ι → ℝ := Pi.single t 1
    have he : e ⬝ᵥ loading Ω t = 1 := by simp [e, loading, ht]
    have hv : e ⬝ᵥ residualCov Ω E t *ᵥ e = E t t := by
      simp [e, residualCov, ht]
    have hgap := variance_gap hV (loading_ne_zero ht) he
    rw [← hv, ← sub_nonneg, hgap]
    exact hV.posSemidef.dotProduct_mulVec_nonneg _

end Moments

end Domains.Biology.StatisticalGenetics.MTAG
