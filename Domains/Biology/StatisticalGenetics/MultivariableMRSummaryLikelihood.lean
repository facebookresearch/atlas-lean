/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.GaussianGLSLikelihood

/-!
# Multivariable Mendelian randomization from summarized associations

Each independent instrument contributes one multivariate normal observation. Its exposure
means are nuisance parameters, not observed regressors. For a fixed direct-effect vector the
means are linear in these nuisance parameters, so GLS profiles them out. Maximizing the
remaining likelihood in the direct effects is not ordinary regression on the noisy exposures.
For known linkage disequilibrium the observation is instead a single stacked Gaussian.

The causal interpretation assumes a linear structural equation and relevant instruments
independent of confounders, affecting the outcome only through the included risk factors.
-/

@[expose] public section

open Matrix WithLp MetaMathlibExt
open MathlibExt.Probability.Statistics.GeneralizedLeastSquares
open MathlibExt.Probability.Statistics.GeneralizedLeastSquaresBridge

namespace Domains.Biology.StatisticalGenetics.MultivariableMR

/-- Sampling errors of a finite vector of summary associations consist of strictly positive
standard errors and a positive definite correlation matrix with diagonal one. This is the
nonsingular case, in which the model has a Lebesgue density.

Sources: Burgess and Thompson (2015), Methods, equation (1), doi:10.1093/aje/kwu283. -/
structure SamplingErrors (ι : Type*) [Fintype ι] where
  /-- The standard error of each association estimate.

Sources: Burgess and Thompson (2015), equation (1), doi:10.1093/aje/kwu283. -/
  se : ι → ℝ
  /-- Every standard error is strictly positive in the nonsingular model.

Sources: Burgess and Thompson (2015), equation (1), doi:10.1093/aje/kwu283. -/
  se_pos : ∀ i, 0 < se i
  /-- The matrix of pairwise correlations of the association estimates.

Sources: Burgess and Thompson (2015), equation (1), doi:10.1093/aje/kwu283. -/
  corr : Matrix ι ι ℝ
  /-- Every estimate has correlation one with itself.

Sources: Burgess and Thompson (2015), equation (1), doi:10.1093/aje/kwu283. -/
  corr_self : ∀ i, corr i i = 1
  /-- The joint correlation matrix is positive definite in the density model.

Sources: Burgess and Thompson (2015), equation (1), doi:10.1093/aje/kwu283. -/
  corr_posDef : corr.PosDef

/-- For positive standard errors and a positive definite unit-diagonal correlation matrix,
the covariance entry for estimates `a,b` is `ρ[a,b] σ[a] σ[b]`. In particular it is zero for
uncorrelated estimates, as when they are obtained from independent samples.

Sources: Burgess and Thompson (2015), Methods, equation (1), doi:10.1093/aje/kwu283. -/
def SamplingErrors.covariance {ι : Type*} [Fintype ι] (e : SamplingErrors ι) : Matrix ι ι ℝ :=
  of fun a b => e.se a * e.corr a b * e.se b

/-- With positive standard errors and a positive definite unit-diagonal correlation matrix,
the covariance diagonal consists of the squared standard errors.

Sources: Burgess and Thompson (2015), equation (1), doi:10.1093/aje/kwu283. -/
@[simp] theorem SamplingErrors.covariance_self {ι : Type*} [Fintype ι]
    (e : SamplingErrors ι) (a : ι) : e.covariance a a = e.se a ^ 2 := by
  simp [SamplingErrors.covariance, e.corr_self, sq]

/-- Scaling a positive definite unit-diagonal correlation matrix by the positive sampling
standard errors on both sides gives a positive definite covariance matrix.

Sources: Derived here for Burgess and Thompson (2015), equation (1), doi:10.1093/aje/kwu283. -/
theorem SamplingErrors.covariance_posDef {ι : Type*} [Fintype ι] (e : SamplingErrors ι) :
    e.covariance.PosDef := by
  classical
  let D := diagonal e.se
  have hinj : Function.Injective D.mulVec := by
    intro u v huv
    funext i
    exact mul_left_cancel₀ (e.se_pos i).ne' (by simpa [D, mulVec_diagonal] using congrFun huv i)
  have heq : Dᴴ * e.corr * D = e.covariance := by
    ext i j
    simp [D, SamplingErrors.covariance, conjTranspose_eq_transpose_of_trivial,
      diagonal_mul, mul_diagonal]
  exact heq ▸ e.corr_posDef.conjTranspose_mul_mul_same hinj

/-- For `K` exposures, an instrument with true exposure associations `ξ` has exposure means
`ξ k` (indices `some k`) and outcome mean `∑ k, ξ k * β k` (index `none`) under the linear
valid-instrument model. The `β k` are direct effects, holding the other exposures fixed.

Sources: Burgess and Thompson (2015), Methods, equation (1), doi:10.1093/aje/kwu283. -/
def summaryMean {K : ℕ} (ξ β : Fin K → ℝ) : Option (Fin K) → ℝ
  | some k => ξ k
  | none => ξ ⬝ᵥ β

/-- For `J` independent instruments, `K` exposures, observed association vectors `z j` and
known nonsingular sampling errors `e j`, the likelihood is the product of the normalized
Gaussian densities with means `(ξ[j,·], ξ[j,·]ᵀβ)` and covariance entries `σ[a]ρ[a,b]σ[b]`.
Both the `J × K` latent associations and the `K` direct effects are parameters.

Sources: Burgess and Thompson (2015), Methods, equation (1), doi:10.1093/aje/kwu283. -/
noncomputable def summaryLikelihood {J K : ℕ} (e : Fin J → SamplingErrors (Option (Fin K)))
    (z : Fin J → Option (Fin K) → ℝ) (ξ : Matrix (Fin J) (Fin K) ℝ) (β : Fin K → ℝ) : ℝ :=
  ∏ j, multivariateGaussianPDFReal (toLp 2 (summaryMean (ξ j) β)) (e j).covariance (toLp 2 (z j))

/-- At fixed latent associations `ξ`, the full vectors of means identify the direct effects
if and only if the `J × K` exposure-association matrix has linearly independent columns.

Sources: Derived here from Burgess and Thompson (2015), equation (1), doi:10.1093/aje/kwu283. -/
theorem summaryMean_injective_iff {J K : ℕ} (ξ : Matrix (Fin J) (Fin K) ℝ) :
    Function.Injective (fun β j => summaryMean (ξ j) β) ↔ LinearIndependent ℝ ξ.col := by
  rw [← Matrix.mulVec_injective_iff]
  constructor
  · intro h b c heq
    apply h
    funext j i
    cases i with
    | none => exact congrFun heq j
    | some k => rfl
  · intro h b c heq
    exact h (funext fun j => congrFun (congrFun heq j) none)

/-- For fixed direct effects `β` on `K` exposures the nuisance design has the `K` identity
rows at the exposure coordinates and the row `βᵀ` at the outcome. Applied to one instrument's
latent association vector it gives that instrument's summary mean.

Sources: Burgess and Thompson (2015), equation (1), doi:10.1093/aje/kwu283. -/
def nuisanceDesign {K : ℕ} (β : Fin K → ℝ) : Matrix (Option (Fin K)) (Fin K) ℝ :=
  of fun i => match i with
    | none => β
    | some k => (1 : Matrix (Fin K) (Fin K) ℝ) k

private theorem nuisanceDesign_apply {K : ℕ} (β ξ : Fin K → ℝ) :
    nuisanceDesign β *ᵥ ξ = summaryMean ξ β := by
  funext i
  cases i with
  | none => exact dotProduct_comm _ _
  | some k => exact congrFun (one_mulVec ξ) k

private theorem nuisanceDesign_independent {K : ℕ} (β : Fin K → ℝ) :
    LinearIndependent ℝ (nuisanceDesign β).col := by
  apply Matrix.mulVec_injective_iff.mp
  intro a b heq
  rw [nuisanceDesign_apply, nuisanceDesign_apply] at heq
  exact funext fun k => congrFun heq (some k)

/-- For fixed direct effects `β`, let `A` have an identity row for each exposure and outcome
row `βᵀ`. For each of the `J` independent variants with observed vector `z j` and known positive
definite covariance `Vⱼ` from its sampling errors, the profiled latent associations are the
GLS coefficients `(Aᵀ Vⱼ⁻¹ A)⁻¹ Aᵀ Vⱼ⁻¹ zⱼ`. No rank hypothesis on observed exposures is needed.

Sources: Derived here from Burgess and Thompson (2015), equation (1), doi:10.1093/aje/kwu283. -/
noncomputable def profiledAssociations {J K : ℕ} (e : Fin J → SamplingErrors (Option (Fin K)))
    (z : Fin J → Option (Fin K) → ℝ) (β : Fin K → ℝ) : Matrix (Fin J) (Fin K) ℝ :=
  of fun j => glsEstimator (nuisanceDesign β) (e j).covariance (z j)

private theorem likelihood_lt_profile {J K : ℕ} (e : Fin J → SamplingErrors (Option (Fin K)))
    (z : Fin J → Option (Fin K) → ℝ) (β : Fin K → ℝ) {ξ : Matrix (Fin J) (Fin K) ℝ}
    (hne : ξ ≠ profiledAssociations e z β) :
    summaryLikelihood e z ξ β < summaryLikelihood e z (profiledAssociations e z β) β := by
  let f := profiledAssociations e z β
  let p (j : Fin J) (a : Fin K → ℝ) :=
    multivariateGaussianPDFReal (toLp 2 (summaryMean a β)) (e j).covariance (toLp 2 (z j))
  have hlt (j : Fin J) (hj : ξ j ≠ f j) : p j (ξ j) < p j (f j) := by
    have hfj : f j = glsEstimator (nuisanceDesign β) (e j).covariance (z j) := by
      funext k
      rfl
    have h := gaussianPDF_lt_at_glsEstimator (nuisanceDesign β) (e j).covariance_posDef
      (nuisanceDesign_independent β) 0 (z j) (b := ξ j) (by simpa only [sub_zero, ← hfj] using hj)
    simpa only [p, hfj, sub_zero, zero_add, nuisanceDesign_apply] using h
  have hj : ∃ j, ξ j ≠ f j := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨k, hk⟩ := hj
  exact Finset.prod_lt_prod₀
    (fun j _ => multivariateGaussianPDFReal_pos _ (e j).covariance_posDef _)
    (fun j _ => (eq_or_ne (ξ j) (f j)).elim
      (fun h => (congrArg (p j) h).le) (fun h => (hlt j h).le))
    ⟨k, Finset.mem_univ k, hlt k hk⟩

/-- For independent variants with known positive definite sampling covariances and observed
summaries `z`, a pair `(ξ, β)` is a joint likelihood maximizer exactly when `ξ` is the unique
per-variant GLS fit at `β` and `β` maximizes the resulting profile likelihood. This equivalence
does not assert that a finite maximizer in `β` exists, or replace the latent `ξ` by observations.

Sources: Derived here from Burgess and Thompson (2015), equation (1), doi:10.1093/aje/kwu283. -/
theorem joint_mle_iff_profile {J K : ℕ} (e : Fin J → SamplingErrors (Option (Fin K)))
    (z : Fin J → Option (Fin K) → ℝ) (ξ : Matrix (Fin J) (Fin K) ℝ) (β : Fin K → ℝ) :
    (∀ η b, summaryLikelihood e z η b ≤ summaryLikelihood e z ξ β) ↔
      ξ = profiledAssociations e z β ∧ ∀ b, summaryLikelihood e z (profiledAssociations e z b) b ≤
        summaryLikelihood e z (profiledAssociations e z β) β := by
  constructor
  · intro h
    have heq : ξ = profiledAssociations e z β := by
      by_contra hn
      exact (likelihood_lt_profile e z β hn).not_ge (h _ _)
    exact ⟨heq, fun b => heq ▸ h (profiledAssociations e z b) b⟩
  · rintro ⟨rfl, h⟩ η b
    by_cases heq : η = profiledAssociations e z b
    · simpa only [heq] using h b
    · exact (likelihood_lt_profile e z b heq).le.trans (h b)

/-- For `J` linked instruments and `K` risk factors, a single positive definite sampling
correlation matrix on variant–trait pairs specifies all correlations, with positive standard
errors. The same-trait entries for each pair of variants must equal their known LD correlation.

Sources: Burgess and Thompson (2015), paragraph after equation (1), doi:10.1093/aje/kwu283. -/
structure LinkedErrors (J K : ℕ) where
  /-- The full sampling-error specification on all variant–trait pairs: positive standard
  errors and a positive definite correlation matrix with unit diagonal.

Sources: Burgess and Thompson (2015), paragraph after equation (1), doi:10.1093/aje/kwu283. -/
  toSamplingErrors : SamplingErrors (Fin J × Option (Fin K))
  /-- The known matrix of correlations between variants.

Sources: Burgess and Thompson (2015), Methods, doi:10.1093/aje/kwu283. -/
  ld : Matrix (Fin J) (Fin J) ℝ
  /-- For each trait, between-variant correlations of the association estimates equal LD.

Sources: Burgess and Thompson (2015), paragraph after equation (1), doi:10.1093/aje/kwu283. -/
  sameTrait : ∀ j l t, toSamplingErrors.corr (j, t) (l, t) = ld j l

/-- With linked variants, known `LinkedErrors` and observed summaries `z`, the likelihood is
one normalized `J(K+1)`-variate Gaussian density, not a product. The stacked mean has entries
`ξ[j,k]` and `(ξβ)[j]`; the covariance is the full matrix of scaled sampling correlations.

Sources: Burgess and Thompson (2015), paragraph after equation (1), doi:10.1093/aje/kwu283. -/
noncomputable def linkedLikelihood {J K : ℕ} (e : LinkedErrors J K)
    (z : Fin J × Option (Fin K) → ℝ) (ξ : Matrix (Fin J) (Fin K) ℝ) (β : Fin K → ℝ) : ℝ :=
  multivariateGaussianPDFReal (toLp 2 fun p => summaryMean (ξ p.1) β p.2)
    e.toSamplingErrors.covariance (toLp 2 z)

/-- In the linked model, the covariance of the summaries for the same trait at two variants
is the product of their standard errors times the known correlation between those variants.

Sources: Burgess and Thompson (2015), paragraph after equation (1), doi:10.1093/aje/kwu283. -/
theorem linked_covariance_sameTrait {J K : ℕ} (e : LinkedErrors J K) (j l : Fin J)
    (t : Option (Fin K)) : e.toSamplingErrors.covariance (j, t) (l, t) =
      e.toSamplingErrors.se (j, t) * e.ld j l * e.toSamplingErrors.se (l, t) := by
  simp only [SamplingErrors.covariance, of_apply, e.sameTrait]

/-- With `J` instruments and `K` exposures there are `K(J+1)` free scalar mean parameters:
one latent coefficient per instrument–exposure pair and one direct effect per exposure.

Sources: Burgess and Thompson (2015), Methods, following equation (1), doi:10.1093/aje/kwu283. -/
theorem parameter_count (J K : ℕ) :
    Fintype.card ((Fin J × Fin K) ⊕ Fin K) = K * (J + 1) := by simp; ring

/-- For `J` instruments and `K` fixed latent exposure associations per instrument, this
stacked design has the instrument's association row at its outcome coordinate, and zero
at all exposure coordinates. It multiplies the unknown direct-effect vector.

Sources: Derived here from Burgess and Thompson (2015), equation (1), doi:10.1093/aje/kwu283. -/
def effectDesign {J K : ℕ} (ξ : Matrix (Fin J) (Fin K) ℝ) :
    Matrix (Fin J × Option (Fin K)) (Fin K) ℝ := of fun p =>
  match p.2 with
  | none => ξ p.1
  | some _ => 0

/-- For fixed latent exposure associations, the offset in the stacked mean equals those
associations at each exposure and equals zero at every outcome coordinate.

Sources: Derived here from Burgess and Thompson (2015), equation (1), doi:10.1093/aje/kwu283. -/
def effectOffset {J K : ℕ} (ξ : Matrix (Fin J) (Fin K) ℝ) :
    Fin J × Option (Fin K) → ℝ := fun p => summaryMean (ξ p.1) 0 p.2

private theorem effectDesign_mean {J K : ℕ} (ξ : Matrix (Fin J) (Fin K) ℝ) (b : Fin K → ℝ) :
    effectOffset ξ + effectDesign ξ *ᵥ b = fun p => summaryMean (ξ p.1) b p.2 := by
  funext ⟨j, t⟩
  cases t <;> simp [effectOffset, effectDesign, summaryMean, Matrix.mulVec]

/-- With the true exposure associations `ξ` held fixed, form the stacked design `D` with row
`ξ[j,·]` at outcome `j` and zero at exposure coordinates. The offset `c` is the vector of fixed
exposure associations with zeros at the outcomes. For a known positive definite stacked
covariance `V` and observations `z`, the conditional GLS fit is `(DᵀV⁻¹D)⁻¹DᵀV⁻¹(z-c)`.
The uniqueness result requires independent columns of `ξ`; the inverse is totalized otherwise.

Sources: Derived here from Burgess and Thompson (2015), equation (1), doi:10.1093/aje/kwu283. -/
noncomputable def fixedAssociationsFit {J K : ℕ} (e : LinkedErrors J K)
    (z : Fin J × Option (Fin K) → ℝ) (ξ : Matrix (Fin J) (Fin K) ℝ) : Fin K → ℝ :=
  glsEstimator (effectDesign ξ) e.toSamplingErrors.covariance (z - effectOffset ξ)

/-- For fixed true exposure associations with linearly independent columns, known nonsingular
stacked sampling errors and observations `z`, every direct-effect vector distinct from the
conditional GLS fit gives a strictly smaller stacked Gaussian likelihood. This optimizes in
`β` at fixed `ξ`, not jointly over the latent associations and the effects.

Sources: Derived here from Burgess and Thompson (2015), equation (1), doi:10.1093/aje/kwu283. -/
theorem linkedLikelihood_lt_fixedAssociationsFit {J K : ℕ} (e : LinkedErrors J K)
    (z : Fin J × Option (Fin K) → ℝ) (ξ : Matrix (Fin J) (Fin K) ℝ)
    (hξ : LinearIndependent ℝ ξ.col) {β : Fin K → ℝ} (hβ : β ≠ fixedAssociationsFit e z ξ) :
    linkedLikelihood e z ξ β < linkedLikelihood e z ξ (fixedAssociationsFit e z ξ) := by
  have hd : LinearIndependent ℝ (effectDesign ξ).col := by
    apply Matrix.mulVec_injective_iff.mp
    intro a b hab
    exact Matrix.mulVec_injective_iff.mpr hξ (funext fun j => congrFun hab (j, none))
  simpa only [linkedLikelihood, fixedAssociationsFit, effectDesign_mean] using
    gaussianPDF_lt_at_glsEstimator (effectDesign ξ) e.toSamplingErrors.covariance_posDef hd
      (effectOffset ξ) z hβ

/-- In the three-risk-factor linear structural equation, change exposure 3 by `δ`, let
exposure 1 change by `αδ`, and leave exposure 2 and the additive background fixed. The outcome
change is `(β₃ + αβ₁)δ`, whereas holding exposure 1 fixed would retain just the direct part `β₃δ`.

Sources: Burgess and Thompson (2015), Simulation Study, equation (2) and Table 2,
doi:10.1093/aje/kwu283. -/
theorem mediated_outcome_change (β₁ β₂ β₃ α x₁ x₂ x₃ u δ : ℝ) :
    (β₁ * (x₁ + α * δ) + β₂ * x₂ + β₃ * (x₃ + δ) + u) -
      (β₁ * x₁ + β₂ * x₂ + β₃ * x₃ + u) = (β₃ + α * β₁) * δ := by ring

end Domains.Biology.StatisticalGenetics.MultivariableMR
