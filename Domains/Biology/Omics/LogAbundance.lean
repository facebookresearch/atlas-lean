/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.MixedModel
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import MathlibExt.Probability.FiniteProbability
import Mathlib.Algebra.Order.Star.Real

/-!
# Per-feature mixed models for log relative abundances

Mallick et al., *Multivariable association discovery in population-scale meta-omics studies*,
PLoS Comput. Biol. 17 (2021), e1009442, doi:10.1371/journal.pcbi.1009442, Fig. 5 and S3 Text,
fit a separate model to each transformed feature, with subject and site random intercepts.
Maaslin2 1.8.0 (`R/Maaslin2.R`, `R/utility_scripts.R`) filters before total-sum scaling and
replaces only zeros before taking the base-two logarithm. S2 Text's general treatment of
undefined transformed values is distinct from its MaAsLin 2-specific half-minimum convention.

The slope is a fixed-effect contrast on the **transformed, retained-feature relative-abundance**
scale, conditional on the other design columns, not a change in absolute abundance. The mixed
model is a working law on that scale, not a generative distribution for a normalized raw table.

The paper reports adjustment for selected disease-specific effects. The package (`R/fit.R`)
instead pools all coefficient rows for the given run. For a complete rectangular family without
missing tests and with BH selected, agreement with a package-wide adjustment requires including
every fitted feature and every non-intercept coefficient row once, with the same nominal values
and inclusive threshold. Choosing a subset **before** adjustment is a different analysis.
-/

@[expose] public section

namespace Domains.Biology.Omics.LogAbundance

open MeasureTheory ProbabilityTheory Matrix WithLp
open MathlibExt.Biology.StatisticalGenetics.MixedModel
open MathlibExt.Probability.Statistics.GeneralizedLeastSquares
open scoped NNReal

/-- The pre-normalization filter on a complete table with at least two samples. Keep a feature
if the fraction of values strictly above `minimum` exceeds `prevalence` and its sample standard
deviation (divisor `n - 1`) strictly exceeds `minSD`. The package argument called `min_variance`
is compared to a standard deviation, not a variance. -/
noncomputable def retainedFeatures {F S : Type*} [Fintype F] [Fintype S]
    (c : S → F → ℝ≥0) (_ : 2 ≤ Fintype.card S) (minimum minSD : ℝ≥0)
    (prevalence : Set.Icc (0 : ℝ) 1) : Finset F :=
  Finset.univ.filter fun f =>
    (Fintype.card S : ℝ) * prevalence < ((Finset.univ.filter fun s => minimum < c s f).card : ℝ) ∧
    (minSD : ℝ) < Real.sqrt (MathlibExt.Probability.FiniteProbability.sampleVarUnbiased
      fun s => (c s f : ℝ))

/-- Total-sum scaling `c_f / (∑ g, c_g)` in one sample. The index `F` runs only over retained
features: restrict the raw columns to `retainedFeatures` first. A zero retained total is outside
the domain. -/
noncomputable def relative {F : Type*} [Fintype F] (c : F → ℝ≥0) (_ : 0 < ∑ f, c f) (f : F) :
    ℝ≥0 := c f / ∑ g, c g

/-- A scaled sample has total mass one. -/
theorem sum_relative {F : Type*} [Fintype F] (c : F → ℝ≥0) (h : 0 < ∑ f, c f) :
    ∑ f, relative c h f = 1 := by simp only [relative, ← Finset.sum_div, div_self h.ne']

/-- Positive relative abundances attained by one feature across samples. -/
noncomputable def detectedValues {S : Type*} [Fintype S] (a : S → ℝ≥0) : Finset ℝ≥0 :=
  (Finset.univ.image a).filter (0 < ·)

/-- Replace zeros by half the feature's least positive relative abundance, leave positive
values unchanged and take `log₂`. A feature never detected has no such minimum. -/
noncomputable def logAbundance {S : Type*} [Fintype S] (a : S → ℝ≥0)
    (h : (detectedValues a).Nonempty) (s : S) : ℝ :=
  Real.logb 2 (if a s = 0 then ((detectedValues a).min' h : ℝ) / 2 else (a s : ℝ))

/-- An imputed zero lies one log unit below the least detected abundance. -/
theorem logAbundance_of_zero {S : Type*} [Fintype S] (a : S → ℝ≥0)
    (h : (detectedValues a).Nonempty) {s : S} (hs : a s = 0) :
    logAbundance a h s = Real.logb 2 ((detectedValues a).min' h : ℝ) - 1 := by
  have hm := (Finset.mem_filter.mp ((detectedValues a).min'_mem h)).2
  have hp : 0 < ((detectedValues a).min' h : ℝ) := by exact_mod_cast hm
  simp [logAbundance, hs, Real.logb_div hp.ne' (by norm_num : (2 : ℝ) ≠ 0)]

/-- One feature's observed log response on a filtered table. Normalization sums along a sample's
retained columns; the minimum is taken down the selected feature's column across samples. -/
noncomputable def observed {F S : Type*} [Fintype F] [Fintype S] (c : S → F → ℝ≥0)
    (h : ∀ s, 0 < ∑ f, c s f) (f : F)
    (hf : (detectedValues fun s => relative (c s) (h s) f).Nonempty) : S → ℝ :=
  logAbundance (fun s => relative (c s) (h s) f) hf

/-- Design and variance components for one feature: fixed metadata columns `K`, samples `S`,
subjects `J` and sites `L`. Each grouping label selects a single shared Gaussian intercept. -/
structure FeatureModel (S J L K : Type*) where
  subject : S → J
  site : S → L
  design : S → K → ℝ
  intercept : ℝ
  slope : K → ℝ
  subjectVar : ℝ≥0
  siteVar : ℝ≥0
  errorVar : ℝ≥0

namespace FeatureModel

variable {S J L K : Type*} (M : FeatureModel S J L K)

/-- The fixed predictor `β₀ + ∑ₖ xₛₖ βₖ`. -/
noncomputable def fixed [Fintype K] (s : S) : ℝ := M.intercept + ∑ k, M.design s k * M.slope k

/-- Intercept-augmented fixed design: `none` is the intercept; `some k` is metadata column `k`. -/
def fixedDesign : Matrix S (Option K) ℝ := fun s k => k.elim 1 (M.design s)

/-- The null for one non-intercept coefficient of the transformed response. -/
def coefficientNull (k : K) : Prop := M.slope k = 0

variable [DecidableEq J] [DecidableEq L] [DecidableEq S]

/-- Random-effects design `Z`. The subject and site blocks have disjoint column indices; a row
has one `1` at its subject and another at its site. -/
def incidence : Matrix S (J ⊕ L) ℝ := fun s =>
  Sum.elim (fun j => if M.subject s = j then 1 else 0) (fun l => if M.site s = l then 1 else 0)

/-- Diagonal covariance `G` of the concatenated vector of subject and site intercepts. -/
def groupCov : Matrix (J ⊕ L) (J ⊕ L) ℝ :=
  diagonal (Sum.elim (fun _ => (M.subjectVar : ℝ)) (fun _ => (M.siteVar : ℝ)))

/-- Diagonal covariance `R` of independent observation errors with common variance. -/
def errorCov : Matrix S S ℝ := diagonal fun _ => (M.errorVar : ℝ)

variable [Fintype J] [Fintype L] [Fintype S]

/-- The mixed-model covariance `Z G Zᵀ + R` for the two incidence blocks. -/
noncomputable def marginalCov : Matrix S S ℝ := phenCov M.incidence M.groupCov M.errorCov

omit [Fintype S] in
/-- Sharing a subject or a site contributes its variance, and sharing the observation contributes
the residual variance. This entry formula is derived from the matrix product, not postulated. -/
theorem marginalCov_apply (s t : S) : M.marginalCov s t =
    (if M.subject s = M.subject t then (M.subjectVar : ℝ) else 0) +
    (if M.site s = M.site t then (M.siteVar : ℝ) else 0) +
    (if s = t then (M.errorVar : ℝ) else 0) := by
  simp [marginalCov, phenCov, groupCov, errorCov, incidence, Matrix.mul_apply,
    Fintype.sum_sum_type, Matrix.diagonal_apply, ite_mul, mul_ite, eq_comm]

omit [DecidableEq S] [Fintype J] [Fintype L] [Fintype S] in
private theorem groupPSD : M.groupCov.PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i; cases i <;> exact NNReal.coe_nonneg _

omit [DecidableEq J] [DecidableEq L] [Fintype J] [Fintype L] [Fintype S] in
private theorem errorPSD : M.errorCov.PosSemidef := Matrix.PosSemidef.diagonal fun _ =>
  NNReal.coe_nonneg _

/-- The independent Gaussian group and residual vectors with laws `N(0,G)` and `N(0,R)`;
zero variance components are allowed. There is no joint independence assumption across features. -/
noncomputable def noiseLaw : Measure (EuclideanSpace ℝ (J ⊕ L) × EuclideanSpace ℝ S) :=
  (multivariateGaussian 0 M.groupCov).prod (multivariateGaussian 0 M.errorCov)

instance : IsProbabilityMeasure M.noiseLaw := by unfold noiseLaw; infer_instance

variable [Fintype K] [DecidableEq K]

/-- Vector of fixed coefficients with the intercept in coordinate `none`. -/
noncomputable def coefficients : EuclideanSpace ℝ (Option K) :=
  toLp 2 (fun k => k.elim M.intercept M.slope)

/-- `Xβ + Zu + e` on the transformed scale; row `s` sums its fixed predictor, its subject
intercept, its site intercept, and its own residual. -/
noncomputable def responseVector (u : EuclideanSpace ℝ (J ⊕ L) × EuclideanSpace ℝ S) :
    EuclideanSpace ℝ S :=
  toEuclideanLin M.fixedDesign M.coefficients + toEuclideanLin M.incidence u.1 + u.2

/-- One observation of the vector-valued working response, at row `s`. -/
noncomputable def response (s : S) (u : EuclideanSpace ℝ (J ⊕ L) × EuclideanSpace ℝ S) : ℝ :=
  M.responseVector u s

omit [DecidableEq S] [Fintype S] in
/-- Row `s` of the response at `u` is
`fixed s + (u.1 (.inl (subject s)) + u.1 (.inr (site s))) + u.2 s`: its fixed predictor, the
subject and site intercepts selected by its two labels, and its own residual. -/
theorem response_apply (s : S) (u : EuclideanSpace ℝ (J ⊕ L) × EuclideanSpace ℝ S) :
    M.response s u = M.fixed s + (u.1 (.inl (M.subject s)) + u.1 (.inr (M.site s))) + u.2 s := by
  simp [response, responseVector, fixed, fixedDesign, coefficients, incidence, Matrix.mulVec,
    dotProduct, Fintype.sum_sum_type, Fintype.sum_option, ite_mul, eq_comm, add_comm]

/-- Under `noiseLaw`, the group intercepts `u.1 ~ N(0, G)` and the residuals `u.2 ~ N(0, R)` are
independent, where `G = groupCov` and `R = errorCov` are diagonal with nonnegative variance
components (zero allowed). Then `responseVector u = Xβ + Z u.1 + u.2` has the full multivariate
law `N(Xβ, ZGZᵀ + R)`, where `X = fixedDesign`, `β = coefficients` and `Z = incidence`. This
specializes the Gaussian response theorem; the law is not inferred from the covariance alone. -/
theorem map_responseVector : M.noiseLaw.map M.responseVector =
    multivariateGaussian (toEuclideanLin M.fixedDesign M.coefficients) M.marginalCov :=
  map_mixedModel_response Prod.fst Prod.snd measurable_fst measurable_snd
    (indepFun_prod measurable_id measurable_id) M.fixedDesign M.coefficients M.incidence M.groupCov
    M.errorCov M.groupPSD M.errorPSD (by simp) (by simp)

/-- Marginal covariance at two observations, by the existing mixed-model covariance theorem
on the independent Gaussian vector laws. -/
theorem covariance_response (s t : S) : covariance (M.response s) (M.response t) M.noiseLaw =
    M.marginalCov s t :=
  covariance_mixedModel_response Prod.fst Prod.snd measurable_fst measurable_snd
    (indepFun_prod measurable_id measurable_id) M.fixedDesign M.coefficients M.incidence M.groupCov
    M.errorCov M.groupPSD M.errorPSD (by simp) (by simp) s t

/-- When both grouping variances vanish, their two selected coordinates vanish almost surely;
the response consists of its fixed predictor and the observation error. -/
theorem response_no_random (hj : M.subjectVar = 0) (hl : M.siteVar = 0) (s : S) :
    M.response s =ᵐ[M.noiseLaw] fun u => M.fixed s + u.2 s := by
  have hf : HasLaw Prod.fst (multivariateGaussian 0 M.groupCov) M.noiseLaw :=
    measurePreserving_fst.hasLaw
  have hz (i : J ⊕ L) : (fun u => u.1 i) =ᵐ[M.noiseLaw] fun _ => (0 : ℝ) := by
    apply HasLaw.ae_eq_of_dirac
    have he := (measurePreserving_eval_multivariateGaussian (μ := 0) (i := i)
      M.groupPSD).fun_comp_hasLaw hf
    cases i <;> simpa [groupCov, hj, hl] using he
  filter_upwards [hz (.inl (M.subject s)), hz (.inr (M.site s))] with u hu hv
  simp [response_apply, hu, hv]

/-- GLS coefficient fit `(Xᵀ V⁻¹ X)⁻¹ Xᵀ V⁻¹ y` at supplied variance components. Here
`V = Z G Zᵀ + R`; the hypotheses exclude singular inverses. No variance estimation is asserted. -/
noncomputable def fit (_ : M.marginalCov.PosDef)
    (_ : IsUnit (M.fixedDesignᵀ * M.marginalCov⁻¹ * M.fixedDesign)) (y : S → ℝ) : Option K → ℝ :=
  glsMatrix M.fixedDesign M.marginalCov *ᵥ y

/-- The identified GLS fit recovers coefficients of data lying exactly in the design's column
space. This is deterministic, not an estimator unbiasedness assertion. -/
theorem fit_mulVec (hV : M.marginalCov.PosDef)
    (hX : IsUnit (M.fixedDesignᵀ * M.marginalCov⁻¹ * M.fixedDesign)) (b : Option K → ℝ) :
    M.fit hV hX (M.fixedDesign *ᵥ b) = b := by
  rw [fit, Matrix.mulVec_mulVec, glsMatrix_mul_self hX, Matrix.one_mulVec]

/-- When `G` and `R` are positive definite, the fixed part of **any solution** to Henderson's
mixed-model equations is the GLS fit. Unlike the response law this does not allow singular `G`.
The invertible weighted Gram hypothesis remains essential. -/
theorem fit_of_mixedModelEquations (hG : M.groupCov.PosDef) (hR : M.errorCov.PosDef)
    (hX : IsUnit (M.fixedDesignᵀ * M.marginalCov⁻¹ * M.fixedDesign)) {y : S → ℝ}
    {b : Option K → ℝ} {u : J ⊕ L → ℝ}
    (h : IsMMESolution M.fixedDesign M.incidence M.groupCov M.errorCov y b u) :
    b = M.fit (posDef_phenCov hG hR) hX y :=
  ((isMMESolution_iff_gls hG hR hX y b u).mp h).1

omit [Fintype S] [Fintype K] [DecidableEq K] in
/-- With neither grouping effect and unit residual variance the covariance is the identity. -/
theorem marginalCov_no_random (hj : M.subjectVar = 0) (hl : M.siteVar = 0)
    (he : M.errorVar = 1) : M.marginalCov = 1 := by
  ext s t
  by_cases h : s = t <;> simp [marginalCov_apply, hj, hl, he, Matrix.one_apply, h]

end FeatureModel

end Domains.Biology.Omics.LogAbundance
