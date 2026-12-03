/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.Statistics.MultipleTesting.BenjaminiHochberg
public import MathlibExt.Probability.Statistics.GeneralizedLeastSquares
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Per-feature mixed models for log relative abundances

Mallick et al., *Multivariable association discovery in population-scale meta-omics studies*,
PLoS Comput. Biol. 17 (2021), e1009442, doi:10.1371/journal.pcbi.1009442, Fig. 5 and S3 Text,
fit a separate linear model to each transformed feature. The HMP2 model has both subject and
site random intercepts. Its positive observations are not shifted. The publication-era
Bioconductor package `Maaslin2` 1.8.0, `R/utility_scripts.R` (`TSSnorm`, `transformFeatures`,
`LOG`), specifies the logarithm and the zero replacement. S2 Text's general benchmarking
paragraph replaces undefined transformed values by zero, but its MaAsLin 2 paragraph specifically
uses half the minimum relative abundance, as does the HMP2 analysis in S3 Text.
-/

@[expose] public section

namespace Domains.Biology.Omics.LogAbundance

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Total-sum scaling of one sample of nonnegative abundances. A sample with no mass is not a
relative abundance profile. -/
noncomputable def relative {F : Type*} [Fintype F] (c : F → ℝ≥0) (_ : 0 < ∑ f, c f) (f : F) :
    ℝ≥0 := c f / ∑ g, c g

/-- A scaled sample has total mass one. -/
theorem sum_relative {F : Type*} [Fintype F] (c : F → ℝ≥0) (h : 0 < ∑ f, c f) :
    ∑ f, relative c h f = 1 := by
  simp only [relative, ← Finset.sum_div, div_self h.ne']

/-- Positive relative abundances attained by a single feature across the samples. -/
noncomputable def detectedValues {S : Type*} [Fintype S] (a : S → ℝ≥0) : Finset ℝ≥0 :=
  (Finset.univ.image a).filter (0 < ·)

/-- HMP2 response of one feature across samples: replace a zero by half its least positive
relative abundance, leave every positive observation alone, and take the base-two logarithm.
An entirely absent feature has no such minimum and is not an input. -/
noncomputable def logAbundance {S : Type*} [Fintype S] (a : S → ℝ≥0)
    (h : (detectedValues a).Nonempty) (s : S) : ℝ :=
  Real.logb 2 (if a s = 0 then ((detectedValues a).min' h : ℝ) / 2 else (a s : ℝ))

/-- On the log scale an imputed zero lies exactly one unit below the least detected abundance. -/
theorem logAbundance_of_zero {S : Type*} [Fintype S] (a : S → ℝ≥0)
    (h : (detectedValues a).Nonempty) {s : S} (hs : a s = 0) :
    logAbundance a h s = Real.logb 2 ((detectedValues a).min' h : ℝ) - 1 := by
  have hm := (Finset.mem_filter.mp ((detectedValues a).min'_mem h)).2
  have hp : 0 < ((detectedValues a).min' h : ℝ) := by exact_mod_cast hm
  simp [logAbundance, hs, Real.logb_div hp.ne' (by norm_num : (2 : ℝ) ≠ 0)]

/-- One feature's observed response, built from a table indexed first by sample, then by feature.
Every sample must have positive total; only the selected feature must have a positive observation.
The minimum is taken down that feature, not across features in a sample. -/
noncomputable def observed {F S : Type*} [Fintype F] [Fintype S] (c : S → F → ℝ≥0)
    (h : ∀ s, 0 < ∑ f, c s f) (f : F)
    (hf : (detectedValues fun s => relative (c s) (h s) f).Nonempty) : S → ℝ :=
  logAbundance (fun s => relative (c s) (h s) f) hf

/-- Parameters and design for **one** log-abundance response. `K` indexes the non-intercept
fixed-effect columns (which can encode categorical contrasts and interactions). `J` and `L`
index subjects and recruitment sites; `S` indexes individual observations. Variances, not
standard deviations, parameterize the centered Gaussian intercepts and errors. -/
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

/-- The fixed component of the transformed response, including the intercept. -/
noncomputable def fixed [Fintype K] (s : S) : ℝ :=
  M.intercept + ∑ k, M.design s k * M.slope k

/-- Coordinate variances for the disjoint families of subject intercepts, site intercepts and
observation errors. A zero variance omits that random component. -/
def componentVar : J ⊕ (L ⊕ S) → ℝ≥0 :=
  Sum.elim (fun _ => M.subjectVar) (Sum.elim (fun _ => M.siteVar) (fun _ => M.errorVar))

/-- The per-feature joint law of the independent centered Gaussian components. This imposes
no stochastic independence between different feature fits. -/
noncomputable def noiseLaw [Fintype S] [Fintype J] [Fintype L] : Measure ((J ⊕ (L ⊕ S)) → ℝ) :=
  Measure.pi fun i => gaussianReal 0 (M.componentVar i)

/-- The model response on the log scale. Two visits to the same subject use the very same
subject coordinate; site sharing is independent of whether two subjects are the same. -/
noncomputable def response [Fintype K] (s : S) (u : (J ⊕ (L ⊕ S)) → ℝ) : ℝ :=
  M.fixed s + (u (.inl (M.subject s)) + u (.inr (.inl (M.site s))) + u (.inr (.inr s)))

variable [Fintype S] [Fintype J] [Fintype L]

instance : IsProbabilityMeasure M.noiseLaw := by unfold noiseLaw; infer_instance

/-- Each coordinate has its specified Gaussian law, including a point mass at zero when its
variance vanishes. -/
theorem coordinate_law (i : J ⊕ (L ⊕ S)) :
    HasLaw (fun u => u i) (gaussianReal 0 (M.componentVar i)) M.noiseLaw :=
  (measurePreserving_eval (fun j => gaussianReal 0 (M.componentVar j)) i).hasLaw

/-- Distinct subject, site and residual coordinates are mutually independent. -/
theorem coordinates_independent : iIndepFun (fun i u => u i) M.noiseLaw :=
  iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id

private theorem coordLp (i : J ⊕ (L ⊕ S)) : MemLp (fun u => u i) 2 M.noiseLaw :=
  (M.coordinate_law i).memLp (memLp_id_gaussianReal' 2 (by norm_num))

private theorem coordCov [DecidableEq J] [DecidableEq L] [DecidableEq S]
    (i j : J ⊕ (L ⊕ S)) : covariance (fun u => u i) (fun u => u j) M.noiseLaw =
      if i = j then (M.componentVar i : ℝ) else 0 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, covariance_self (M.coordinate_law i).aemeasurable,
      ← variance_id_map (M.coordinate_law i).aemeasurable, (M.coordinate_law i).map_eq,
      variance_id_gaussianReal]
  · rw [ite_eq_right h]
    exact (M.coordinates_independent.indepFun h).covariance_eq_zero (M.coordLp i) (M.coordLp j)

/-- The marginal covariance kernel on sample pairs. Each variance component is counted exactly
for the pairs that share its index. -/
def marginalCov [DecidableEq J] [DecidableEq L] [DecidableEq S] : Matrix S S ℝ := fun s t =>
  (if M.subject s = M.subject t then (M.subjectVar : ℝ) else 0) +
  (if M.site s = M.site t then (M.siteVar : ℝ) else 0) + (if s = t then (M.errorVar : ℝ) else 0)

/-- Covariance on the working response scale. Sharing a subject contributes the subject
variance, sharing a site contributes the site variance, and only the diagonal has residual
variance. This is a consequence of the model, not a claim about an arbitrary observed table. -/
theorem covariance_response [Fintype K] [DecidableEq J] [DecidableEq L] [DecidableEq S]
    (s t : S) : covariance (M.response s) (M.response t) M.noiseLaw = M.marginalCov s t := by
  let a (s : S) : J ⊕ (L ⊕ S) := .inl (M.subject s)
  let b (s : S) : J ⊕ (L ⊕ S) := .inr (.inl (M.site s))
  let e (s : S) : J ⊕ (L ⊕ S) := .inr (.inr s)
  let x (i : J ⊕ (L ⊕ S)) := fun u : (J ⊕ (L ⊕ S)) → ℝ => u i
  have h (s : S) : MemLp (x (a s) + x (b s) + x (e s)) 2 M.noiseLaw :=
    ((M.coordLp _).add (M.coordLp _)).add (M.coordLp _)
  change covariance (fun u => M.fixed s + (x (a s) + x (b s) + x (e s)) u)
    (fun u => M.fixed t + (x (a t) + x (b t) + x (e t)) u) _ = _
  rw [covariance_const_add_left ((h s).integrable (by norm_num)),
    covariance_const_add_right ((h t).integrable (by norm_num))]
  have hx (i : J ⊕ (L ⊕ S)) : MemLp (x i) 2 M.noiseLaw := M.coordLp _
  simp only [covariance_add_left, covariance_add_right, hx, MemLp.add, h]
  simp [x, M.coordCov, a, b, e, componentVar, marginalCov]

/-- Dropping both random intercepts gives the ordinary fixed-effects response with independent
sample errors (not a claim that a fitted slope is unbiased). -/
theorem response_no_random [Fintype K] (hj : M.subjectVar = 0) (hl : M.siteVar = 0) (s : S) :
    M.response s =ᵐ[M.noiseLaw] fun u => M.fixed s + u (.inr (.inr s)) := by
  have ha := M.coordinate_law (.inl (M.subject s))
  have hb := M.coordinate_law (.inr (.inl (M.site s)))
  simp only [componentVar, Sum.elim_inl, Sum.elim_inr, hj, hl, gaussianReal_zero_var] at ha hb
  filter_upwards [ha.ae_eq_of_dirac, hb.ae_eq_of_dirac] with u hu hv
  simp [response, hu, hv]

open Matrix MathlibExt.Probability.Statistics.GeneralizedLeastSquares

/-- The intercept column is `none`, distinct from every tested metadata coefficient. -/
def fixedDesign : Matrix S (Option K) ℝ := fun s k => k.elim 1 (M.design s)

/-- For supplied variance components, fit the intercept and metadata coefficients to a feature's
transformed observations by generalized least squares using its marginal covariance. The two
hypotheses exclude singular inverses. This step does not estimate the variance components. -/
noncomputable def fit [Fintype K] [DecidableEq K] [DecidableEq J] [DecidableEq L] [DecidableEq S]
    (_ : M.marginalCov.PosDef) (_ : IsUnit (M.fixedDesignᵀ * M.marginalCov⁻¹ * M.fixedDesign))
    (y : S → ℝ) : Option K → ℝ :=
  glsMatrix M.fixedDesign M.marginalCov *ᵥ y

omit [Fintype J] [Fintype L] in
/-- If the transformed data lie exactly in the fixed design's column space, the identified
GLS fit recovers those coefficients. This deterministic identity makes no unbiasedness claim. -/
theorem fit_mulVec [Fintype K] [DecidableEq K] [DecidableEq J] [DecidableEq L] [DecidableEq S]
    (hV : M.marginalCov.PosDef) (hX : IsUnit (M.fixedDesignᵀ * M.marginalCov⁻¹ * M.fixedDesign))
    (b : Option K → ℝ) : M.fit hV hX (M.fixedDesign *ᵥ b) = b := by
  rw [fit, Matrix.mulVec_mulVec, glsMatrix_mul_self hX, Matrix.one_mulVec]

/-- The true null for metadata column `k` of this feature. It never refers to the intercept or
to an estimated coefficient being exactly zero. -/
def coefficientNull (k : K) : Prop := M.slope k = 0

omit [Fintype S] [Fintype J] [Fintype L] in
/-- With neither grouping effect and unit residual variance the working covariance is the
identity, so the GLS coefficient step uses ordinary least-squares weights. -/
theorem marginalCov_no_random [DecidableEq J] [DecidableEq L] [DecidableEq S]
    (hj : M.subjectVar = 0) (hl : M.siteVar = 0) (he : M.errorVar = 1) : M.marginalCov = 1 := by
  ext s t
  by_cases h : s = t <;> simp [marginalCov, hj, hl, he, Matrix.one_apply, h]

end FeatureModel

/-- Two-sided nominal t-test of a zero slope from an estimable coefficient's fitted estimate,
positive standard error and positive denominator degrees of freedom. The Student reference
variable is `Z / sqrt(U / df)`, with independent standard normal `Z` and chi-square `U`
(gamma shape `df / 2`, rate `1 / 2`). Allowing **real** degrees of freedom accommodates the
mixed fit's approximate reference test; this does not assert an exact sampling law. -/
noncomputable def coefficientPValue (estimate se df : ℝ) (_ : 0 < se) (hdf : 0 < df) :
    Set.Icc (0 : ℝ) 1 := by
  letI : IsProbabilityMeasure (gammaMeasure (df / 2) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)
  exact ⟨((gaussianReal 0 1).prod (gammaMeasure (df / 2) (1 / 2))).real
    {zu | |estimate / se| ≤ |zu.1 / Real.sqrt (zu.2 / df)|}, measureReal_nonneg, measureReal_le_one⟩

/-- A fitted coefficient equal to its null value has two-sided p-value one. -/
theorem coefficientPValue_zero (se df : ℝ) (hse : 0 < se) (hdf : 0 < df) :
    (coefficientPValue 0 se df hse hdf : ℝ) = 1 := by
  let _ : IsProbabilityMeasure (gammaMeasure (df / 2) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)
  simpa only [coefficientPValue, zero_div, abs_zero, abs_nonneg, Set.ofPred_true] using
    (probReal_univ (μ := (gaussianReal 0 1).prod (gammaMeasure (df / 2) (1 / 2))))

open MathlibExt.Probability.Statistics.MultipleTesting

/-- The joint family of tests of the non-intercept fixed-effect nulls `slope k = 0`, one per
feature and selected coefficient, within one analysis. The inputs are the nominal p-values
from the fits, not p-values calculated from the true slopes. At the usual inclusive BH boundary
this is the package's reported set. -/
noncomputable def discoveries {p q : ℕ} (α : Set.Icc (0 : ℝ) 1)
    (pv : Fin p × Fin q → Set.Icc (0 : ℝ) 1) : Finset (Fin p × Fin q) :=
  (bhRejections α fun i => (pv (finProdFinEquiv.symm i) : ℝ)).map finProdFinEquiv.symm.toEmbedding

/-- Strict reporting (`adjusted p < α`, as in the Fig. 5 caption) excludes equality: a pair
must already be in the BH rejection set for some smaller nonnegative level. -/
noncomputable def strictDiscoveries {p q : ℕ} (α : Set.Icc (0 : ℝ) 1)
    (pv : Fin p × Fin q → Set.Icc (0 : ℝ) 1) : Finset (Fin p × Fin q) := by
  classical
  exact Finset.univ.filter fun i => ∃ t : Set.Icc (0 : ℝ) 1, t < α ∧ i ∈ discoveries t pv

/-- Joint testing uses one step-up index over all feature/metadata pairs, including those
belonging to other features. -/
theorem mem_discoveries {p q : ℕ} (α : Set.Icc (0 : ℝ) 1)
    (pv : Fin p × Fin q → Set.Icc (0 : ℝ) 1) (i : Fin p × Fin q) :
    i ∈ discoveries α pv ↔ (pv i : ℝ) ≤ (α : ℝ) *
      bhIndex α (fun j => (pv (finProdFinEquiv.symm j) : ℝ)) / (p * q : ℕ) := by
  let e : Fin p × Fin q ≃ Fin (p * q) := finProdFinEquiv
  change i ∈ (bhRejections α fun j => (pv (e.symm j) : ℝ)).map e.symm.toEmbedding ↔ _
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact (Finset.mem_filter.mp hj).2
  · intro hi
    refine ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply i⟩
    simpa only [Equiv.symm_apply_apply] using hi

end Domains.Biology.Omics.LogAbundance
