/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.DerSimonianLaird
public import Mathlib.Order.Filter.Extr
import MathlibExt.Probability.Statistics.DerSimonianLairdAssociation
import Mathlib.Topology.ClusterPt
import Mathlib.Tactic.FunProp

/-!
# Fixed-effects meta-analysis as a likelihood-ratio test

The standard error, z statistic, Gaussian likelihood, likelihood ratio, and conventional
two-sided p-value describe pooling independent Gaussian estimates with positive known variances.
The likelihood identities hold for any fixed nonnegative heterogeneity variance. The theorem
also gives the exact fixed-effects null law, the equal-variance comparison, and an unequal-variance
counterexample.

## References

* B. Han and E. Eskin, "Random-effects model aimed at discovering associations in
  meta-analysis of genome-wide association studies", Am. J. Hum. Genet. 88 (2011), 586–598,
  Material and Methods, "FE Approach", "RE Approach", and "RE Assumes Heterogeneity under the
  Null Hypothesis", Equations (3)–(5), https://doi.org/10.1016/j.ajhg.2011.04.014.
-/

@[expose] public section

namespace WantedExt.Biology.FixedEffectsMetaAnalysisWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.MetaAnalysis
open WantedExt.Probability.Statistics.DerSimonianLairdWanted

/-- For fixed `τsq`, the standard error is the square root of the sum of `wᵢ² (vᵢ + τsq)`, where
`wᵢ` are the normalized inverse-total-variance weights. -/
noncomputable def standardError {k : ℕ} (v : Fin k → ℝ) (τsq : ℝ) : ℝ :=
  Real.sqrt (∑ i, inverseVarianceWeights (fun j => v j + τsq) i ^ 2 * (v i + τsq))

/-- The pooled estimate divided by its standard error, with `τsq = 0` for fixed effects and the
fixed plug-in value for random effects. -/
noncomputable def zStatistic {k : ℕ} (v : Fin k → ℝ) (τsq : ℝ) (x : Fin k → ℝ) : ℝ :=
  pooledEstimate v τsq x / standardError v τsq

/-- The product over studies of the Gaussian densities at the observed effects `x i`, with common
mean `m` and variance `(v i + τsq).toNNReal`. -/
noncomputable def gaussianLikelihood {k : ℕ} (v : Fin k → ℝ) (τsq : ℝ)
    (x : Fin k → ℝ) (m : ℝ) : ℝ :=
  ∏ i, gaussianPDFReal m (Real.toNNReal (v i + τsq)) (x i)

/-- Likelihood ratio for mean zero against nonzero means, with the same plug-in variance
under both hypotheses. A supremum allows the unrestricted maximizer to equal zero. -/
noncomputable def likelihoodRatio {k : ℕ} (v : Fin k → ℝ) (τsq : ℝ)
    (x : Fin k → ℝ) : ℝ :=
  gaussianLikelihood v τsq x 0 /
    sSup (gaussianLikelihood v τsq x '' {m : ℝ | m ≠ 0})

/-- Conventional two-sided standard-normal tail probability for an observed z statistic. -/
noncomputable def twoSidedPValue (z : ℝ) : ℝ :=
  (gaussianReal 0 1).real {u : ℝ | z ^ 2 ≤ u ^ 2}

private theorem basic_identities {k : ℕ} (hk : 0 < k) (v : Fin k → ℝ)
    (hv : ∀ i, 0 < v i) (x : Fin k → ℝ) (τsq : ℝ) (hτ : 0 ≤ τsq) :
    pooledEstimate v τsq x =
        (∑ i, (v i + τsq)⁻¹ * x i) / (∑ i, (v i + τsq)⁻¹) ∧
      standardError v τsq = (Real.sqrt (∑ i, (v i + τsq)⁻¹))⁻¹ ∧
      zStatistic v τsq x =
        (∑ i, (v i + τsq)⁻¹ * x i) / Real.sqrt (∑ i, (v i + τsq)⁻¹) ∧
      zStatistic v τsq x ^ 2 =
        (∑ i, (v i + τsq)⁻¹ * x i) ^ 2 / (∑ i, (v i + τsq)⁻¹) := by
  have hV (i : Fin k) : 0 < v i + τsq := add_pos_of_pos_of_nonneg (hv i) hτ
  have hS : 0 < ∑ i, (v i + τsq)⁻¹ :=
    Finset.sum_pos (fun i _ => inv_pos.mpr (hV i)) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hroot := Real.sq_sqrt hS.le
  have hr := (Real.sqrt_pos.mpr hS).ne'
  have hp : pooledEstimate v τsq x =
      (∑ i, (v i + τsq)⁻¹ * x i) / (∑ i, (v i + τsq)⁻¹) :=
    sum_inverseVarianceWeights_mul _ _
  have he : standardError v τsq = (Real.sqrt (∑ i, (v i + τsq)⁻¹))⁻¹ := by
    rw [standardError, sum_sq_mul_inverseVarianceWeights hV hk, Real.sqrt_inv]
  have hz : zStatistic v τsq x =
      (∑ i, (v i + τsq)⁻¹ * x i) / Real.sqrt (∑ i, (v i + τsq)⁻¹) := by
    rw [zStatistic, hp, he]
    field_simp [hS.ne', hr]
    simp only [one_div]
    rw [hroot]
  refine ⟨hp, he, hz, ?_⟩
  rw [hz, div_pow, hroot]

private theorem likelihood_log {k : ℕ} (v : Fin k → ℝ) (τsq : ℝ) (x : Fin k → ℝ)
    (hV : ∀ i, 0 < v i + τsq) (m : ℝ) :
    Real.log (gaussianLikelihood v τsq x m) =
      (∑ i, Real.log (Real.sqrt (2 * Real.pi * (v i + τsq)))⁻¹) -
        (∑ i, (x i - m) ^ 2 / (v i + τsq)) / 2 := by
  have hpdf (i : Fin k) : 0 < gaussianPDFReal m (Real.toNNReal (v i + τsq)) (x i) :=
    gaussianPDFReal_pos _ _ _ ((Real.toNNReal_pos.mpr (hV i)).ne')
  rw [gaussianLikelihood, Real.log_prod (fun i _ => (hpdf i).ne')]
  have heach (i : Fin k) :
      Real.log (gaussianPDFReal m (Real.toNNReal (v i + τsq)) (x i)) =
        Real.log (Real.sqrt (2 * Real.pi * (v i + τsq)))⁻¹ -
          ((x i - m) ^ 2 / (v i + τsq)) / 2 := by
    have hnorm : (Real.sqrt (2 * Real.pi * (v i + τsq)))⁻¹ ≠ 0 := by
      have := hV i
      positivity
    rw [gaussianPDFReal, Real.coe_toNNReal _ (hV i).le,
      Real.log_mul hnorm (Real.exp_pos _).ne', Real.log_exp]
    congr 1
    field_simp [(hV i).ne']
  simp_rw [heach]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div]

private theorem residual_identity {k : ℕ} (hk : 0 < k) (v : Fin k → ℝ)
    (hv : ∀ i, 0 < v i) (x : Fin k → ℝ) (τsq : ℝ) (hτ : 0 ≤ τsq) :
    (∑ i, x i ^ 2 / (v i + τsq)) -
        (∑ i, (x i - pooledEstimate v τsq x) ^ 2 / (v i + τsq)) =
      zStatistic v τsq x ^ 2 := by
  have hV (i : Fin k) : 0 < v i + τsq := add_pos_of_pos_of_nonneg (hv i) hτ
  have hQ := cochranQ_eq_sum_sq_sub hV 0 x
  have hz := (basic_identities hk v hv x τsq hτ).2.2.2
  simp only [sub_zero] at hQ
  have hQ' : (∑ i, (x i - pooledEstimate v τsq x) ^ 2 / (v i + τsq)) =
      cochranQ (fun i => v i + τsq) x := by
    simp only [cochranQ, pooledEstimate, div_eq_inv_mul]
  rw [hQ', hQ, hz]
  simp only [div_eq_inv_mul]
  ring

private theorem likelihood_maximum {k : ℕ} (hk : 0 < k) (v : Fin k → ℝ)
    (hv : ∀ i, 0 < v i) (x : Fin k → ℝ) (τsq : ℝ) (hτ : 0 ≤ τsq) :
    IsMaxOn (gaussianLikelihood v τsq x) Set.univ (pooledEstimate v τsq x) := by
  have hV (i : Fin k) : 0 < v i + τsq := add_pos_of_pos_of_nonneg (hv i) hτ
  have hS : 0 < ∑ i, (v i + τsq)⁻¹ :=
    Finset.sum_pos (fun i _ => inv_pos.mpr (hV i)) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hpos (m : ℝ) : 0 < gaussianLikelihood v τsq x m :=
    Finset.prod_pos fun i _ =>
      gaussianPDFReal_pos _ _ _ ((Real.toNNReal_pos.mpr (hV i)).ne')
  intro m _
  apply (Real.log_le_log_iff (hpos m) (hpos _)).mp
  rw [likelihood_log v τsq x hV m, likelihood_log v τsq x hV]
  have hQ := cochranQ_eq_sum_sq_sub hV m x
  have hres : (∑ i, (x i - pooledEstimate v τsq x) ^ 2 / (v i + τsq)) =
      cochranQ (fun i => v i + τsq) x := by
    simp only [cochranQ, pooledEstimate, div_eq_inv_mul]
  rw [hres]
  have hnonneg := div_nonneg (sq_nonneg (∑ i, (v i + τsq)⁻¹ * (x i - m))) hS.le
  simp only [div_eq_inv_mul] at hQ hnonneg ⊢
  norm_num only at ⊢
  linarith

private theorem likelihood_supremum {k : ℕ} (hk : 0 < k) (v : Fin k → ℝ)
    (hv : ∀ i, 0 < v i) (x : Fin k → ℝ) (τsq : ℝ) (hτ : 0 ≤ τsq) :
    sSup (gaussianLikelihood v τsq x '' {m : ℝ | m ≠ 0}) =
      gaussianLikelihood v τsq x (pooledEstimate v τsq x) := by
  have hmax := likelihood_maximum hk v hv x τsq hτ
  have hb : BddAbove (gaussianLikelihood v τsq x '' {m : ℝ | m ≠ 0}) :=
    ⟨gaussianLikelihood v τsq x (pooledEstimate v τsq x),
      fun _ ⟨m, _, hm⟩ => hm ▸ hmax (Set.mem_univ m)⟩
  have hc : Continuous (gaussianLikelihood v τsq x) := by
    unfold gaussianLikelihood gaussianPDFReal
    fun_prop
  apply le_antisymm
  · apply csSup_le (s := gaussianLikelihood v τsq x '' {m : ℝ | m ≠ 0})
      ⟨gaussianLikelihood v τsq x 1, 1, one_ne_zero, rfl⟩
    rintro _ ⟨m, _, rfl⟩
    exact hmax (Set.mem_univ m)
  · apply le_on_closure (s := {m : ℝ | m ≠ 0})
      (fun m hm => le_csSup hb ⟨m, hm, rfl⟩) hc.continuousOn continuous_const.continuousOn
    exact (dense_compl_singleton (0 : ℝ)).closure_eq ▸ Set.mem_univ _

private theorem likelihood_identity {k : ℕ} (hk : 0 < k) (v : Fin k → ℝ)
    (hv : ∀ i, 0 < v i) (x : Fin k → ℝ) (τsq : ℝ) (hτ : 0 ≤ τsq) :
    -2 * Real.log (likelihoodRatio v τsq x) =
      (∑ i, x i ^ 2 / (v i + τsq)) -
        (∑ i, (x i - pooledEstimate v τsq x) ^ 2 / (v i + τsq)) := by
  have hV (i : Fin k) : 0 < v i + τsq := add_pos_of_pos_of_nonneg (hv i) hτ
  have hpos (m : ℝ) : 0 < gaussianLikelihood v τsq x m :=
    Finset.prod_pos fun i _ =>
      gaussianPDFReal_pos _ _ _ ((Real.toNNReal_pos.mpr (hV i)).ne')
  rw [likelihoodRatio, likelihood_supremum hk v hv x τsq hτ,
    Real.log_div (hpos 0).ne' (hpos _).ne', likelihood_log v τsq x hV 0,
    likelihood_log v τsq x hV]
  simp only [sub_zero]
  ring

private theorem fixed_effects_null {k : ℕ} (hk : 0 < k) (v : Fin k → ℝ)
    (hv : ∀ i, 0 < v i) (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Fin k → Ω → ℝ)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 (Real.toNNReal (v i))) P)
    (hind : iIndepFun X P) :
    HasLaw (fun ω => zStatistic v 0 (fun i => X i ω)) (gaussianReal 0 1) P := by
  let g : Fin k → ℝ → ℝ := fun i u => u / Real.sqrt (v i)
  let Z : Fin k → Ω → ℝ := fun i => g i ∘ X i
  let w : Fin k → ℝ := fun i => (Real.sqrt (v i))⁻¹
  have hg (i : Fin k) : Measurable (g i) := measurable_id.div_const _
  have hmap (i : Fin k) : (gaussianReal 0 (Real.toNNReal (v i))).map (g i) =
      gaussianReal 0 1 := by
    rw [show g i = (fun u : ℝ => u / Real.sqrt (v i)) from rfl,
      gaussianReal_map_div_const, zero_div]
    congr 1
    ext
    simp [Real.sq_sqrt (hv i).le, Real.coe_toNNReal _ (hv i).le, (hv i).ne']
  have hZ (i : Fin k) : HasLaw (Z i) (gaussianReal 0 1) P :=
    HasLaw.comp ⟨(hg i).aemeasurable, hmap i⟩ (hlaw i)
  have hw : w ≠ 0 := by
    intro h
    have he := congrFun h ⟨0, hk⟩
    exact (inv_pos.mpr (Real.sqrt_pos.mpr (hv ⟨0, hk⟩))).ne' he
  have hstat (ω : Ω) : zStatistic v 0 (fun i => X i ω) =
      stoufferStatistic w (fun i => Z i ω) := by
    rw [(basic_identities hk v hv (fun i => X i ω) 0 le_rfl).2.2.1, stoufferStatistic]
    simp only [add_zero]
    have hw2 : (∑ i, w i ^ 2) = ∑ i, (v i)⁻¹ := by
      simp only [w, inv_pow, Real.sq_sqrt (hv _).le]
    rw [hw2]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change (v i)⁻¹ * X i ω = (Real.sqrt (v i))⁻¹ * (X i ω / Real.sqrt (v i))
    calc
      _ = (Real.sqrt (v i) ^ 2)⁻¹ * X i ω := by rw [Real.sq_sqrt (hv i).le]
      _ = _ := by ring
  exact (hasLaw_stoufferStatistic hw hZ (hind.comp g hg)).congr
    (Filter.Eventually.of_forall hstat)

private theorem equal_variance_comparison {k : ℕ} (hk : 0 < k) (v : Fin k → ℝ)
    (hv : ∀ i, 0 < v i) (x : Fin k → ℝ) (τsq : ℝ) (hτ : 0 ≤ τsq)
    (hequal : ∃ s2 : ℝ, ∀ i, v i = s2) :
    pooledEstimate v τsq x = pooledEstimate v 0 x ∧
      standardError v 0 ≤ standardError v τsq ∧
      zStatistic v τsq x ^ 2 ≤ zStatistic v 0 x ^ 2 ∧
      twoSidedPValue (zStatistic v 0 x) ≤ twoSidedPValue (zStatistic v τsq x) := by
  obtain ⟨s2, hs⟩ := hequal
  have hspos : 0 < s2 := hs ⟨0, hk⟩ ▸ hv ⟨0, hk⟩
  have hvconst : v = fun _ => s2 := funext hs
  have hp : pooledEstimate v τsq x = pooledEstimate v 0 x := by
    rw [hvconst]
    by_cases hk1 : k = 1
    · subst k
      simp [pooledEstimate, inverseVarianceWeights, hspos.ne',
        (add_pos_of_pos_of_nonneg hspos hτ).ne']
    · have hk2 : 2 ≤ k := by omega
      rw [(equal_variances hk2 s2 hspos x τsq hτ).2.1,
        (equal_variances hk2 s2 hspos x 0 le_rfl).2.1]
  have hV (i : Fin k) : 0 < v i + τsq := add_pos_of_pos_of_nonneg (hv i) hτ
  have hS : 0 < ∑ i, (v i + τsq)⁻¹ :=
    Finset.sum_pos (fun i _ => inv_pos.mpr (hV i)) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hS0 : 0 < ∑ i, (v i)⁻¹ :=
    Finset.sum_pos (fun i _ => inv_pos.mpr (hv i)) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hprec : (∑ i, (v i + τsq)⁻¹) ≤ ∑ i, (v i)⁻¹ :=
    Finset.sum_le_sum fun i _ => (inv_le_inv₀ (hV i) (hv i)).mpr (by linarith)
  have he := (basic_identities hk v hv x τsq hτ).2.1
  have he0 := (basic_identities hk v hv x 0 le_rfl).2.1
  simp only [add_zero] at he0
  have hse : standardError v 0 ≤ standardError v τsq := by
    rw [he0, he]
    exact (inv_le_inv₀ (Real.sqrt_pos.mpr hS0) (Real.sqrt_pos.mpr hS)).mpr
      (Real.sqrt_le_sqrt hprec)
  have hsquare : zStatistic v τsq x ^ 2 ≤ zStatistic v 0 x ^ 2 := by
    have hform : zStatistic v τsq x ^ 2 =
        pooledEstimate v τsq x ^ 2 * ∑ i, (v i + τsq)⁻¹ := by
      rw [zStatistic, he, div_pow, inv_pow, Real.sq_sqrt hS.le, div_inv_eq_mul]
    have hform0 : zStatistic v 0 x ^ 2 =
        pooledEstimate v 0 x ^ 2 * ∑ i, (v i)⁻¹ := by
      rw [zStatistic, he0, div_pow, inv_pow, Real.sq_sqrt hS0.le, div_inv_eq_mul]
    rw [hform, hform0, hp]
    exact mul_le_mul_of_nonneg_left hprec (sq_nonneg _)
  refine ⟨hp, hse, hsquare, ?_⟩
  exact measureReal_mono fun u hu => hsquare.trans hu

private theorem unequal_variance_example :
    let v₂ : Fin 2 → ℝ := ![1, 4]
    let x₂ : Fin 2 → ℝ := ![1, -4]
    dlEstimator v₂ x₂ = 10 ∧
      zStatistic v₂ 0 x₂ = 0 ∧
      zStatistic v₂ (dlEstimator v₂ x₂) x₂ ^ 2 = 18 / 77 ∧
      twoSidedPValue (zStatistic v₂ (dlEstimator v₂ x₂) x₂) <
        twoSidedPValue (zStatistic v₂ 0 x₂) := by
  let v₂ : Fin 2 → ℝ := ![1, 4]
  let x₂ : Fin 2 → ℝ := ![1, -4]
  have hv₂ (i : Fin 2) : 0 < v₂ i := by fin_cases i <;> norm_num [v₂]
  have hτ : dlEstimator v₂ x₂ = 10 := by
    rw [dlEstimator_fin_two v₂ x₂ hv₂]
    norm_num [v₂, x₂]
  have hz : zStatistic v₂ 0 x₂ = 0 := by
    rw [(basic_identities (by decide) v₂ hv₂ x₂ 0 le_rfl).2.2.1]
    norm_num [v₂, x₂, Fin.sum_univ_two]
  have hzsq : zStatistic v₂ (dlEstimator v₂ x₂) x₂ ^ 2 = 18 / 77 := by
    rw [hτ, (basic_identities (by decide) v₂ hv₂ x₂ 10 (by norm_num)).2.2.2]
    norm_num [v₂, x₂, Fin.sum_univ_two]
  refine ⟨hτ, hz, hzsq, ?_⟩
  have hp0 : twoSidedPValue (zStatistic v₂ 0 x₂) = 1 := by
    rw [hz, twoSidedPValue]
    have hevent : {u : ℝ | (0 : ℝ) ^ 2 ≤ u ^ 2} = Set.univ := by
      ext u
      simp [sq_nonneg]
    rw [hevent]
    exact probReal_univ
  rw [hp0, twoSidedPValue, hzsq]
  let I := Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)
  have hI : 0 < gaussianReal 0 1 I := by
    apply pos_iff_ne_zero.mpr
    intro h
    have hvol := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
    norm_num [I, Real.volume_Ioo] at hvol
  have hsub : {u : ℝ | (18 / 77 : ℝ) ≤ u ^ 2} ⊆ Iᶜ := by
    intro u hu hmem
    have h1 : -(1 / 4 : ℝ) < u := hmem.1
    have h2 : u < (1 / 4 : ℝ) := hmem.2
    change (18 / 77 : ℝ) ≤ u ^ 2 at hu
    nlinarith [mul_pos (show 0 < u + 1 / 4 by linarith)
      (show 0 < 1 / 4 - u by linarith)]
  have hlt : gaussianReal 0 1 {u : ℝ | (18 / 77 : ℝ) ≤ u ^ 2} < 1 :=
    (measure_mono hsub).trans_lt (by
      simpa using prob_compl_lt_one_sub_of_lt_prob hI measurableSet_Ioo)
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr hlt

/-- Fixed-effects inverse-variance meta-analysis of finitely many independent normal study
estimates with common mean and known positive sampling variances is a likelihood-ratio test
of mean zero against a nonzero mean. Its pooled estimate is the inverse-variance average,
its standard error is the inverse square root of the total inverse variance, its z statistic
is standard normal under the null, and minus twice the log likelihood ratio is its square.

The same algebra holds for the conventional random-effects statistic when a nonnegative
estimated between-study variance is held fixed under both hypotheses. With equal sampling
variances the pooled estimates agree; the random-effects standard error is at least the
fixed-effects standard error, its squared z statistic is at most the fixed-effects squared z
statistic, and its conventional two-sided p-value is at least the fixed-effects p-value. This
ordering can fail for unequal variances: estimates `(1, -4)` and variances `(1, 4)` have
DerSimonian–Laird estimate `10`, fixed-effects z statistic zero, and random-effects squared z
statistic `18/77`.

The finite, nonempty study family and strictly positive variances are the Gaussian model's
background conditions. Deterministic clauses apply to every observation vector; the null-law
clause separately quantifies the independent Gaussian study model. No exact null law is
asserted for a data-dependent random-effects statistic.

Source: B. Han and E. Eskin, "Random-effects model aimed at discovering associations in
meta-analysis of genome-wide association studies", Am. J. Hum. Genet. 88 (2011), 586–598,
Material and Methods, "FE Approach", "RE Approach", and "RE Assumes Heterogeneity under the
Null Hypothesis", Equations (3)–(5), https://doi.org/10.1016/j.ajhg.2011.04.014.

The cited sections do not give the numerical example with estimates `(1, -4)` and variances
`(1, 4)`; it is a separate clause of this wanted statement. -/
public theorem fixedEffects_likelihoodRatio (k : ℕ) (hk : 0 < k)
    (v : Fin k → ℝ) (hv : ∀ i, 0 < v i) (x : Fin k → ℝ) :
    (∀ τsq : ℝ, 0 ≤ τsq →
      pooledEstimate v τsq x =
        (∑ i, (v i + τsq)⁻¹ * x i) / (∑ i, (v i + τsq)⁻¹) ∧
      standardError v τsq = (Real.sqrt (∑ i, (v i + τsq)⁻¹))⁻¹ ∧
      zStatistic v τsq x =
        (∑ i, (v i + τsq)⁻¹ * x i) / Real.sqrt (∑ i, (v i + τsq)⁻¹) ∧
      IsMaxOn (gaussianLikelihood v τsq x) Set.univ (pooledEstimate v τsq x) ∧
      sSup (gaussianLikelihood v τsq x '' {m : ℝ | m ≠ 0}) =
        gaussianLikelihood v τsq x (pooledEstimate v τsq x) ∧
      -2 * Real.log (likelihoodRatio v τsq x) =
        (∑ i, x i ^ 2 / (v i + τsq)) -
          (∑ i, (x i - pooledEstimate v τsq x) ^ 2 / (v i + τsq)) ∧
      (∑ i, x i ^ 2 / (v i + τsq)) -
          (∑ i, (x i - pooledEstimate v τsq x) ^ 2 / (v i + τsq)) =
        zStatistic v τsq x ^ 2) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Fin k → Ω → ℝ) (m : ℝ),
      (∀ i, HasLaw (X i) (gaussianReal m (Real.toNNReal (v i))) P) →
      iIndepFun X P → m = 0 →
      HasLaw (fun ω => zStatistic v 0 (fun i => X i ω)) (gaussianReal 0 1) P) ∧
    (∀ τsq : ℝ, 0 ≤ τsq → (∃ s2 : ℝ, ∀ i, v i = s2) →
      pooledEstimate v τsq x = pooledEstimate v 0 x ∧
      standardError v 0 ≤ standardError v τsq ∧
      zStatistic v τsq x ^ 2 ≤ zStatistic v 0 x ^ 2 ∧
      twoSidedPValue (zStatistic v 0 x) ≤ twoSidedPValue (zStatistic v τsq x)) ∧
    (let v₂ : Fin 2 → ℝ := ![1, 4]
     let x₂ : Fin 2 → ℝ := ![1, -4]
     dlEstimator v₂ x₂ = 10 ∧
       zStatistic v₂ 0 x₂ = 0 ∧
       zStatistic v₂ (dlEstimator v₂ x₂) x₂ ^ 2 = 18 / 77 ∧
       twoSidedPValue (zStatistic v₂ (dlEstimator v₂ x₂) x₂) <
         twoSidedPValue (zStatistic v₂ 0 x₂))
    := by
  refine ⟨?_, ?_, ?_, unequal_variance_example⟩
  · intro τsq hτ
    obtain ⟨hp, he, hz, _⟩ := basic_identities hk v hv x τsq hτ
    exact ⟨hp, he, hz, likelihood_maximum hk v hv x τsq hτ,
      likelihood_supremum hk v hv x τsq hτ, likelihood_identity hk v hv x τsq hτ,
      residual_identity hk v hv x τsq hτ⟩
  · intro Ω _ P _ X m hlaw hind hm
    subst m
    exact fixed_effects_null hk v hv Ω P X hlaw hind
  · intro τsq hτ hequal
    exact equal_variance_comparison hk v hv x τsq hτ hequal


end WantedExt.Biology.FixedEffectsMetaAnalysisWanted
