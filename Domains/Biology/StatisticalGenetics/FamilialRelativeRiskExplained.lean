/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import Domains.Biology.StatisticalGenetics.PolygenicTransmission
public import Domains.Biology.StatisticalGenetics.RischRecurrenceLogAdditive
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Proportion of familial relative risk explained by a set of variants

Under a log-additive polygenic model, variant `i` has minor allele frequency `p_i` and per-allele
log effect `β_i`, estimated by `β̂_i` with standard error `τ_i`. With `λ` the overall familial
relative risk to first-degree relatives, an external input, the estimate of the proportion of that
familial relative risk explained by a finite set `V` of variants is
`Π̂(V) = (∑_{i ∈ V} p_i · (1 - p_i) · (β̂_i² - τ_i²)) / ln λ` (`proportionExplained`).

* `Π̂(V) = 0` when `ln λ = 0` (`proportionExplained_eq_zero_of_log_eq_zero`), that is when
  `λ ∈ {-1, 0, 1}` (`proportionExplained_eq_zero_of_mem`, and `proportionExplained_one` for
  `λ = 1`), as `x / 0 = 0`, and when `V` is empty (`proportionExplained_empty`).
* Counting the other allele of every variant, which replaces `p_i` by `1 - p_i` and `β̂_i` by
  `-β̂_i`, leaves `Π̂(V)` unchanged (`proportionExplained_one_sub`).

## Main results

* `familialRelativeRisk_proportionExplained_estimate`: let the estimates `β̂_i`, `i ∈ V`, be
  square-integrable random variables on one probability space with mean `β_i` and variance `τ_i²`,
  and let `0 < p_i < 1` for `i ∈ V`.
  1. `β̂_i²` has mean `β_i² + τ_i²`, so the uncorrected sum `∑_{i ∈ V} p_i · (1 - p_i) · β̂_i²`
     overstates `∑_{i ∈ V} p_i · (1 - p_i) · β_i²` in mean by `∑_{i ∈ V} p_i · (1 - p_i) · τ_i²`.
  2. The corrected numerator has mean `∑_{i ∈ V} p_i · (1 - p_i) · β_i²`, and for every real `λ`
     the estimate `Π̂(V)` has mean `(∑_{i ∈ V} p_i · (1 - p_i) · β_i²) / ln λ`.
  3. For `λ > 1`, `Π̂(V) < 0` exactly when
     `∑_{i ∈ V} p_i · (1 - p_i) · β̂_i² < ∑_{i ∈ V} p_i · (1 - p_i) · τ_i²`, and for nonempty `V`
     the values of `Π̂(V)` over all values of the estimates are exactly the reals at least
     `-(∑_{i ∈ V} p_i · (1 - p_i) · τ_i²) / ln λ`.
  4. For `λ > 1` and measurable estimates, the variants `S` of `V` with `β̂_i² > c_i`, selected by
     the same data, have `E[Π̂(S)]` at least the mean of their true share
     `(∑_{i ∈ S} p_i · (1 - p_i) · β_i²) / ln λ`, strictly when some variant of `V` is selected
     with probability strictly between `0` and `1` (winner's curse).
* `familialRelativeRisk_proportionExplained_model`: let finitely many variants have independent
  genotypes `X_i` with the offspring laws of random union of gametes (Hardy–Weinberg), `p_i` the
  frequency of the counted allele and `G_i = alleleCount X_i ∈ {0, 1, 2}` its number of copies.
  1. `G_i` has the law `hweProb p_i` and variance `2 · p_i · (1 - p_i)`.
  2. The log-risk score `∑_i β_i · G_i` has variance `∑_i 2 · p_i · (1 - p_i) · β_i²`, and
     `∑_{i ∈ V} p_i · (1 - p_i) · β_i²` is half the variance of the part `∑_{i ∈ V} β_i · G_i`
     of `V`.
  3. For a parent and child, the log familial relative risk `ln λ_i` of a locus with risk
     `e^(β · g)` is `ln E[e^(β · (H + H'))] - 2 · ln E[e^(β · H)]` for the genotypes `H`, `H'` of
     the pair, their covariance is `p_i · (1 - p_i)`, and `ln λ_i = p_i · (1 - p_i) · β² + O(β³)`.
  4. Summed over the loci, `ln ∏_i λ_i(β_i)` is half the variance of `∑_i β_i · G_i` up to
     `O(‖β‖³)`.
  5. The relation is not exact: at allele frequency `1/2` and disease probabilities `1/2`, `2/3`,
     `4/5`, whose odds double per allele, a parent and child have recurrence-risk ratio
     `6322/6241 < exp((ln 2)² / 4)`.
  6. Two variants with effects `a` and `b` that carry the same genotype, whose counted allele has
     frequency `q`, give a score whose variance differs from the sum of their two contributions
     by the covariance term `4 · q · (1 - q) · a · b`.

## References

* K. Michailidou, S. Lindström, J. Dennis, et al., *Association analysis identifies 65 new breast
  cancer risk loci*, Nature 551 (2017), 92–94, Methods, "Contribution of Identified Variants to the
  Familial Relative Risk of Breast Cancer": the estimate
  `∑ᵢ p_i · (1 - p_i) · (β_i² - τ_i²) / ln λ` of the proportion of the familial risk due to the
  identified variants under a log-additive model, with `p_i` the minor allele frequency, `β_i` the
  log odds ratio estimate, `τ_i` its standard error and `λ = 2` the assumed overall familial
  relative risk; and the frailty scale heritability `h_f² = ∑ᵢ 2 · p_i · (1 - p_i) · β_i²` over all
  variants, where "`β_i` is the true relative risk conferred by variant `i`, assuming a log-additive
  model"; <https://doi.org/10.1038/nature24284>.
* N. Risch, *Linkage strategies for genetically complex traits. I. Multilocus models*,
  Am. J. Hum. Genet. 46 (1990), 222–228: the recurrence-risk ratio (`recurrenceRatio`).

Following Michailidou et al.'s `h_f²`, the model results take `β_i` as the per-allele log relative
risk, which the source estimates by a per-allele log odds ratio. The properties of the estimate and
the model results are derived here.
-/

@[expose] public section

open Finset Filter Asymptotics MeasureTheory ProbabilityTheory
open scoped Topology
open WantedExt.Biology.StatisticalGenetics.RischRecurrenceWanted
open MathlibExt.Biology.StatisticalGenetics.PearsonLimit
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg
open Domains.Biology.StatisticalGenetics.RischRecurrenceLogAdditive
open Domains.Biology.StatisticalGenetics.PolygenicTransmission (alleleCount)

namespace Domains.Biology.StatisticalGenetics.FamilialRelativeRiskExplained

/-- **Proportion of familial relative risk explained by a set of variants.** For variants `i`
with minor allele frequencies `p i`, estimates `βhat i` (written `β̂_i`) of their per-allele log
effects with standard errors `τ i`, and an overall familial relative risk `lam` (written `λ`) to
first-degree relatives, taken as an external input, the estimate of the proportion of that familial
relative risk explained by a finite set `V` of variants is
`Π̂(V) = (∑_{i ∈ V} p_i · (1 - p_i) · (β̂_i² - τ_i²)) / ln λ`, the formula of K. Michailidou et
al., Nature 551 (2017), Methods, who take `λ = 2`. The intended domain is `0 < p_i < 1` and
`λ > 1`. Here `ln λ` is `Real.log λ`, which is `ln |λ|` for `λ ≠ 0` and `0` at `λ = 0`, and
division follows the convention `x / 0 = 0`. Its mean, sign and range are in
`familialRelativeRisk_proportionExplained_estimate`. -/
noncomputable def proportionExplained {ι : Type*} (p βhat τ : ι → ℝ) (lam : ℝ) (V : Finset ι) :
    ℝ :=
  (∑ i ∈ V, p i * (1 - p i) * (βhat i ^ 2 - τ i ^ 2)) / Real.log lam

variable {ι : Type*}

/-! ### Degenerate cases, sign and range -/

@[simp]
theorem proportionExplained_empty (p βhat τ : ι → ℝ) (lam : ℝ) :
    proportionExplained p βhat τ lam ∅ = 0 := by
  simp [proportionExplained]

@[simp]
theorem proportionExplained_one (p βhat τ : ι → ℝ) (V : Finset ι) :
    proportionExplained p βhat τ 1 V = 0 := by
  simp [proportionExplained]

theorem proportionExplained_eq_zero_of_log_eq_zero (p βhat τ : ι → ℝ) {lam : ℝ}
    (hlam : Real.log lam = 0) (V : Finset ι) : proportionExplained p βhat τ lam V = 0 := by
  simp [proportionExplained, hlam]

theorem proportionExplained_eq_zero_of_mem (p βhat τ : ι → ℝ) {lam : ℝ}
    (hlam : lam = -1 ∨ lam = 0 ∨ lam = 1) (V : Finset ι) :
    proportionExplained p βhat τ lam V = 0 := by
  refine proportionExplained_eq_zero_of_log_eq_zero p βhat τ (Real.log_eq_zero.2 ?_) V
  rcases hlam with h | h | h <;> simp [h]

theorem proportionExplained_eq_sub (p βhat τ : ι → ℝ) (lam : ℝ) (V : Finset ι) :
    proportionExplained p βhat τ lam V =
      (∑ i ∈ V, p i * (1 - p i) * βhat i ^ 2 - ∑ i ∈ V, p i * (1 - p i) * τ i ^ 2) /
        Real.log lam := by
  simp only [proportionExplained, mul_sub, Finset.sum_sub_distrib]

theorem proportionExplained_one_sub (p βhat τ : ι → ℝ) (lam : ℝ) (V : Finset ι) :
    proportionExplained (fun i => 1 - p i) (fun i => -βhat i) τ lam V =
      proportionExplained p βhat τ lam V := by
  simp only [proportionExplained, neg_sq]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem proportionExplained_neg_iff (p βhat τ : ι → ℝ) {lam : ℝ} (hlam : 1 < lam)
    (V : Finset ι) :
    proportionExplained p βhat τ lam V < 0 ↔
      ∑ i ∈ V, p i * (1 - p i) * βhat i ^ 2 < ∑ i ∈ V, p i * (1 - p i) * τ i ^ 2 := by
  rw [proportionExplained_eq_sub, div_lt_iff₀ (Real.log_pos hlam), zero_mul, sub_neg]

theorem range_proportionExplained {p : ι → ℝ} (τ : ι → ℝ) {lam : ℝ}
    (hlam : 1 < lam) {V : Finset ι} (hp : ∀ i ∈ V, 0 ≤ p i ∧ p i ≤ 1)
    (hV : ∃ j ∈ V, 0 < p j ∧ p j < 1) :
    Set.range (fun βhat : ι → ℝ => proportionExplained p βhat τ lam V) =
      Set.Ici (-(∑ i ∈ V, p i * (1 - p i) * τ i ^ 2) / Real.log lam) := by
  classical
  have hL := Real.log_pos hlam
  ext y
  simp only [Set.mem_range, Set.mem_Ici]
  constructor
  · rintro ⟨b, rfl⟩
    rw [proportionExplained_eq_sub]
    have hA : 0 ≤ ∑ i ∈ V, p i * (1 - p i) * b i ^ 2 :=
      Finset.sum_nonneg fun i hi =>
        mul_nonneg (mul_nonneg (hp i hi).1 (by linarith [(hp i hi).2])) (sq_nonneg _)
    exact div_le_div_of_nonneg_right (by linarith) hL.le
  · intro hy
    obtain ⟨j, hj, hj₀, hj₁⟩ := hV
    have hw : 0 < p j * (1 - p j) := mul_pos hj₀ (by linarith)
    have ht : 0 ≤ y * Real.log lam + ∑ i ∈ V, p i * (1 - p i) * τ i ^ 2 := by
      have := (div_le_iff₀ hL).1 hy
      linarith
    refine ⟨Pi.single j (Real.sqrt ((y * Real.log lam + ∑ i ∈ V, p i * (1 - p i) * τ i ^ 2) /
      (p j * (1 - p j)))), ?_⟩
    rw [proportionExplained_eq_sub, Finset.sum_eq_single j]
    · rw [Pi.single_eq_same, Real.sq_sqrt (div_nonneg ht hw.le), mul_div_cancel₀ _ hw.ne']
      field_simp
      ring
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij]
    · intro hjV
      exact absurd hj hjV

/-! ### Means of the estimates -/

section Estimates

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem integral_sq_of_variance {X : Ω → ℝ} {m τ : ℝ} (hX : MemLp X 2 μ) (hm : μ[X] = m)
    (hv : variance X μ = τ ^ 2) : μ[fun ω => X ω ^ 2] = m ^ 2 + τ ^ 2 := by
  have h := variance_eq_sub hX
  rw [hv, hm] at h
  simp only [Pi.pow_apply] at h
  linarith

theorem integral_sum_mul_sq (p : ι → ℝ) (V : Finset ι) {βhat : ι → Ω → ℝ} {β τ : ι → ℝ}
    (hβhat : ∀ i ∈ V, MemLp (βhat i) 2 μ) (hmean : ∀ i ∈ V, μ[βhat i] = β i)
    (hvar : ∀ i ∈ V, variance (βhat i) μ = τ i ^ 2) :
    μ[fun ω => ∑ i ∈ V, p i * (1 - p i) * βhat i ω ^ 2] =
      ∑ i ∈ V, p i * (1 - p i) * β i ^ 2 + ∑ i ∈ V, p i * (1 - p i) * τ i ^ 2 := by
  rw [integral_finsetSum _ fun i hi => (hβhat i hi).integrable_sq.const_mul _,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_const_mul, integral_sq_of_variance (hβhat i hi) (hmean i hi) (hvar i hi)]
  ring

theorem integral_sum_mul_sq_sub_sq (p : ι → ℝ) (V : Finset ι) {βhat : ι → Ω → ℝ} {β τ : ι → ℝ}
    (hβhat : ∀ i ∈ V, MemLp (βhat i) 2 μ) (hmean : ∀ i ∈ V, μ[βhat i] = β i)
    (hvar : ∀ i ∈ V, variance (βhat i) μ = τ i ^ 2) :
    μ[fun ω => ∑ i ∈ V, p i * (1 - p i) * (βhat i ω ^ 2 - τ i ^ 2)] =
      ∑ i ∈ V, p i * (1 - p i) * β i ^ 2 := by
  have hint : ∀ i ∈ V, Integrable (fun ω => p i * (1 - p i) * (βhat i ω ^ 2 - τ i ^ 2)) μ :=
    fun i hi => ((hβhat i hi).integrable_sq.sub (integrable_const _)).const_mul _
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_const_mul, integral_sub (hβhat i hi).integrable_sq (integrable_const _),
    integral_const, integral_sq_of_variance (hβhat i hi) (hmean i hi) (hvar i hi)]
  simp

theorem integral_proportionExplained (p : ι → ℝ) (V : Finset ι) {βhat : ι → Ω → ℝ}
    {β τ : ι → ℝ} (hβhat : ∀ i ∈ V, MemLp (βhat i) 2 μ) (hmean : ∀ i ∈ V, μ[βhat i] = β i)
    (hvar : ∀ i ∈ V, variance (βhat i) μ = τ i ^ 2) (lam : ℝ) :
    μ[fun ω => proportionExplained p (fun i => βhat i ω) τ lam V] =
      (∑ i ∈ V, p i * (1 - p i) * β i ^ 2) / Real.log lam := by
  simp only [proportionExplained]
  rw [integral_div, integral_sum_mul_sq_sub_sq p V hβhat hmean hvar]

/-! ### Selection by significance -/

/-- For an integrable `Y` under a probability measure and a measurable set `s`, the integral of
the centered variable `Y - μ[Y]` over `sᶜ` is minus its integral over `s`. -/
private theorem setIntegral_compl_sub_integral {Y : Ω → ℝ} (hY : Integrable Y μ) {s : Set Ω}
    (hs : MeasurableSet s) :
    ∫ ω in sᶜ, (Y ω - μ[Y]) ∂μ = -∫ ω in s, (Y ω - μ[Y]) ∂μ := by
  have hint : Integrable (fun ω => Y ω - μ[Y]) μ := hY.sub (integrable_const _)
  rw [setIntegral_compl hs hint, ← average_eq_integral μ Y, integral_sub_average, zero_sub]

private theorem setIntegral_sub_integral_nonneg {Y : Ω → ℝ} (hY : Integrable Y μ)
    (hYm : Measurable Y) (c : ℝ) : 0 ≤ ∫ ω in {ω | c < Y ω}, (Y ω - μ[Y]) ∂μ := by
  have hs : MeasurableSet {ω | c < Y ω} := measurableSet_lt measurable_const hYm
  rcases le_or_gt μ[Y] c with h | h
  · exact setIntegral_nonneg hs fun ω hω => by
      simp only [Set.mem_ofPred_eq] at hω
      linarith
  · have hcompl : ∫ ω in {ω | c < Y ω}ᶜ, (Y ω - μ[Y]) ∂μ ≤ 0 :=
      setIntegral_nonpos hs.compl fun ω hω => by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω
        linarith
    linarith [setIntegral_compl_sub_integral hY hs]

private theorem setIntegral_sub_integral_pos {Y : Ω → ℝ} (hY : Integrable Y μ)
    (hYm : Measurable Y) {c : ℝ} (h₀ : 0 < μ {ω | c < Y ω}) (h₁ : μ {ω | c < Y ω} < 1) :
    0 < ∫ ω in {ω | c < Y ω}, (Y ω - μ[Y]) ∂μ := by
  have hs : MeasurableSet {ω | c < Y ω} := measurableSet_lt measurable_const hYm
  have hint : Integrable (fun ω => Y ω - μ[Y]) μ := hY.sub (integrable_const _)
  rcases le_or_gt μ[Y] c with h | h
  · rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint.integrableOn]
    · refine h₀.trans_le (measure_mono fun ω hω => ⟨?_, hω⟩)
      simp only [Set.mem_ofPred_eq] at hω
      simp only [Function.mem_support]
      linarith
    · refine (ae_restrict_mem hs).mono fun ω hω => ?_
      simp only [Set.mem_ofPred_eq] at hω
      simp only [Pi.zero_apply]
      linarith
  · have hc : 0 < μ.real {ω | c < Y ω}ᶜ :=
      ENNReal.toReal_pos (mt (prob_compl_eq_zero_iff hs).mp h₁.ne) (measure_ne_top _ _)
    have hcompl : ∫ ω in {ω | c < Y ω}ᶜ, (Y ω - μ[Y]) ∂μ ≤ μ.real {ω | c < Y ω}ᶜ • (c - μ[Y]) := by
      rw [← setIntegral_const]
      refine setIntegral_mono_on hint.integrableOn (integrableOn_const ?_) hs.compl ?_
      · exact measure_ne_top _ _
      · intro ω hω
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω
        linarith
    rw [smul_eq_mul, setIntegral_compl_sub_integral hY hs] at hcompl
    nlinarith

private theorem setIntegral_sq_sub_sq_eq {X : Ω → ℝ} (hX : MemLp X 2 μ)
    {m τ : ℝ} (hm : μ[X] = m) (hv : variance X μ = τ ^ 2) (c : ℝ) :
    μ.real {ω | c < X ω ^ 2} * m ^ 2 +
        ∫ ω in {ω | c < X ω ^ 2}, (X ω ^ 2 - μ[fun ω => X ω ^ 2]) ∂μ =
      ∫ ω in {ω | c < X ω ^ 2}, (X ω ^ 2 - τ ^ 2) ∂μ := by
  have hY : μ[fun ω => X ω ^ 2] = m ^ 2 + τ ^ 2 := integral_sq_of_variance hX hm hv
  have hint : IntegrableOn (fun ω => X ω ^ 2 - μ[fun ω => X ω ^ 2]) {ω | c < X ω ^ 2} μ :=
    (hX.integrable_sq.sub (integrable_const _)).integrableOn
  have heq : (fun ω => X ω ^ 2 - τ ^ 2) = fun ω => (X ω ^ 2 - μ[fun ω => X ω ^ 2]) + m ^ 2 := by
    funext ω
    rw [hY]
    ring
  rw [heq, integral_add hint (integrableOn_const (measure_ne_top _ _)), setIntegral_const,
    smul_eq_mul]
  ring

private theorem integral_sum_filter_le_lt {p : ι → ℝ} (V : Finset ι)
    (hp : ∀ i ∈ V, 0 ≤ p i ∧ p i ≤ 1) {βhat : ι → Ω → ℝ} {β τ : ι → ℝ}
    (hβm : ∀ i ∈ V, Measurable (βhat i))
    (hβhat : ∀ i ∈ V, MemLp (βhat i) 2 μ) (hmean : ∀ i ∈ V, μ[βhat i] = β i)
    (hvar : ∀ i ∈ V, variance (βhat i) μ = τ i ^ 2) (c : ι → ℝ) :
    μ[fun ω => ∑ i ∈ V with c i < βhat i ω ^ 2, p i * (1 - p i) * β i ^ 2] ≤
      μ[fun ω => ∑ i ∈ V with c i < βhat i ω ^ 2,
        p i * (1 - p i) * (βhat i ω ^ 2 - τ i ^ 2)] ∧
    ((∃ j ∈ V, 0 < p j ∧ p j < 1 ∧ 0 < μ {ω | c j < βhat j ω ^ 2} ∧
        μ {ω | c j < βhat j ω ^ 2} < 1) →
      μ[fun ω => ∑ i ∈ V with c i < βhat i ω ^ 2, p i * (1 - p i) * β i ^ 2] <
        μ[fun ω => ∑ i ∈ V with c i < βhat i ω ^ 2,
          p i * (1 - p i) * (βhat i ω ^ 2 - τ i ^ 2)]) := by
  have hs : ∀ i ∈ V, MeasurableSet {ω | c i < βhat i ω ^ 2} := fun i hi =>
    measurableSet_lt measurable_const ((hβm i hi).pow_const 2)
  have hfilter : ∀ f : ι → Ω → ℝ, (fun ω => ∑ i ∈ V with c i < βhat i ω ^ 2, f i ω) =
      fun ω => ∑ i ∈ V, {ω | c i < βhat i ω ^ 2}.indicator (f i) ω := by
    intro f
    funext ω
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Set.indicator_apply]
  have hint : ∀ f : ι → Ω → ℝ, (∀ i ∈ V, Integrable (f i) μ) →
      μ[fun ω => ∑ i ∈ V with c i < βhat i ω ^ 2, f i ω] =
        ∑ i ∈ V, ∫ ω in {ω | c i < βhat i ω ^ 2}, f i ω ∂μ := by
    intro f hf
    rw [hfilter f, integral_finsetSum _ fun i hi => (hf i hi).indicator (hs i hi)]
    exact Finset.sum_congr rfl fun i hi => integral_indicator (hs i hi)
  rw [hint (fun i _ => p i * (1 - p i) * β i ^ 2) fun i _ => integrable_const _,
    hint (fun i ω => p i * (1 - p i) * (βhat i ω ^ 2 - τ i ^ 2)) fun i hi =>
      ((hβhat i hi).integrable_sq.sub (integrable_const _)).const_mul _]
  -- Each selected term gains `p i * (1 - p i)` times the nonnegative excess of `β̂ i ^ 2` over
  -- its mean on the selection event.
  have hterm : ∀ i ∈ V, ∫ ω in {ω | c i < βhat i ω ^ 2}, p i * (1 - p i) * β i ^ 2 ∂μ +
      p i * (1 - p i) * ∫ ω in {ω | c i < βhat i ω ^ 2},
        (βhat i ω ^ 2 - μ[fun ω => βhat i ω ^ 2]) ∂μ =
      ∫ ω in {ω | c i < βhat i ω ^ 2}, p i * (1 - p i) * (βhat i ω ^ 2 - τ i ^ 2) ∂μ := by
    intro i hi
    rw [setIntegral_const, smul_eq_mul, integral_const_mul,
      ← setIntegral_sq_sub_sq_eq (hβhat i hi) (hmean i hi) (hvar i hi)]
    ring
  have hY : ∀ i ∈ V, Integrable (fun ω => βhat i ω ^ 2) μ := fun i hi => (hβhat i hi).integrable_sq
  have hYm : ∀ i ∈ V, Measurable (fun ω => βhat i ω ^ 2) := fun i hi => (hβm i hi).pow_const 2
  have hw : ∀ i ∈ V, 0 ≤ p i * (1 - p i) := fun i hi =>
    mul_nonneg (hp i hi).1 (by linarith [(hp i hi).2])
  refine ⟨Finset.sum_le_sum fun i hi => ?_, fun ⟨j, hj, hj₀, hj₁, hsel₀, hsel₁⟩ => ?_⟩
  · rw [← hterm i hi]
    have := mul_nonneg (hw i hi)
      (setIntegral_sub_integral_nonneg (hY i hi) (hYm i hi) (c i))
    linarith
  · refine Finset.sum_lt_sum (fun i hi => ?_) ⟨j, hj, ?_⟩
    · rw [← hterm i hi]
      have := mul_nonneg (hw i hi)
        (setIntegral_sub_integral_nonneg (hY i hi) (hYm i hi) (c i))
      linarith
    · rw [← hterm j hj]
      have := mul_pos (mul_pos hj₀ (by linarith : (0 : ℝ) < 1 - p j))
        (setIntegral_sub_integral_pos (hY j hj) (hYm j hj) hsel₀ hsel₁)
      linarith

theorem integral_proportionExplained_filter_le {p : ι → ℝ} (V : Finset ι)
    (hp : ∀ i ∈ V, 0 ≤ p i ∧ p i ≤ 1) {βhat : ι → Ω → ℝ} {β τ : ι → ℝ}
    (hβm : ∀ i ∈ V, Measurable (βhat i)) (hβhat : ∀ i ∈ V, MemLp (βhat i) 2 μ)
    (hmean : ∀ i ∈ V, μ[βhat i] = β i) (hvar : ∀ i ∈ V, variance (βhat i) μ = τ i ^ 2)
    {lam : ℝ} (hlam : 1 < lam) (c : ι → ℝ) :
    μ[fun ω => (∑ i ∈ V with c i < βhat i ω ^ 2, p i * (1 - p i) * β i ^ 2) / Real.log lam] ≤
      μ[fun ω => proportionExplained p (fun i => βhat i ω) τ lam
        {i ∈ V | c i < βhat i ω ^ 2}] := by
  simp only [proportionExplained]
  rw [integral_div, integral_div]
  exact div_le_div_of_nonneg_right (integral_sum_filter_le_lt V hp hβm hβhat hmean hvar c).1
    (Real.log_pos hlam).le

theorem integral_proportionExplained_filter_lt {p : ι → ℝ} (V : Finset ι)
    (hp : ∀ i ∈ V, 0 ≤ p i ∧ p i ≤ 1) {βhat : ι → Ω → ℝ} {β τ : ι → ℝ}
    (hβm : ∀ i ∈ V, Measurable (βhat i)) (hβhat : ∀ i ∈ V, MemLp (βhat i) 2 μ)
    (hmean : ∀ i ∈ V, μ[βhat i] = β i) (hvar : ∀ i ∈ V, variance (βhat i) μ = τ i ^ 2)
    {lam : ℝ} (hlam : 1 < lam) (c : ι → ℝ)
    (hsel : ∃ j ∈ V, 0 < p j ∧ p j < 1 ∧ 0 < μ {ω | c j < βhat j ω ^ 2} ∧
      μ {ω | c j < βhat j ω ^ 2} < 1) :
    μ[fun ω => (∑ i ∈ V with c i < βhat i ω ^ 2, p i * (1 - p i) * β i ^ 2) / Real.log lam] <
      μ[fun ω => proportionExplained p (fun i => βhat i ω) τ lam
        {i ∈ V | c i < βhat i ω ^ 2}] := by
  simp only [proportionExplained]
  rw [integral_div, integral_div]
  exact div_lt_div_of_pos_right ((integral_sum_filter_le_lt V hp hβm hβhat hmean hvar c).2 hsel)
    (Real.log_pos hlam)

end Estimates

/-! ### Genotypes under the Hardy–Weinberg law -/

section Genotypes

private theorem offspring_toReal (Q : PMF (Bool × Bool)) (a b : Bool) :
    (offspring Q (a, b)).toReal = (gamete Q a).toReal * (gamete Q b).toReal := by
  rw [offspring_apply, ENNReal.toReal_mul]

private theorem gamete_false_toReal (Q : PMF (Bool × Bool)) :
    (gamete Q false).toReal = 1 - (gamete Q true).toReal := by
  linarith [freq_true_add_freq_false Q]

private theorem gamete_true_toReal_le_one (Q : PMF (Bool × Bool)) : (gamete Q true).toReal ≤ 1 := by
  linarith [freq_true_add_freq_false Q, (ENNReal.toReal_nonneg : 0 ≤ (gamete Q false).toReal)]

private theorem measureReal_offspring_alleleCount (Q : PMF (Bool × Bool)) (g : Fin 3) :
    (offspring Q).toMeasure.real {x | alleleCount x = (g : ℕ)} =
      hweProb (gamete Q true).toReal g := by
  rw [← integral_indicator_one MeasurableSet.of_discrete, PMF.integral_eq_sum]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, offspring_toReal, gamete_false_toReal,
    smul_eq_mul, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  fin_cases g <;> simp [alleleCount, hweProb] <;> ring

private theorem variance_offspring_alleleCount (Q : PMF (Bool × Bool)) :
    variance (fun x => (alleleCount x : ℝ)) (offspring Q).toMeasure =
      2 * (gamete Q true).toReal * (1 - (gamete Q true).toReal) := by
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable]
  simp only [PMF.integral_eq_sum, Fintype.sum_prod_type, Fintype.sum_bool, offspring_toReal,
    gamete_false_toReal, smul_eq_mul, alleleCount, Bool.toNat_true, Bool.toNat_false]
  push_cast
  ring

variable {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}

private theorem measureReal_alleleCount {Q : PMF (Bool × Bool)} {X : Ω' → Bool × Bool}
    (hX : HasLaw X (offspring Q).toMeasure ν) (g : Fin 3) :
    ν.real {ω | alleleCount (X ω) = (g : ℕ)} = hweProb (gamete Q true).toReal g := by
  rw [hX.measureReal_eq (p := fun x => alleleCount x = (g : ℕ)) MeasurableSet.of_discrete]
  exact measureReal_offspring_alleleCount Q g

private theorem variance_alleleCount {Q : PMF (Bool × Bool)} {X : Ω' → Bool × Bool}
    (hX : HasLaw X (offspring Q).toMeasure ν) :
    variance (fun ω => (alleleCount (X ω) : ℝ)) ν =
      2 * (gamete Q true).toReal * (1 - (gamete Q true).toReal) := by
  have h := variance_map (X := fun x : Bool × Bool => (alleleCount x : ℝ)) (μ := ν)
    (Y := X) Measurable.of_discrete.aemeasurable hX.aemeasurable
  rw [hX.map_eq] at h
  rw [← variance_offspring_alleleCount Q, h]
  rfl

private theorem variance_sum_alleleCount {Q : ι → PMF (Bool × Bool)}
    {X : ι → Ω' → Bool × Bool} (hX : ∀ i, HasLaw (X i) (offspring (Q i)).toMeasure ν)
    (hind : iIndepFun X ν) (b : ι → ℝ) (s : Finset ι) :
    variance (fun ω => ∑ i ∈ s, b i * (alleleCount (X i ω) : ℝ)) ν =
      ∑ i ∈ s, 2 * (gamete (Q i) true).toReal * (1 - (gamete (Q i) true).toReal) * b i ^ 2 := by
  have hfun : (fun ω => ∑ i ∈ s, b i * (alleleCount (X i ω) : ℝ)) =
      ∑ i ∈ s, fun ω => b i * (alleleCount (X i ω) : ℝ) := by
    funext ω
    simp [Finset.sum_apply]
  rw [hfun, IndepFun.variance_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [variance_const_mul, variance_alleleCount (hX i)]
    ring
  · intro i _
    exact (hX i).memLp_comp (f := fun x => b i * (alleleCount x : ℝ)) MemLp.of_discrete
  · intro i _ j _ hij
    exact (hind.indepFun hij).comp (φ := fun x => b i * (alleleCount x : ℝ))
      (ψ := fun x => b j * (alleleCount x : ℝ)) Measurable.of_discrete
      Measurable.of_discrete

private theorem variance_mul_add_mul_alleleCount {Q : PMF (Bool × Bool)} {Y : Ω' → Bool × Bool}
    (hY : HasLaw Y (offspring Q).toMeasure ν) (a b : ℝ) :
    variance (fun ω => a * (alleleCount (Y ω) : ℝ) +
        b * (alleleCount (Y ω) : ℝ)) ν =
      2 * (gamete Q true).toReal * (1 - (gamete Q true).toReal) * a ^ 2 +
        2 * (gamete Q true).toReal * (1 - (gamete Q true).toReal) * b ^ 2 +
        4 * (gamete Q true).toReal * (1 - (gamete Q true).toReal) * a * b := by
  have h : (fun ω => a * (alleleCount (Y ω) : ℝ) + b * (alleleCount (Y ω) : ℝ)) =
      fun ω => (a + b) * (alleleCount (Y ω) : ℝ) := by
    funext ω
    ring
  rw [h, variance_const_mul, variance_alleleCount hY]
  ring

end Genotypes

/-! ### The log recurrence-risk ratio of a parent and child -/

section ParentOffspring

private theorem exp_mul_natCast (β : ℝ) (n : ℕ) : Real.exp (β * n) = Real.exp β ^ n := by
  rw [mul_comm, Real.exp_nat_mul]

private theorem one_sub_add_mul_pos {p x : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hx : 0 < x) :
    0 < 1 - p + p * x := by
  rcases hp₀.eq_or_lt with rfl | hp
  · simp
  · nlinarith [mul_pos hp hx]

private theorem sum_hweProb_mul_exp (p β : ℝ) :
    ∑ g : Fin 3, hweProb p g * Real.exp (β * (g : ℕ)) = (1 - p + p * Real.exp β) ^ 2 := by
  simp [Fin.sum_univ_three, exp_mul_natCast]
  ring

private theorem sum_ibdPairLaw_mul_exp (p β : ℝ) :
    ∑ g : Fin 3, ∑ h : Fin 3, ibdPairLaw 0 1 0 p g h * Real.exp (β * ((g : ℕ) + (h : ℕ) : ℝ)) =
      (1 - p + p * Real.exp β ^ 2) * (1 - p + p * Real.exp β) ^ 2 := by
  simp only [← Nat.cast_add, exp_mul_natCast]
  simp [Fin.sum_univ_three, ibdPairLaw]
  ring

private theorem logAdditiveRecurrenceRatio_parentOffspring_pos {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (β : ℝ) : 0 < logAdditiveRecurrenceRatio 0 1 0 p β := by
  have hD := one_sub_add_mul_pos hp₀ hp₁ (Real.exp_pos β)
  have hN := one_sub_add_mul_pos hp₀ hp₁ (pow_pos (Real.exp_pos β) 2)
  rw [logAdditiveRecurrenceRatio_eq hD.ne']
  simp only [zero_add, one_mul, zero_mul, add_zero]
  positivity

private theorem log_logAdditiveRecurrenceRatio_parentOffspring {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (β : ℝ) :
    Real.log (logAdditiveRecurrenceRatio 0 1 0 p β) =
      Real.log (∑ g : Fin 3, ∑ h : Fin 3,
        ibdPairLaw 0 1 0 p g h * Real.exp (β * ((g : ℕ) + (h : ℕ) : ℝ))) -
        2 * Real.log (∑ g : Fin 3, hweProb p g * Real.exp (β * (g : ℕ))) := by
  have hD := one_sub_add_mul_pos hp₀ hp₁ (Real.exp_pos β)
  have hN := one_sub_add_mul_pos hp₀ hp₁ (pow_pos (Real.exp_pos β) 2)
  rw [sum_ibdPairLaw_mul_exp, sum_hweProb_mul_exp, logAdditiveRecurrenceRatio_eq hD.ne']
  simp only [zero_add, one_mul, zero_mul, add_zero]
  rw [Real.log_div hN.ne' (by positivity), Real.log_mul hN.ne' (by positivity), Real.log_pow]
  push_cast
  ring

private theorem covariance_ibdPairLaw_parentOffspring (p : ℝ) :
    ∑ g : Fin 3, ∑ h : Fin 3, ibdPairLaw 0 1 0 p g h * ((g : ℕ) * (h : ℕ) : ℝ) -
      (∑ g : Fin 3, ∑ h : Fin 3, ibdPairLaw 0 1 0 p g h * (g : ℕ)) *
        (∑ g : Fin 3, ∑ h : Fin 3, ibdPairLaw 0 1 0 p g h * (h : ℕ)) = p * (1 - p) := by
  simp [Fin.sum_univ_three, ibdPairLaw]
  ring

private theorem isBigO_log_logAdditiveRecurrenceRatio_parentOffspring (p : ℝ) :
    (fun b => Real.log (logAdditiveRecurrenceRatio 0 1 0 p b) - p * (1 - p) * b ^ 2)
      =O[𝓝 0] fun b => b ^ 3 :=
  isBigO_log_logAdditiveRecurrenceRatio (by norm_num) (by norm_num) p

variable {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}

private theorem isBigO_log_prod_sub_half_variance [Fintype ι] {Q : ι → PMF (Bool × Bool)}
    {X : ι → Ω' → Bool × Bool}
    (hX : ∀ i, HasLaw (X i) (offspring (Q i)).toMeasure ν) (hind : iIndepFun X ν) :
    (fun b : ι → ℝ =>
        Real.log (∏ i, logAdditiveRecurrenceRatio 0 1 0 (gamete (Q i) true).toReal (b i)) -
          variance (fun ω => ∑ i, b i * (alleleCount (X i ω) : ℝ)) ν / 2)
      =O[𝓝 0] fun b => ‖b‖ ^ 3 := by
  have hloc : ∀ i ∈ (univ : Finset ι),
      (fun b : ι → ℝ =>
        Real.log (logAdditiveRecurrenceRatio 0 1 0 (gamete (Q i) true).toReal (b i)) -
          (gamete (Q i) true).toReal * (1 - (gamete (Q i) true).toReal) * b i ^ 2)
        =O[𝓝 0] fun b => ‖b‖ ^ 3 := by
    intro i _
    have htend : Tendsto (fun b : ι → ℝ => b i) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_apply i).tendsto (0 : ι → ℝ)
    refine ((isBigO_log_logAdditiveRecurrenceRatio_parentOffspring _).comp_tendsto
      htend).trans (IsBigO.of_bound 1 (Eventually.of_forall fun b => ?_))
    simp only [Function.comp_apply, norm_pow, one_mul, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm b i) 3
  refine (IsBigO.sum hloc).congr' (Eventually.of_forall fun b => ?_)
    (Eventually.of_forall fun b => rfl)
  simp only [Finset.sum_apply]
  rw [Real.log_prod fun i _ => (logAdditiveRecurrenceRatio_parentOffspring_pos
      ENNReal.toReal_nonneg (gamete_true_toReal_le_one (Q i)) (b i)).ne',
    variance_sum_alleleCount hX hind b univ, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

-- The penetrances `1/2`, `2/3`, `4/5` have odds `1`, `2`, `4`: the odds double per allele.
private theorem odds_oddsDoubling (g : Fin 3) :
    (![1 / 2, 2 / 3, 4 / 5] : Fin 3 → ℝ) g / (1 - (![1 / 2, 2 / 3, 4 / 5] : Fin 3 → ℝ) g) =
      2 ^ (g : ℕ) := by
  fin_cases g <;> norm_num

private theorem recurrenceRatio_oddsDoubling :
    recurrenceRatio (hweProb (1 / 2)) (ibdPairLaw 0 1 0 (1 / 2))
      (![1 / 2, 2 / 3, 4 / 5] : Fin 3 → ℝ) = 6322 / 6241 := by
  simp [recurrenceRatio, pairAffected, prevalence, Fin.sum_univ_three, ibdPairLaw]
  norm_num

private theorem lt_exp_log_two_sq_div_four : (6322 / 6241 : ℝ) < Real.exp (Real.log 2 ^ 2 / 4) := by
  have h2 : 1 / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this ⊢
    linarith
  have hexp := Real.add_one_le_exp (Real.log 2 ^ 2 / 4)
  nlinarith

end ParentOffspring

/-! ### The page's results -/

/-- **Bias correction, sign and selection of the proportion of familial relative risk explained.**
Let `V` be a finite set of variants with allele frequencies `0 < p_i < 1`, and let the estimates
`β̂_i = βhat i` of their per-allele log effects `β_i`, `i ∈ V`, be square-integrable random
variables on one probability space with mean `β_i` and variance `τ_i²` (standard error `τ_i`).
Write `Π̂(V) = proportionExplained p β̂ τ λ V` and `E` for the mean. Then:
1. `E[β̂_i²] = β_i² + τ_i²`, so `E[β̂_i²] / β_i² = 1 + (τ_i / β_i)²` when `β_i ≠ 0`, and the
   uncorrected sum has mean
   `E[∑_{i ∈ V} p_i · (1 - p_i) · β̂_i²] = ∑_{i ∈ V} p_i · (1 - p_i) · β_i² +
   ∑_{i ∈ V} p_i · (1 - p_i) · τ_i²`: it overstates `∑_{i ∈ V} p_i · (1 - p_i) · β_i²`, each
   term by the relative amount `(τ_i / β_i)²`, largest for effects small against their standard
   errors;
2. the corrected numerator has mean
   `E[∑_{i ∈ V} p_i · (1 - p_i) · (β̂_i² - τ_i²)] = ∑_{i ∈ V} p_i · (1 - p_i) · β_i²`, and for
   every real `λ`, `E[Π̂(V)] = (∑_{i ∈ V} p_i · (1 - p_i) · β_i²) / ln λ` (both are `0` when
   `ln λ = 0`, as `x / 0 = 0`);
3. for `λ > 1`, at every value `b` of the estimates, `Π̂(V) < 0` exactly when
   `∑_{i ∈ V} p_i · (1 - p_i) · b_i² < ∑_{i ∈ V} p_i · (1 - p_i) · τ_i²`; and for nonempty `V` the
   values of `Π̂(V)` over all `b` are exactly the reals at least
   `-(∑_{i ∈ V} p_i · (1 - p_i) · τ_i²) / ln λ`, so some exceed `1`, and some are negative once
   `τ_i ≠ 0` for some `i ∈ V`;
4. for `λ > 1`, measurable estimates and real thresholds `c_i`, the variants
   `S = {i ∈ V | β̂_i² > c_i}` selected by the same data (a test `|β̂_i| / τ_i > z` with `z ≥ 0`
   and `τ_i > 0` is `c_i = z² · τ_i²`) have
   `E[(∑_{i ∈ S} p_i · (1 - p_i) · β_i²) / ln λ] ≤ E[Π̂(S)]`, strictly when some `i ∈ V` is
   selected with probability strictly between `0` and `1`: the estimate inherits the winner's curse.

Source: K. Michailidou et al., Nature 551 (2017), Methods, give `Π̂` with the correction `-τ_i²`;
these properties are derived here. -/
theorem familialRelativeRisk_proportionExplained_estimate {V : Finset ι}
    {p β τ : ι → ℝ} (hp : ∀ i ∈ V, 0 < p i ∧ p i < 1) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {βhat : ι → Ω → ℝ}
    (hβhat : ∀ i ∈ V, MemLp (βhat i) 2 μ) (hmean : ∀ i ∈ V, μ[βhat i] = β i)
    (hvar : ∀ i ∈ V, variance (βhat i) μ = τ i ^ 2) (lam : ℝ) :
    ((∀ i ∈ V, μ[fun ω => βhat i ω ^ 2] = β i ^ 2 + τ i ^ 2) ∧
      (∀ i ∈ V, β i ≠ 0 → μ[fun ω => βhat i ω ^ 2] / β i ^ 2 = 1 + (τ i / β i) ^ 2) ∧
      μ[fun ω => ∑ i ∈ V, p i * (1 - p i) * βhat i ω ^ 2] =
        ∑ i ∈ V, p i * (1 - p i) * β i ^ 2 + ∑ i ∈ V, p i * (1 - p i) * τ i ^ 2) ∧
    (μ[fun ω => ∑ i ∈ V, p i * (1 - p i) * (βhat i ω ^ 2 - τ i ^ 2)] =
        ∑ i ∈ V, p i * (1 - p i) * β i ^ 2 ∧
      μ[fun ω => proportionExplained p (fun i => βhat i ω) τ lam V] =
        (∑ i ∈ V, p i * (1 - p i) * β i ^ 2) / Real.log lam) ∧
    (1 < lam →
      (∀ b : ι → ℝ, proportionExplained p b τ lam V < 0 ↔
        ∑ i ∈ V, p i * (1 - p i) * b i ^ 2 < ∑ i ∈ V, p i * (1 - p i) * τ i ^ 2) ∧
      (V.Nonempty → Set.range (fun b : ι → ℝ => proportionExplained p b τ lam V) =
        Set.Ici (-(∑ i ∈ V, p i * (1 - p i) * τ i ^ 2) / Real.log lam))) ∧
    ((∀ i ∈ V, Measurable (βhat i)) → 1 < lam → ∀ c : ι → ℝ,
      μ[fun ω => (∑ i ∈ V with c i < βhat i ω ^ 2, p i * (1 - p i) * β i ^ 2) /
          Real.log lam] ≤
        μ[fun ω => proportionExplained p (fun i => βhat i ω) τ lam
          {i ∈ V | c i < βhat i ω ^ 2}] ∧
      ((∃ j ∈ V, 0 < μ {ω | c j < βhat j ω ^ 2} ∧ μ {ω | c j < βhat j ω ^ 2} < 1) →
        μ[fun ω => (∑ i ∈ V with c i < βhat i ω ^ 2, p i * (1 - p i) * β i ^ 2) /
            Real.log lam] <
          μ[fun ω => proportionExplained p (fun i => βhat i ω) τ lam
            {i ∈ V | c i < βhat i ω ^ 2}])) := by
  have hp' : ∀ i ∈ V, 0 ≤ p i ∧ p i ≤ 1 := fun i hi => ⟨(hp i hi).1.le, (hp i hi).2.le⟩
  have hsq : ∀ i ∈ V, μ[fun ω => βhat i ω ^ 2] = β i ^ 2 + τ i ^ 2 := fun i hi =>
    integral_sq_of_variance (hβhat i hi) (hmean i hi) (hvar i hi)
  refine ⟨⟨hsq, fun i hi hβ => ?_, integral_sum_mul_sq p V hβhat hmean hvar⟩,
    ⟨integral_sum_mul_sq_sub_sq p V hβhat hmean hvar,
      integral_proportionExplained p V hβhat hmean hvar lam⟩,
    fun hlam => ⟨fun b => proportionExplained_neg_iff p b τ hlam V, fun ⟨j, hj⟩ =>
      range_proportionExplained τ hlam hp' ⟨j, hj, hp j hj⟩⟩,
    fun hβm hlam c => ?_⟩
  · rw [hsq i hi]
    field_simp
  · exact ⟨integral_proportionExplained_filter_le V hp' hβm hβhat hmean hvar hlam c,
      fun ⟨j, hj, h₀, h₁⟩ => integral_proportionExplained_filter_lt V hp' hβm hβhat hmean hvar
        hlam c ⟨j, hj, (hp j hj).1, (hp j hj).2, h₀, h₁⟩⟩

/-- **Log-risk score variance and log recurrence-risk ratio behind the proportion explained.**
For the proportion of familial relative risk explained by a set of variants, let finitely many
variants `i` have independent genotypes under a measure `ν`: the ordered genotype `X_i` has the
offspring law `offspring (Q i)` of random union of gametes of a parental genotype law `Q i` on
`Bool × Bool`, whose counted allele `true` has frequency `p_i` (so `0 ≤ p_i ≤ 1`), and
`G_i = alleleCount X_i ∈ {0, 1, 2}` is its number of copies of `true`. Then:
1. `G_i` has the Hardy–Weinberg law `hweProb p_i = ((1 - p_i)², 2 · p_i · (1 - p_i), p_i²)` and
   variance `2 · p_i · (1 - p_i)`;
2. for effects `β_i`, the log-risk score `∑_i β_i · G_i` (the polygenic score `polygenicScore β`
   of the genotypes when the variants are `Fin M`) has variance
   `∑_i 2 · p_i · (1 - p_i) · β_i²`, and for every finite set `V` of variants
   `∑_{i ∈ V} p_i · (1 - p_i) · β_i²` is half the variance of `∑_{i ∈ V} β_i · G_i`, the
   contribution of `V`;
3. for a parent and child, who share one allele identical by descent (`ibdPairLaw 0 1 0 p_i`), with
   conditionally independent outcomes and risk `e^(b · g)` at `g` counted alleles (any risk
   `c · e^(b · g)` with `c ≠ 0` gives the same ratio, by
   `recurrenceRatio_hweProb_ibdPairLaw_exp`), the log familial relative risk of locus `i`
   is `ln λ_i(b) = ln (logAdditiveRecurrenceRatio 0 1 0 p_i b) = ln E[e^(b · (H + H'))] -
   2 · ln E[e^(b · H)]`, where `E[e^(b · (H + H'))] = ∑_{g,h} J(g, h) · e^(b · (g + h))` for
   `J = ibdPairLaw 0 1 0 p_i` and `E[e^(b · H)] = ∑_g hweProb p_i g · e^(b · g)`; the covariance
   `∑_{g,h} J(g, h) · g · h - (∑_{g,h} J(g, h) · g) · (∑_{g,h} J(g, h) · h)` of the pair's
   genotypes is `p_i · (1 - p_i)`; and `ln λ_i(b) = p_i · (1 - p_i) · b² + O(b³)` as `b → 0`;
4. summed over the loci, `ln ∏_i λ_i(b_i) - Var(∑_i b_i · G_i) / 2 = O(‖b‖³)` as `b → 0`, with
   `‖b‖` the largest `|b_i|`; here `∏_i λ_i(b_i)` is the familial relative risk of the loci
   together under the hypotheses of `familialRelativeRisk_explained_logAdditive` (Risch's product
   formula), so the log of the part of the familial relative risk that the loci carry is half the
   variance of the log-risk score only to second order;
5. the relation is not exact: at one locus with `p = 1/2` and disease probabilities `1/2`, `2/3`,
   `4/5` at `0`, `1`, `2` counted alleles, whose odds `1`, `2`, `4` double per allele, a parent and
   child with conditionally independent outcomes have recurrence-risk ratio `6322/6241`, which is
   less than `exp((ln 2)² / 4) = exp(p · (1 - p) · (ln 2)²)`;
6. two variants that carry the same genotype `Y` (complete linkage disequilibrium), of law
   `offspring Q₀` whose counted allele has frequency `q`, with effects `a`, `b`, give a score
   `a · N + b · N`, where `N = alleleCount Y`, of variance
   `2 · q · (1 - q) · a² + 2 · q · (1 - q) · b² + 4 · q · (1 - q) · a · b`: their two
   contributions `2 · q · (1 - q) · a²` and `2 · q · (1 - q) · b²` do not add up to it unless
   `q · (1 - q) · a · b = 0`.

Here `β_i` and `b` are per-allele log relative risks, as in the frailty scale heritability
`∑_i 2 · p_i · (1 - p_i) · β_i²` of K. Michailidou et al., Nature 551 (2017), Methods, and the
recurrence-risk ratio is N. Risch's, Am. J. Hum. Genet. 46 (1990); the results are derived here. -/
theorem familialRelativeRisk_proportionExplained_model [Fintype ι] (V : Finset ι)
    {p : ι → ℝ} (β : ι → ℝ) {Q : ι → PMF (Bool × Bool)}
    (hp : ∀ i, (gamete (Q i) true).toReal = p i) {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {X : ι → Ω → Bool × Bool}
    (hX : ∀ i, HasLaw (X i) (offspring (Q i)).toMeasure ν) (hind : iIndepFun X ν) :
    ((∀ i (g : Fin 3), ν.real {ω | alleleCount (X i ω) = (g : ℕ)} = hweProb (p i) g) ∧
      ∀ i, variance (fun ω => (alleleCount (X i ω) : ℝ)) ν = 2 * p i * (1 - p i)) ∧
    (variance (fun ω => ∑ i, β i * (alleleCount (X i ω) : ℝ)) ν =
        ∑ i, 2 * p i * (1 - p i) * β i ^ 2 ∧
      ∑ i ∈ V, p i * (1 - p i) * β i ^ 2 =
        variance (fun ω => ∑ i ∈ V, β i * (alleleCount (X i ω) : ℝ)) ν / 2) ∧
    ((∀ i (b : ℝ), Real.log (logAdditiveRecurrenceRatio 0 1 0 (p i) b) =
        Real.log (∑ g : Fin 3, ∑ h : Fin 3,
          ibdPairLaw 0 1 0 (p i) g h * Real.exp (b * ((g : ℕ) + (h : ℕ) : ℝ))) -
          2 * Real.log (∑ g : Fin 3, hweProb (p i) g * Real.exp (b * (g : ℕ)))) ∧
      (∀ i, ∑ g : Fin 3, ∑ h : Fin 3, ibdPairLaw 0 1 0 (p i) g h * ((g : ℕ) * (h : ℕ) : ℝ) -
        (∑ g : Fin 3, ∑ h : Fin 3, ibdPairLaw 0 1 0 (p i) g h * (g : ℕ)) *
          (∑ g : Fin 3, ∑ h : Fin 3, ibdPairLaw 0 1 0 (p i) g h * (h : ℕ)) = p i * (1 - p i)) ∧
      ∀ i, (fun b => Real.log (logAdditiveRecurrenceRatio 0 1 0 (p i) b) -
        p i * (1 - p i) * b ^ 2) =O[𝓝 0] fun b => b ^ 3) ∧
    (fun b : ι → ℝ => Real.log (∏ i, logAdditiveRecurrenceRatio 0 1 0 (p i) (b i)) -
        variance (fun ω => ∑ i, b i * (alleleCount (X i ω) : ℝ)) ν / 2)
      =O[𝓝 0] (fun b => ‖b‖ ^ 3) ∧
    ((∀ g : Fin 3, (![1 / 2, 2 / 3, 4 / 5] : Fin 3 → ℝ) g /
        (1 - (![1 / 2, 2 / 3, 4 / 5] : Fin 3 → ℝ) g) = 2 ^ (g : ℕ)) ∧
      recurrenceRatio (hweProb (1 / 2)) (ibdPairLaw 0 1 0 (1 / 2))
        (![1 / 2, 2 / 3, 4 / 5] : Fin 3 → ℝ) = 6322 / 6241 ∧
      (6322 / 6241 : ℝ) < Real.exp (Real.log 2 ^ 2 / 4)) ∧
    (∀ (Q₀ : PMF (Bool × Bool)) (Y : Ω → Bool × Bool), HasLaw Y (offspring Q₀).toMeasure ν →
      ∀ a b : ℝ, variance (fun ω => a * (alleleCount (Y ω) : ℝ) +
          b * (alleleCount (Y ω) : ℝ)) ν =
        2 * (gamete Q₀ true).toReal * (1 - (gamete Q₀ true).toReal) * a ^ 2 +
          2 * (gamete Q₀ true).toReal * (1 - (gamete Q₀ true).toReal) * b ^ 2 +
          4 * (gamete Q₀ true).toReal * (1 - (gamete Q₀ true).toReal) * a * b) := by
  obtain rfl : p = fun i => (gamete (Q i) true).toReal := funext fun i => (hp i).symm
  have hp₀ : ∀ i, 0 ≤ (gamete (Q i) true).toReal := fun i => ENNReal.toReal_nonneg
  have hp₁ : ∀ i, (gamete (Q i) true).toReal ≤ 1 := fun i => gamete_true_toReal_le_one (Q i)
  refine ⟨⟨fun i g => measureReal_alleleCount (hX i) g, fun i => variance_alleleCount (hX i)⟩,
    ⟨?_, ?_⟩, ⟨fun i b => log_logAdditiveRecurrenceRatio_parentOffspring (hp₀ i) (hp₁ i) b,
      fun i => covariance_ibdPairLaw_parentOffspring _,
      fun i => isBigO_log_logAdditiveRecurrenceRatio_parentOffspring _⟩,
    isBigO_log_prod_sub_half_variance hX hind,
    ⟨odds_oddsDoubling, recurrenceRatio_oddsDoubling, lt_exp_log_two_sq_div_four⟩,
    fun Q₀ Y hY a b => variance_mul_add_mul_alleleCount hY a b⟩
  · exact (variance_sum_alleleCount hX hind β univ)
  · rw [variance_sum_alleleCount hX hind β V, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

end Domains.Biology.StatisticalGenetics.FamilialRelativeRiskExplained
