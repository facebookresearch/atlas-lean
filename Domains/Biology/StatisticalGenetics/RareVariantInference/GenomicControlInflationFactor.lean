/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.RareVariantInference.GenomicControl
public import MathlibExt.Probability.Distributions.ChiSquareMedian
public import MathlibExt.Probability.Statistics.MetaAnalysis
public import MathlibExt.Probability.Statistics.MidpointMedian

import Mathlib.Probability.StrongLaw

/-!
# The genomic control inflation factor

A genome-wide association scan produces 1-df statistics `T_k`, the squared z-scores of the
allelic effects, at a finite set `s` of markers. In the common-inflation model
(`CommonInflationModel`) every null score `Z_k` has law `𝒩(0, λ)` for one factor `λ > 0`, so a
null statistic `Z_k²` has law `λ · χ²₁`, the image of `χ²₁` under `x ↦ λ · x`. The genomic
control estimate of `λ` is the median ratio

  `λ̂ = median(T_k : k ∈ s) / m₁`,  `m₁ = (Φ⁻¹(3/4))²`,

where `Φ⁻¹` is the standard normal quantile (`cdfQuantile (gaussianReal 0 1)`) and the median is
the midpoint median `Multiset.midpointMedian`: the middle value for an odd number of markers, the
average of the two middle values for an even number, and `0` for no markers. Here `m₁` is the
median of `χ²₁` (`ProbabilityTheory.isMedian_chiSquareMeasure_one_iff`), and
`0.4549 < m₁ < 0.4550` (`ProbabilityTheory.cdfQuantile_three_quarters_sq_mem_Ioo`).

## Main definitions

* `gcInflationFactor G μ s ω`: the genomic control inflation factor `λ̂` of a scan whose z-scores
  are the null scores of the common-inflation model `G` plus association signals `μ`, at the
  sample point `ω`. Its value is the median ratio `medianRatio s T` of the statistics
  `T_k = (Z_k + μ_k)²` (`gcInflationFactor_eq_medianRatio`); the deterministic results below are
  stated for `medianRatio`, an undocumented helper, so they hold for any statistics.

## Main results

* `hasLaw_sq_and_isMedian_iff`: the statistic `Z_j²` of every marker has law `λ · χ²₁`, whose only
  median is `λ · m₁`.
* `ae_gcInflationFactor_pos`: if fewer than half of the markers of `s` carry a signal (in
  particular, if `s` is nonempty and none does), then `λ̂ > 0` almost surely.
* `midpointMedian_div_gcInflationFactor`: if `λ̂ ≠ 0`, the corrected statistics `T_k / λ̂` have
  median exactly `m₁`, hence median ratio `1`.
* `ae_tendsto_gcInflationFactor`: if the markers are the natural numbers, the null scores are
  pairwise independent and the signals vanish outside a set of markers of density zero, then `λ̂`
  of the markers `0, …, n - 1` tends to `λ` almost surely.
* `medianRatio_const_mul`: for every real `c`, multiplying every statistic by `c` multiplies `λ̂`
  by `c`.
* `div_medianRatio_eq`: for `T_k = β̂_k² / V_k`, `T_k / λ̂ = β̂_k² / (λ̂ · V_k)`: dividing the
  statistics by `λ̂` is inflating the variances by `λ̂`; likewise for the factor `max(λ̂, 1)`,
  which never enlarges a statistic with a nonnegative variance.
* `midpointMedian_classwise`: correcting each marker of a study by the factor of its own class
  (directly genotyped or imputed), computed from that class's markers only, leaves every class
  with nonzero factor at median `m₁`.
* `ivwStat_mul_medianRatio`: dividing inverse-variance meta-analysis statistics by their own
  median ratio, when it is nonzero, is inflating every study's variance by it; the combined
  estimates do not change, and the corrected statistics have median ratio `1`.

The declarations live in the namespace
`Domains.Biology.StatisticalGenetics.GenomicControlInflationFactor` and refer to the
common-inflation model by its existing names.

Mägi and Morris divide the median by `0.456`, the value they give for the median of the
statistics under the null hypothesis; `m₁` here is the exact median of `χ²₁`, which is below
`0.4550`.

## References

* R. Mägi and A. P. Morris, *GWAMA: software for genome-wide association meta-analysis*, BMC
  Bioinformatics 11 (2010), 288, Implementation, "Correcting for population structure".
* B. Devlin and K. Roeder, *Genomic control for association studies*, Biometrics 55 (1999),
  997–1004.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Statistics Filter
  MathlibExt.Biology.StatisticalGenetics.RareVariantInference.GenomicControl
open scoped NNReal Topology

namespace Domains.Biology.StatisticalGenetics.GenomicControlInflationFactor

variable {ι : Type*}

/-! ### The median ratio -/

/- The median ratio `median(T_k : k ∈ s) / (Φ⁻¹(3/4))²` of the statistics `T` at the markers of
`s`, with the midpoint median (`0` for no markers). It is the value of the documented
`gcInflationFactor` (`gcInflationFactor_eq_medianRatio`). -/
noncomputable def medianRatio (s : Finset ι) (T : ι → ℝ) : ℝ :=
  (s.val.map T).midpointMedian / cdfQuantile (gaussianReal 0 1) (3 / 4) ^ 2

/-- The median `(Φ⁻¹(3/4))²` of `χ²₁` is positive. -/
private theorem chiSqOneMedian_pos : 0 < cdfQuantile (gaussianReal 0 1) (3 / 4) ^ 2 :=
  pow_pos (cdfQuantile_gaussianReal_pos ⟨by norm_num, by norm_num⟩) 2

-- The median ratio depends only on the statistics of the markers of `s`.
theorem medianRatio_congr {s : Finset ι} {T T' : ι → ℝ} (h : ∀ k ∈ s, T k = T' k) :
    medianRatio s T = medianRatio s T' := by
  unfold medianRatio
  rw [Multiset.map_congr rfl fun k hk => h k (Finset.mem_def.2 hk)]

/-- **The median ratio is scale-equivariant.** For every finite set `s` of markers, statistics
`T` and real `c`, multiplying every statistic by `c` multiplies the median ratio by `c`:
`median(c · T_k : k ∈ s) / m₁ = c · (median(T_k : k ∈ s) / m₁)`, where the median is the
midpoint median (`0` for no markers) and `m₁ = (Φ⁻¹(3/4))²`. So a common inflation
`T_k = λ · U_k` of all statistics multiplies the estimate computed from the `U_k` by `λ`. -/
theorem medianRatio_const_mul (s : Finset ι) (T : ι → ℝ) (c : ℝ) :
    medianRatio s (fun k => c * T k) = c * medianRatio s T := by
  have hmap : (s.val.map fun k => c * T k) = (s.val.map T).map (c * ·) := by
    rw [Multiset.map_map]
    rfl
  unfold medianRatio
  rw [hmap, Multiset.midpointMedian_map_mul, mul_div_assoc]

/- If the median ratio `λ̂` of the statistics `T_k`, `k ∈ s`, is nonzero, the statistics `T_k / λ̂`
have midpoint median exactly `m₁ = (Φ⁻¹(3/4))²`, so their own median ratio is `1`. The documented
form for the genomic control inflation factor is `midpointMedian_div_gcInflationFactor`. -/
theorem midpointMedian_div_medianRatio (s : Finset ι) {T : ι → ℝ} (h : medianRatio s T ≠ 0) :
    (s.val.map fun k => T k / medianRatio s T).midpointMedian =
        cdfQuantile (gaussianReal 0 1) (3 / 4) ^ 2 ∧
      medianRatio s (fun k => T k / medianRatio s T) = 1 := by
  set m := cdfQuantile (gaussianReal 0 1) (3 / 4) ^ 2 with hm_def
  have hm : 0 < m := chiSqOneMedian_pos
  set M := (s.val.map T).midpointMedian with hM
  have hL : medianRatio s T = M / m := rfl
  have hM0 : M ≠ 0 := by
    rw [hL] at h
    exact left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at h)
  have hmap : (s.val.map fun k => T k / medianRatio s T) = (s.val.map T).map ((M / m)⁻¹ * ·) := by
    rw [Multiset.map_map, hL]
    congr 1
    funext k
    simp only [Function.comp_apply, div_eq_inv_mul]
  have hmed : (s.val.map fun k => T k / medianRatio s T).midpointMedian = m := by
    rw [hmap, Multiset.midpointMedian_map_mul, ← hM]
    field_simp
  refine ⟨hmed, ?_⟩
  change (s.val.map fun k => T k / medianRatio s T).midpointMedian / m = 1
  rw [hmed, div_self hm.ne']

/-- **Inflating the variances is dividing the statistics.** Let effect estimates `β̂_j` with
variances `V_j` give the 1-df statistics `T_j = β̂_j² / V_j`, and let
`λ̂ = median(T_j : j ∈ s) / m₁` be their median ratio over the markers of a finite set `s`, with
the midpoint median and `m₁ = (Φ⁻¹(3/4))²`. For every marker `k`, dividing its statistic by `λ̂`
gives the statistic of the inflated variance, `T_k / λ̂ = β̂_k² / (λ̂ · V_k)`. The same holds for
the floored factor `max(λ̂, 1)`: `T_k / max(λ̂, 1) = β̂_k² / (max(λ̂, 1) · V_k)`, and if
`V_k ≥ 0` then `T_k / max(λ̂, 1) ≤ T_k`. -/
theorem div_medianRatio_eq (s : Finset ι) {T β V : ι → ℝ} (hT : ∀ j, T j = β j ^ 2 / V j)
    (k : ι) :
    T k / medianRatio s T = β k ^ 2 / (medianRatio s T * V k) ∧
      T k / max (medianRatio s T) 1 = β k ^ 2 / (max (medianRatio s T) 1 * V k) ∧
      (0 ≤ V k → T k / max (medianRatio s T) 1 ≤ T k) := by
  refine ⟨by rw [hT k, div_div, mul_comm], by rw [hT k, div_div, mul_comm], fun hV => ?_⟩
  exact div_le_self (by rw [hT k]; positivity) (le_max_right _ _)

/-! ### The estimate of a scan in the common-inflation model -/

section Model

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Genomic control inflation factor.** Let `G` be a common-inflation model on a measure
space `(Ω, P)`: each marker `k` has a null score `Z_k` (`G.score k`) with law `𝒩(0, λ)` under
`P`, for one factor `λ > 0` (`G.lam`). A genome-wide association scan observes at the markers `k`
of a finite set `s` the 1-df statistics `T_k = (Z_k + μ_k)²`, the squared z-scores, where `μ_k`
is the association signal of marker `k`, a real function on `Ω`; at a null marker `μ_k = 0`, and
its statistic `Z_k²` has law `λ · χ²₁`. At a sample point `ω`, the genomic control inflation
factor is the median ratio

$$\hat\lambda(\omega) = \frac{\operatorname{median}(T_k(\omega) : k \in s)}{m_1},
\qquad m_1 = \bigl(\Phi^{-1}(3/4)\bigr)^2,$$

where `Φ⁻¹` is the standard normal quantile function (`cdfQuantile (gaussianReal 0 1)`), `m₁` is
the median of `χ²₁` (`ProbabilityTheory.isMedian_chiSquareMeasure_one_iff`), with
`0.4549 < m₁ < 0.4550` (`ProbabilityTheory.cdfQuantile_three_quarters_sq_mem_Ioo`), and the
median is the midpoint median (`Multiset.midpointMedian`): the middle statistic for an odd number
of markers, the average of the two middle statistics for an even number, counting repeated
values, and `0` when `s` is empty, so that then `λ̂ = 0`.

Genomic control divides each statistic by `λ̂`, which is the same as inflating each
effect-estimate variance by `λ̂` (`div_medianRatio_eq`). Mägi and Morris (2010), Implementation,
"Correcting for population structure", divide the median of the statistics by `0.456`, the value
they give for it under the null hypothesis, and apply the factor to each study, separately for
directly genotyped and imputed markers (`midpointMedian_classwise`), and to the meta-analysis
statistics (`ivwStat_mul_medianRatio`). -/
noncomputable def gcInflationFactor (G : CommonInflationModel P ι) (μ : ι → Ω → ℝ)
    (s : Finset ι) (ω : Ω) : ℝ :=
  medianRatio s fun k => (G.score k ω + μ k ω) ^ 2

-- The genomic control inflation factor is the median ratio of the scan's statistics.
theorem gcInflationFactor_eq_medianRatio (G : CommonInflationModel P ι) (μ : ι → Ω → ℝ)
    (s : Finset ι) (ω : Ω) :
    gcInflationFactor G μ s ω = medianRatio s fun k => (G.score k ω + μ k ω) ^ 2 :=
  rfl

/-- Pushing a law on `ℝ` forward by `x ↦ c · x`, `c > 0`, rescales the lower half-lines. -/
private theorem measureReal_map_mul_Iic {c : ℝ} (hc : 0 < c) (ν : Measure ℝ) (a : ℝ) :
    (ν.map (c * ·)).real (Set.Iic a) = ν.real (Set.Iic (a / c)) := by
  rw [map_measureReal_apply (measurable_const_mul c) measurableSet_Iic]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_Iic]
  rw [le_div_iff₀ hc, mul_comm]

/-- Pushing a law on `ℝ` forward by `x ↦ c · x`, `c > 0`, rescales the upper half-lines. -/
private theorem measureReal_map_mul_Ici {c : ℝ} (hc : 0 < c) (ν : Measure ℝ) (a : ℝ) :
    (ν.map (c * ·)).real (Set.Ici a) = ν.real (Set.Ici (a / c)) := by
  rw [map_measureReal_apply (measurable_const_mul c) measurableSet_Ici]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_Ici]
  rw [div_le_iff₀ hc, mul_comm]

/-- The 1-df statistic `Z_j²` of a common-inflation model has law `λ · χ²₁`. -/
private theorem hasLaw_score_sq (G : CommonInflationModel P ι) (j : ι) :
    HasLaw (fun ω => G.score j ω ^ 2) ((chiSquareMeasure 1).map ((G.lam : ℝ) * ·)) P := by
  have h := (hasLaw_map (P := chiSquareMeasure 1)
    (measurable_const_mul (G.lam : ℝ)).aemeasurable).comp (G.hasLaw_sq_div j)
  convert h using 1
  funext ω
  simp only [Function.comp_apply]
  field_simp [G.lam_pos.ne']

/-- **The null law `λ · χ²₁` has median `λ · m₁`.** In a common-inflation model with factor `λ`,
the 1-df statistic `Z_j²` of every marker `j` has law `λ · χ²₁`, the image of `χ²₁` under
`x ↦ λ · x`, and a real number `m` is a median of that law if and only if `m = λ · m₁`, with
`m₁ = (Φ⁻¹(3/4))²`. So the null law has exactly one median, and dividing it by `m₁` gives
`λ`. -/
theorem hasLaw_sq_and_isMedian_iff (G : CommonInflationModel P ι) (j : ι) (m : ℝ) :
    HasLaw (fun ω => G.score j ω ^ 2) ((chiSquareMeasure 1).map (fun x => (G.lam : ℝ) * x)) P ∧
      (IsMedian (P.map fun ω => G.score j ω ^ 2) m ↔
        m = G.lam * cdfQuantile (gaussianReal 0 1) (3 / 4) ^ 2) := by
  have hlam := G.lam_pos
  refine ⟨hasLaw_score_sq G j, ?_⟩
  have hiff : IsMedian (P.map fun ω => G.score j ω ^ 2) m ↔
      IsMedian (chiSquareMeasure 1) (m / G.lam) := by
    rw [(hasLaw_score_sq G j).map_eq]
    simp only [IsMedian, measureReal_map_mul_Iic hlam, measureReal_map_mul_Ici hlam]
  rw [hiff, isMedian_chiSquareMeasure_one_iff, div_eq_iff hlam.ne', mul_comm]

/-- **The estimate is almost surely positive when fewer than half of the markers carry a
signal.** In a common-inflation model with null scores `Z_k ∼ 𝒩(0, λ)`, let `s` be a finite set
of markers with statistics `T_k = (Z_k + μ_k)²`, and let `A` be a set of markers such that every
marker of `s` outside `A` carries no signal (`μ_k = 0`) and fewer than half of the markers of `s`
lie in `A` (`2 · #{k ∈ s | k ∈ A} < #s`); with `A` empty, this asks only that `s` be nonempty.
Then the genomic control inflation factor `λ̂ = median(T_k : k ∈ s) / m₁` is positive at
`P`-almost every sample point: every null score is almost surely nonzero, since `𝒩(0, λ)` with
`λ > 0` has no atoms, so more than half of the statistics are positive. -/
theorem ae_gcInflationFactor_pos (G : CommonInflationModel P ι)
    {μ : ι → Ω → ℝ} {s : Finset ι} (A : Set ι) [DecidablePred (· ∈ A)]
    (hμ : ∀ k ∈ s, k ∉ A → μ k = 0) (hA : 2 * (s.filter (· ∈ A)).card < s.card) :
    ∀ᵐ ω ∂P, 0 < gcInflationFactor G μ s ω := by
  have h0 (k : ι) : ∀ᵐ ω ∂P, G.score k ω ≠ 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) G.lam_ne_zero
    rw [ae_iff]
    simp only [ne_eq, not_not]
    rw [(G.hasLaw_score k).measure_eq (p := fun x => x = 0) (measurableSet_singleton 0)]
    exact measure_singleton 0
  filter_upwards [(Filter.eventually_all_finset s).2 fun k _ => h0 k] with ω hω
  set T : ι → ℝ := fun k => (G.score k ω + μ k ω) ^ 2 with hT
  have hsub : (s.filter fun k => T k ≤ 0) ⊆ s.filter (· ∈ A) := by
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    by_contra hkA
    have hpos : 0 < T k := by
      rw [hT]
      simp only [hμ k hk.1 hkA, Pi.zero_apply, add_zero]
      exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (hω k hk.1)).symm
    exact absurd hk.2 (not_le.2 hpos)
  have hfilter : ((s.val.map T).filter (· ≤ 0)).card = (s.filter fun k => T k ≤ 0).card := by
    rw [Multiset.filter_map, Multiset.card_map]
    rfl
  refine div_pos (Multiset.midpointMedian_pos ?_) chiSqOneMedian_pos
  rw [hfilter, Multiset.card_map]
  have := Finset.card_le_card hsub
  change 2 * (s.filter fun k => T k ≤ 0).card < s.card
  omega

/-- **Corrected statistics have the null median.** In a common-inflation model with null scores
`Z_k ∼ 𝒩(0, λ)`, let a scan observe the statistics `T_k = (Z_k + μ_k)²` at the markers of a
finite set `s`, and let `λ̂ = median(T_k : k ∈ s) / m₁` be its genomic control inflation factor
at a sample point `ω`, with the midpoint median and `m₁ = (Φ⁻¹(3/4))²`, the median of `χ²₁`. If
`λ̂ ≠ 0`, then the genomic control statistics `T_k / λ̂` have midpoint median exactly `m₁`, so
their own median ratio, `median(T_k / λ̂ : k ∈ s) / m₁`, is `1`: correcting them a second time
changes nothing. -/
theorem midpointMedian_div_gcInflationFactor (G : CommonInflationModel P ι) (μ : ι → Ω → ℝ)
    (s : Finset ι) (ω : Ω) (h : gcInflationFactor G μ s ω ≠ 0) :
    (s.val.map fun k => (G.score k ω + μ k ω) ^ 2 / gcInflationFactor G μ s ω).midpointMedian =
        cdfQuantile (gaussianReal 0 1) (3 / 4) ^ 2 ∧
      medianRatio s (fun k => (G.score k ω + μ k ω) ^ 2 / gcInflationFactor G μ s ω) = 1 :=
  midpointMedian_div_medianRatio (T := fun k => (G.score k ω + μ k ω) ^ 2) s h

/-! ### Consistency -/

/-- The strong law of large numbers for the null statistics: the fraction of the markers
`0, …, n - 1` whose null statistic is at most `a` tends to `P(λ · χ²₁ ≤ a)` almost surely. -/
private theorem ae_tendsto_card_score_sq_le (G : CommonInflationModel P ℕ)
    (hind : Pairwise fun i j => IndepFun (G.score i) (G.score j) P) (a : ℝ) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ => (((Finset.range n).filter fun k => G.score k ω ^ 2 ≤ a).card : ℝ) / n)
      atTop (𝓝 (cdf (chiSquareMeasure 1) (a / G.lam))) := by
  have := (G.hasLaw_score 0).isProbabilityMeasure
  have := isProbabilityMeasure_chiSquareMeasure (p := 1) one_pos
  set ψ : ℝ → ℝ := fun x => if x ^ 2 ≤ a then 1 else 0 with hψ
  have hψm : Measurable ψ :=
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
      measurable_const
  set X : ℕ → Ω → ℝ := fun k => ψ ∘ G.score k with hX
  have hident (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    IdentDistrib.comp ⟨(G.hasLaw_score i).aemeasurable, (G.hasLaw_score 0).aemeasurable,
      (G.hasLaw_score i).map_eq.trans (G.hasLaw_score 0).map_eq.symm⟩ hψm
  have hindX : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) X) := fun i j hij =>
    (hind hij).comp hψm hψm
  have hint : Integrable (X 0) P := by
    refine Integrable.of_mem_Icc 0 1 (hψm.comp_aemeasurable (G.hasLaw_score 0).aemeasurable)
      (ae_of_all _ fun ω => ?_)
    simp only [hX, hψ, Function.comp_apply]
    split_ifs <;> norm_num
  have hE : P[X 0] = cdf (chiSquareMeasure 1) (a / G.lam) := by
    have hX0 : X 0 = (Set.Iic a).indicator (1 : ℝ → ℝ) ∘ fun ω => G.score 0 ω ^ 2 := by
      funext ω
      simp [hX, hψ, Set.indicator_apply]
    rw [hX0, (hasLaw_score_sq G 0).integral_comp
      ((stronglyMeasurable_one.indicator measurableSet_Iic).aestronglyMeasurable),
      integral_indicator_one measurableSet_Iic, measureReal_map_mul_Iic G.lam_pos, cdf_eq_real]
  filter_upwards [strong_law_ae_real X hint hindX hident] with ω hω
  rw [← hE]
  refine hω.congr fun n => ?_
  congr 1
  simp [hX, hψ]

/-- Changing the statistics of a set of markers of density zero does not change the limit of
the fraction of statistics at most `a`. -/
private theorem tendsto_card_sq_le_of_sparse (G : CommonInflationModel P ℕ) {μ : ℕ → Ω → ℝ}
    (A : Set ℕ) [DecidablePred (· ∈ A)] (hμ : ∀ k ∉ A, μ k = 0)
    (hA : Tendsto (fun n : ℕ => (((Finset.range n).filter (· ∈ A)).card : ℝ) / n) atTop (𝓝 0))
    (ω : Ω) (a L : ℝ)
    (h : Tendsto
      (fun n : ℕ => (((Finset.range n).filter fun k => G.score k ω ^ 2 ≤ a).card : ℝ) / n)
      atTop (𝓝 L)) :
    Tendsto
      (fun n : ℕ =>
        (((Finset.range n).filter fun k => (G.score k ω + μ k ω) ^ 2 ≤ a).card : ℝ) / n)
      atTop (𝓝 L) := by
  set S := fun n : ℕ => (Finset.range n).filter fun k => (G.score k ω + μ k ω) ^ 2 ≤ a
  set N := fun n : ℕ => (Finset.range n).filter fun k => G.score k ω ^ 2 ≤ a
  set B := fun n : ℕ => (Finset.range n).filter (· ∈ A)
  have hsame (k : ℕ) (hk : k ∉ A) : (G.score k ω + μ k ω) ^ 2 = G.score k ω ^ 2 := by
    rw [hμ k hk, Pi.zero_apply, add_zero]
  have h1 (n : ℕ) : (S n).card ≤ (N n).card + (B n).card := by
    refine (Finset.card_le_card fun k hk => ?_).trans (Finset.card_union_le _ _)
    simp only [S, N, B, Finset.mem_union, Finset.mem_filter] at hk ⊢
    by_cases hkA : k ∈ A
    · exact Or.inr ⟨hk.1, hkA⟩
    · exact Or.inl ⟨hk.1, hsame k hkA ▸ hk.2⟩
  have h2 (n : ℕ) : (N n).card ≤ (S n).card + (B n).card := by
    refine (Finset.card_le_card fun k hk => ?_).trans (Finset.card_union_le _ _)
    simp only [S, N, B, Finset.mem_union, Finset.mem_filter] at hk ⊢
    by_cases hkA : k ∈ A
    · exact Or.inr ⟨hk.1, hkA⟩
    · exact Or.inl ⟨hk.1, (hsame k hkA).symm ▸ hk.2⟩
  have hdiff : Tendsto (fun n : ℕ => ((S n).card : ℝ) / n - ((N n).card : ℝ) / n) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hA
    rw [← sub_div, norm_div, Real.norm_natCast, Real.norm_eq_abs]
    refine div_le_div_of_nonneg_right (abs_sub_le_iff.2 ⟨?_, ?_⟩) (Nat.cast_nonneg n)
    · have := h1 n
      have : ((S n).card : ℝ) ≤ (N n).card + (B n).card := by exact_mod_cast this
      linarith
    · have := h2 n
      have : ((N n).card : ℝ) ≤ (S n).card + (B n).card := by exact_mod_cast this
      linarith
  have := h.add hdiff
  rw [add_zero] at this
  exact this.congr fun n => by ring

/-- **Consistency of the genomic control inflation factor.** Let `G` be a common-inflation model
whose markers are the natural numbers and whose null scores `Z_k ∼ 𝒩(0, λ)` are pairwise
independent, let the statistics be `T_k = (Z_k + μ_k)²`, and let the association signals `μ_k`
vanish outside a set `A` of markers of density zero: `μ_k = 0` for every `k ∉ A`, and the
fraction of the markers `0, …, n - 1` that lie in `A` tends to `0`. Then for `P`-almost every
sample point, the genomic control inflation factor `λ̂_n` of the markers `0, …, n - 1` tends to
`λ` as `n → ∞`; equivalently, the median of `T_0, …, T_{n-1}` tends to `λ · m₁`, the median of
the null law `λ · χ²₁`. -/
theorem ae_tendsto_gcInflationFactor (G : CommonInflationModel P ℕ)
    (hind : Pairwise fun i j => IndepFun (G.score i) (G.score j) P) {μ : ℕ → Ω → ℝ}
    (A : Set ℕ) [DecidablePred (· ∈ A)] (hμ : ∀ k ∉ A, μ k = 0)
    (hA : Tendsto (fun n : ℕ => (((Finset.range n).filter (· ∈ A)).card : ℝ) / n) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => gcInflationFactor G μ (Finset.range n) ω) atTop (𝓝 G.lam) := by
  set m₁ := cdfQuantile (gaussianReal 0 1) (3 / 4) ^ 2 with hm₁_def
  have hm₁ : 0 < m₁ := chiSqOneMedian_pos
  have hlam := G.lam_pos
  have hF : cdf (chiSquareMeasure 1) m₁ = 1 / 2 := cdf_chiSquareMeasure_one_sq_cdfQuantile
  have key (j : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      |gcInflationFactor G μ (Finset.range n) ω - G.lam| ≤ 1 / (j + 1) := by
    set δ : ℝ := m₁ / (j + 1) with hδ_def
    have hδ : 0 < δ := by positivity
    set a := G.lam * m₁ - δ with ha_def
    set b := G.lam * m₁ + δ with hb_def
    have hFa : cdf (chiSquareMeasure 1) (a / G.lam) < 1 / 2 := by
      have hlt : a / G.lam < m₁ := by
        rw [div_lt_iff₀ hlam]
        linarith
      rcases lt_or_ge (a / G.lam) 0 with hneg | hnn
      · rw [cdf_chiSquareMeasure_one_of_neg hneg]
        norm_num
      · rw [← hF]
        exact strictMonoOn_cdf_chiSquareMeasure_one hnn (sq_nonneg _) hlt
    have hFb : 1 / 2 < cdf (chiSquareMeasure 1) (b / G.lam) := by
      have hlt : m₁ < b / G.lam := by
        rw [lt_div_iff₀ hlam]
        linarith
      rw [← hF]
      exact strictMonoOn_cdf_chiSquareMeasure_one (sq_nonneg _) (hm₁.le.trans hlt.le) hlt
    filter_upwards [ae_tendsto_card_score_sq_le G hind a, ae_tendsto_card_score_sq_le G hind b]
      with ω ha hb
    have ha' := tendsto_card_sq_le_of_sparse G A hμ hA ω a _ ha
    have hb' := tendsto_card_sq_le_of_sparse G A hμ hA ω b _ hb
    filter_upwards [ha'.eventually (gt_mem_nhds hFa), hb'.eventually (lt_mem_nhds hFb),
      eventually_ge_atTop 1] with n hna hnb hn1
    set T : ℕ → ℝ := fun k => (G.score k ω + μ k ω) ^ 2 with hT
    have hn : (0 : ℝ) < n := by exact_mod_cast hn1
    have hfilter (c : ℝ) : (((Finset.range n).val.map T).filter (· ≤ c)).card =
        ((Finset.range n).filter fun k => T k ≤ c).card := by
      rw [Multiset.filter_map, Multiset.card_map]
      rfl
    have hcard : Multiset.card ((Finset.range n).val.map T) = n := by simp
    have h2a : 2 * ((Finset.range n).filter fun k => T k ≤ a).card < n := by
      have := (div_lt_iff₀ hn).1 hna
      have : (2 * ((Finset.range n).filter fun k => T k ≤ a).card : ℝ) < n := by
        linarith
      exact_mod_cast this
    have h2b : n < 2 * ((Finset.range n).filter fun k => T k ≤ b).card := by
      have := (lt_div_iff₀ hn).1 hnb
      have : (n : ℝ) < 2 * ((Finset.range n).filter fun k => T k ≤ b).card := by
        linarith
      exact_mod_cast this
    have hmem := Multiset.midpointMedian_mem_Ioc (s := (Finset.range n).val.map T) (a := a)
      (b := b) (by rw [hfilter, hcard]; exact h2a) (by rw [hfilter, hcard]; exact h2b)
    have hval : gcInflationFactor G μ (Finset.range n) ω =
        ((Finset.range n).val.map T).midpointMedian / m₁ := rfl
    have hlow : a / m₁ = G.lam - 1 / (j + 1) := by
      rw [ha_def, hδ_def]
      field_simp
    have hhigh : b / m₁ = G.lam + 1 / (j + 1) := by
      rw [hb_def, hδ_def]
      field_simp
    have h1 : a / m₁ < ((Finset.range n).val.map T).midpointMedian / m₁ :=
      div_lt_div_of_pos_right hmem.1 hm₁
    have h2 : ((Finset.range n).val.map T).midpointMedian / m₁ ≤ b / m₁ :=
      div_le_div_of_nonneg_right hmem.2 hm₁.le
    rw [hval, abs_sub_le_iff]
    constructor <;> linarith
  filter_upwards [ae_all_iff.2 key] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hω j)
  exact ⟨N, fun n hn => by rw [Real.dist_eq]; exact (hN n hn).trans_lt hj⟩

end Model

/-! ### Use in a meta-analysis -/

/-- **Class-wise genomic control of one study.** A study reports effect estimates `β̂_j` with
variances `V_j`, hence statistics `T_j = β̂_j² / V_j`, at the markers `j` of a finite set `S`,
each marker in a class `K j` (directly genotyped or imputed, in GWAMA). The inflation factor of
class `c` is the median ratio `λ̂_c = median(T_j : j ∈ S, K j = c) / m₁` of the statistics of
the markers of `S` in class `c` only, with the midpoint median and `m₁ = (Φ⁻¹(3/4))²`, and each
variance is inflated by the factor of its own class: `V_j^GC = λ̂_{K j} · V_j`. For every class
`c` with `λ̂_c ≠ 0`, the corrected statistics `β̂_j² / V_j^GC` of the markers of class `c` have
midpoint median `m₁`, so their median ratio is `1`. -/
theorem midpointMedian_classwise {κ : Type*} [DecidableEq κ] (S : Finset ι) (K : ι → κ)
    {T β V : ι → ℝ} (hT : ∀ j, T j = β j ^ 2 / V j) (c : κ)
    (hc : medianRatio (S.filter fun j => K j = c) T ≠ 0) :
    ((S.filter fun j => K j = c).val.map fun j =>
        β j ^ 2 / (medianRatio (S.filter fun k => K k = K j) T * V j)).midpointMedian =
        cdfQuantile (gaussianReal 0 1) (3 / 4) ^ 2 ∧
      medianRatio (S.filter fun j => K j = c)
        (fun j => β j ^ 2 / (medianRatio (S.filter fun k => K k = K j) T * V j)) = 1 := by
  set Sc := S.filter fun j => K j = c with hSc
  have hon : ∀ j ∈ Sc, β j ^ 2 / (medianRatio (S.filter fun k => K k = K j) T * V j) =
      T j / medianRatio Sc T := by
    intro j hj
    have hKj : K j = c := (Finset.mem_filter.1 hj).2
    rw [hKj, ← hSc, hT j, div_div, mul_comm]
  have hmap : (Sc.val.map fun j =>
      β j ^ 2 / (medianRatio (S.filter fun k => K k = K j) T * V j)) =
      Sc.val.map fun j => T j / medianRatio Sc T :=
    Multiset.map_congr rfl fun j hj => hon j (Finset.mem_def.2 hj)
  rw [hmap, medianRatio_congr hon]
  exact midpointMedian_div_medianRatio Sc hc

/- The inverse-variance fixed-effects statistic `B² / V` of `n` studies with variances `v` and
effect estimates `β`: `B = ∑ᵢ wᵢ · βᵢ` with the inverse-variance weights
`wᵢ = vᵢ⁻¹ / ∑ⱼ vⱼ⁻¹` (`MetaAnalysis.inverseVarianceWeights`), and `V = (∑ᵢ vᵢ⁻¹)⁻¹`. -/
noncomputable def ivwStat {n : ℕ} (v β : Fin n → ℝ) : ℝ :=
  (∑ i, MetaAnalysis.inverseVarianceWeights v i * β i) ^ 2 / (∑ i, (v i)⁻¹)⁻¹

/-- **Genome-wide genomic control of a meta-analysis.** Let `n` studies report, at each marker
`j` of a finite set `s`, variances `v_ij` and effect estimates `β̂_ij` (already corrected study
by study, or not). The inverse-variance fixed-effects meta-analysis of marker `j` has combined
estimate `B_j = ∑ᵢ w_ij · β̂_ij`, with the weights `w_ij = v_ij⁻¹ / ∑ₗ v_lj⁻¹`, combined
variance `V_j = (∑ᵢ v_ij⁻¹)⁻¹` and statistic `X_j² = B_j² / V_j`. Let
`λ̂ = median(X_j² : j ∈ s) / m₁` be the median ratio of the meta-analysis statistics, with the
midpoint median and `m₁ = (Φ⁻¹(3/4))²`, and suppose `λ̂ ≠ 0`. Then for every marker `j`,
dividing `X_j²` by `λ̂` is the same as inflating every study's variance by `λ̂`: the
meta-analysis of the variances `λ̂ · v_ij` has the same weights, hence the same combined estimate
`B_j`, the combined variance `λ̂ · V_j`, and the statistic `X_j² / λ̂`. Moreover the corrected
statistics `X_j² / λ̂` have median ratio `1`. -/
theorem ivwStat_mul_medianRatio {n : ℕ} (s : Finset ι) (v β : Fin n → ι → ℝ) {L : ℝ}
    (hLdef : L = medianRatio s fun j => ivwStat (v · j) (β · j)) (hL : L ≠ 0) (j : ι) :
    (∀ i, MetaAnalysis.inverseVarianceWeights (fun i => L * v i j) i =
        MetaAnalysis.inverseVarianceWeights (v · j) i) ∧
      (∑ i, (L * v i j)⁻¹)⁻¹ = L * (∑ i, (v i j)⁻¹)⁻¹ ∧
      ivwStat (fun i => L * v i j) (β · j) = ivwStat (v · j) (β · j) / L ∧
      medianRatio s (fun j => ivwStat (v · j) (β · j) / L) = 1 := by
  have hw : ∀ i, MetaAnalysis.inverseVarianceWeights (fun i => L * v i j) i =
      MetaAnalysis.inverseVarianceWeights (v · j) i := by
    intro i
    simp only [MetaAnalysis.inverseVarianceWeights, mul_inv, ← Finset.mul_sum]
    rw [mul_div_mul_left _ _ (inv_ne_zero hL)]
  have hV : (∑ i, (L * v i j)⁻¹)⁻¹ = L * (∑ i, (v i j)⁻¹)⁻¹ := by
    simp only [mul_inv, ← Finset.mul_sum, inv_inv]
  refine ⟨hw, hV, ?_, ?_⟩
  · simp only [ivwStat, hw, hV]
    rw [div_div, mul_comm]
  · subst hLdef
    exact (midpointMedian_div_medianRatio s hL).2

end Domains.Biology.StatisticalGenetics.GenomicControlInflationFactor
