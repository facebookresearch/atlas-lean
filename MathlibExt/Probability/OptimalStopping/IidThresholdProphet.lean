/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.OptimalStopping.SingleThresholdProphet
public import MathlibExt.Probability.Quantile

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The fixed-quantile prophet inequality for i.i.d. observations

For `n > 1` independent, nonnegative, integrable observations with a common continuous CDF,
accept the first value strictly above the `(1 - 1/n)`-quantile, with zero reward if there is no such
value. For one observation, accept it outright. The expected reward is at least `1 - (1 - 1/n)^n`
times the expected maximum, hence at least `1 - 1/e` times that maximum in expectation.

The quantile argument is from J. Correa, P. Foncea, R. Hoeksma, T. Oosterwijk and T. Vredeveld,
*Recent Developments in Prophet Inequalities*, ACM SIGecom Exchanges 17(1), 2018, §5, footnote 3,
p. 67 (<https://www.sigecom.org/exchanges/volume_17/1/CORREA.pdf>).
-/

open MeasureTheory Set

namespace ProbabilityTheory

variable {Ω : Type*} {n : ℕ} {X : Fin n → Ω → ℝ}

private theorem tail_indicator_comp (Y : Ω → ℝ) (t : ℝ) :
    (Ioi t).indicator id ∘ Y = (Y ⁻¹' Ioi t).indicator Y := by
  funext ω
  exact (indicator_comp_right Y).symm

private def thresholdReach (X : Fin n → Ω → ℝ) (t : ℝ) (i : Fin n) : Set Ω :=
  ⋂ j ∈ Finset.Iio i, X j ⁻¹' Iic t

private theorem indicator_thresholdReach_eq_prod (t : ℝ) (i : Fin n) (ω : Ω) :
    (thresholdReach X t i).indicator (1 : Ω → ℝ) ω =
      ∏ j ∈ Finset.Iio i, (X j ⁻¹' Iic t).indicator (1 : Ω → ℝ) ω := by
  classical
  by_cases hω : ω ∈ thresholdReach X t i
  · rw [indicator_of_mem hω, Pi.one_apply]
    refine (Finset.prod_eq_one fun j hj ↦ ?_).symm
    have hjω : ω ∈ X j ⁻¹' Iic t := (mem_iInter₂.mp hω) j hj
    simp [hjω]
  · rw [indicator_of_notMem hω]
    have hnot : ¬∀ j ∈ Finset.Iio i, ω ∈ X j ⁻¹' Iic t := fun h ↦ hω (mem_iInter₂.mpr h)
    push Not at hnot
    obtain ⟨j, hj, hjω⟩ := hnot
    exact (Finset.prod_eq_zero hj (indicator_of_notMem hjω _)).symm

variable [MeasurableSpace Ω] {μ : Measure Ω}

private theorem measurableSet_thresholdReach (hX : ∀ i, Measurable (X i)) (t : ℝ) (i : Fin n) :
    MeasurableSet (thresholdReach X t i) := by
  unfold thresholdReach
  exact MeasurableSet.biInter (Finset.Iio i).countable_toSet fun j _ ↦ hX j measurableSet_Iic

private theorem measureReal_thresholdReach (hind : iIndepFun X μ) {t u : ℝ}
    (hreject : ∀ i, μ.real (X i ⁻¹' Iic t) = u) (i : Fin n) :
    μ.real (thresholdReach X t i) = u ^ i.val := by
  rw [thresholdReach, measureReal_def, hind.measure_inter_preimage_eq_mul (Finset.Iio i)
    (fun _ _ ↦ measurableSet_Iic), ENNReal.toReal_prod]
  simp only [← measureReal_def, hreject, Finset.prod_const, Fin.card_Iio]

private theorem integral_thresholdReach_mul (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (t : ℝ) (i : Fin n) {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ ω, (thresholdReach X t i).indicator (g ∘ X i) ω ∂μ) =
      μ.real (thresholdReach X t i) * ∫ ω, g (X i ω) ∂μ := by
  let f (j : Fin n) : ℝ → ℝ := if j = i then g else (Iic t).indicator 1
  have hf (j : Fin n) : Measurable (f j) := by
    by_cases h : j = i
    · simpa [f, h] using hg
    · rw [show f j = (Iic t).indicator 1 from ite_eq_right h]
      exact measurable_one.indicator measurableSet_Iic
  have hprod : (∏ j ∈ Finset.Iio i, f j ∘ X j) = (thresholdReach X t i).indicator 1 := by
    funext ω
    rw [Finset.prod_apply, indicator_thresholdReach_eq_prod]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_Iio.mp hj).ne
    simpa [f, hji] using (indicator_comp_right (s := Iic t) (g := (1 : ℝ → ℝ)) (x := ω) (X j)).symm
  have hi := (hind.comp f hf).indepFun_finsetProd_of_notMem
    (fun j ↦ (hf j).comp (hX j)) (show i ∉ Finset.Iio i by simp)
  rw [hprod, show f i = g by simp [f]] at hi
  have hmul := hi.integral_fun_mul_eq_mul_integral
    (measurable_const.indicator (measurableSet_thresholdReach hX t i)).aestronglyMeasurable
    (hg.comp (hX i)).aestronglyMeasurable
  rw [integral_indicator_one (measurableSet_thresholdReach hX t i)] at hmul
  exact (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    by_cases hω : ω ∈ thresholdReach X t i <;> simp [hω])).trans hmul

private theorem integral_tail_indicator {Y : Ω → ℝ} (hY : Measurable Y) (ν : Measure ℝ)
    (hlaw : μ.map Y = ν) (t : ℝ) :
    (∫ ω, (Y ⁻¹' Ioi t).indicator Y ω ∂μ) = ∫ x in Ioi t, x ∂ν := by
  rw [← tail_indicator_comp]
  change (∫ ω, (Ioi t).indicator id (Y ω) ∂μ) = _
  rw [← integral_map (hY.aemeasurable)
    (measurable_id.indicator measurableSet_Ioi).aestronglyMeasurable, hlaw,
    integral_indicator measurableSet_Ioi]
  rfl

/-- If each independent observation has law `ν` and is at most `t` with probability `u`, then the
expected payoff of accepting the first observation strictly above `t` is the upper-tail first
moment of `ν` times the geometric sum `1 + u + ⋯ + u^(n-1)`. The sum is empty for `n = 0`. -/
public theorem integral_singleThresholdReward_eq_geom (hX : ∀ i, Measurable (X i))
    (hint : ∀ i, Integrable (X i) μ) (hind : iIndepFun X μ) (ν : Measure ℝ)
    (hlaw : ∀ i, μ.map (X i) = ν) {t u : ℝ} (hreject : ν.real (Iic t) = u) :
    (∫ ω, singleThresholdReward X (Ioi t) ω ∂μ) =
      (∑ i ∈ Finset.range n, u ^ i) * (∫ x in Ioi t, x ∂ν) := by
  let g : ℝ → ℝ := (Ioi t).indicator id
  have hg : Measurable g := measurable_id.indicator measurableSet_Ioi
  have hre (i : Fin n) : μ.real (thresholdReach X t i) = u ^ i.val :=
    measureReal_thresholdReach hind (fun j ↦ by
      rw [← map_measureReal_apply (hX j) measurableSet_Iic, hlaw j, hreject]) i
  have hgint (i : Fin n) : Integrable (g ∘ X i) μ := by
    rw [show g = (Ioi t).indicator id from rfl, tail_indicator_comp]
    exact (hint i).indicator (hX i measurableSet_Ioi)
  have hsum : singleThresholdReward X (Ioi t) =
      fun ω ↦ ∑ i, (thresholdReach X t i).indicator (g ∘ X i) ω := by
    funext ω
    unfold singleThresholdReward
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have he : {η | X i η ∈ Ioi t ∧ ∀ j, j < i → X j η ∉ Ioi t} =
        thresholdReach X t i ∩ X i ⁻¹' Ioi t := by
      ext η
      have hr : η ∈ thresholdReach X t i ↔ ∀ j, j < i → X j η ∉ Ioi t := by
        simp [thresholdReach, not_lt]
      exact and_comm.trans (hr.symm.and Iff.rfl)
    rw [he, show g = (Ioi t).indicator id from rfl, tail_indicator_comp, indicator_indicator]
  have hR (i : Fin n) : (∫ ω, g (X i ω) ∂μ) = ∫ x in Ioi t, x ∂ν := by
    change (∫ ω, ((Ioi t).indicator id ∘ X i) ω ∂μ) = _
    rw [tail_indicator_comp, integral_tail_indicator (hX i) ν (hlaw i) t]
  rw [hsum, integral_finsetSum Finset.univ (fun i _ ↦
    (hgint i).indicator (measurableSet_thresholdReach hX t i))]
  simp_rw [integral_thresholdReach_mul hX hind t _ hg, hre, hR]
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (u ^ ·) n]

variable [IsProbabilityMeasure μ]

private theorem integral_max_le_mul_tail [NeZero n] (hX : ∀ i, Measurable (X i))
    (hint : ∀ i, Integrable (X i) μ) (hpos : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ X i ω)
    (ν : Measure ℝ) (hlaw : ∀ i, μ.map (X i) = ν) {t : ℝ}
    (hreject : ν.real (Iic t) = 1 - 1 / (n : ℝ)) :
    (∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂μ) ≤
      (n : ℝ) * (∫ x in Ioi t, x ∂ν) := by
  let V (ω : Ω) := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω)
  let G (i : Fin n) (ω : Ω) := max (X i ω - t) 0
  have hV : Measurable V := by
    apply measurable_of_Iic
    intro x
    have hset : V ⁻¹' Iic x = ⋂ i, X i ⁻¹' Iic x := by
      ext ω
      simp [V, Finset.sup'_le_iff]
    rw [hset]
    exact MeasurableSet.iInter fun i ↦ hX i measurableSet_Iic
  have hVi : Integrable V μ := by
    refine (integrable_finsetSum Finset.univ (fun i _ ↦ hint i)).mono_nonneg
      hV.aestronglyMeasurable ?_ ?_
    · filter_upwards [hpos] with ω hω
      exact (hω 0).trans (Finset.le_sup' (fun i ↦ X i ω) (Finset.mem_univ 0))
    · filter_upwards [hpos] with ω hω
      obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ X i ω)
      exact he.le.trans (Finset.single_le_sum (fun j _ ↦ hω j) hi)
  have hGi (i : Fin n) : Integrable (G i) μ :=
    ((hint i).sub (integrable_const t)).sup (integrable_const 0)
  have hle : (∫ ω, V ω - t ∂μ) ≤ ∫ ω, ∑ i, G i ω ∂μ := by
    refine integral_mono (hVi.sub (integrable_const t))
      (integrable_finsetSum Finset.univ (fun i _ ↦ hGi i)) (fun ω ↦ ?_)
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ X i ω)
    change V ω = X i ω at he
    rw [he]
    exact (le_max_left _ _).trans
      (Finset.single_le_sum (f := fun j ↦ G j ω) (fun _ _ ↦ le_max_right _ _) hi)
  have haccept (i : Fin n) : μ.real (X i ⁻¹' Ioi t) = 1 / (n : ℝ) := by
    rw [← compl_Iic, preimage_compl, measureReal_compl (hX i measurableSet_Iic), probReal_univ,
      ← map_measureReal_apply (hX i) measurableSet_Iic, hlaw i, hreject, sub_sub_cancel]
  have htail (i : Fin n) : (∫ ω, G i ω ∂μ) = (∫ x in Ioi t, x ∂ν) - t / (n : ℝ) := by
    let A := X i ⁻¹' Ioi t
    have hA : MeasurableSet A := hX i measurableSet_Ioi
    have hG : G i = fun ω ↦ A.indicator (X i) ω - A.indicator (fun _ ↦ t) ω := by
      funext ω
      by_cases h : t < X i ω
      · simp [G, A, h, max_eq_left (sub_nonneg.mpr h.le)]
      · simp [G, A, h, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
    rw [hG, integral_sub ((hint i).indicator hA) ((integrable_const t).indicator hA),
      integral_indicator_const t hA, smul_eq_mul, haccept i,
      integral_tail_indicator (hX i) ν (hlaw i) t]
    ring
  rw [integral_sub hVi (integrable_const t), integral_const, probReal_univ, one_smul,
    integral_finsetSum Finset.univ (fun i _ ↦ hGi i)] at hle
  simp only [htail, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hcancel : (n : ℝ) * (t / n) = t := by field_simp
  rw [mul_sub, hcancel] at hle
  simpa only [sub_le_sub_iff_right] using hle

/-- A calibrated fixed threshold for `n` independent nonnegative integrable observations from the
same law earns at least `1 - (1 - 1/n)^n` times the expected maximum. The one-step rejection
probability must be exactly `1 - 1/n`. The rule accepts strictly above the cutoff. -/
public theorem iid_threshold_prophet_inequality_of_calibrated [NeZero n]
    (X : Fin n → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hint : ∀ i, Integrable (X i) μ)
    (hpos : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ X i ω) (hind : iIndepFun X μ)
    (ν : Measure ℝ) (hlaw : ∀ i, μ.map (X i) = ν) {t : ℝ}
    (hreject : ν.real (Iic t) = 1 - 1 / (n : ℝ)) :
    (1 - (1 - 1 / (n : ℝ)) ^ n) *
        (∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂μ) ≤
      ∫ ω, singleThresholdReward X (Ioi t) ω ∂μ := by
  let u : ℝ := 1 - 1 / (n : ℝ)
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hu₀ : 0 ≤ u := sub_nonneg.mpr (div_le_one (by positivity) |>.mpr hn₁)
  have hu₁ : u ≤ 1 := sub_le_self _ (by positivity)
  have hgeom : (∑ i ∈ Finset.range n, u ^ i) = (1 - u ^ n) * (n : ℝ) := by
    calc
      _ = ((∑ i ∈ Finset.range n, u ^ i) * (1 - u)) * (n : ℝ) := by
        have h : (1 - u) * (n : ℝ) = 1 := by dsimp [u]; field_simp; ring
        rw [mul_assoc, h, mul_one]
      _ = _ := by rw [geom_sum_mul_neg]
  change (1 - u ^ n) * _ ≤ _
  rw [integral_singleThresholdReward_eq_geom hX hint hind ν hlaw hreject, hgeom, mul_assoc]
  exact mul_le_mul_of_nonneg_left (integral_max_le_mul_tail hX hint hpos ν hlaw hreject)
    (sub_nonneg.mpr (pow_le_one₀ hu₀ hu₁))

/-- The fixed-quantile acceptance set: accept any value for one observation; otherwise accept
strictly above the `1 - 1/n` quantile of the common law. -/
@[expose] public noncomputable def iidQuantileAcceptanceSet (ν : Measure ℝ) (n : ℕ) : Set ℝ :=
  if n = 1 then univ else Ioi (cdfQuantile ν (1 - 1 / (n : ℝ)))

private theorem measureReal_Iic_iidQuantile (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hcont : Continuous (cdf ν)) (hn : 1 < n) :
    ν.real (Iic (cdfQuantile ν (1 - 1 / (n : ℝ)))) = 1 - 1 / (n : ℝ) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hu : 1 - 1 / (n : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr hn'), sub_lt_self _ (by positivity)⟩
  rw [← cdf_eq_real, cdf_cdfQuantile_eq_of_continuous ν hcont hu]

/-- For a continuous real probability law and a positive horizon `n`, the fixed-quantile rule's
one-step acceptance probability is exactly `1/n`. -/
public theorem measureReal_iidQuantileAcceptanceSet (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hcont : Continuous (cdf ν)) (hn : 0 < n) :
    ν.real (iidQuantileAcceptanceSet ν n) = 1 / (n : ℝ) := by
  by_cases h : n = 1
  · subst n
    simp [iidQuantileAcceptanceSet]
  · rw [iidQuantileAcceptanceSet, ite_eq_right h, ← compl_Iic,
      measureReal_compl measurableSet_Iic, probReal_univ,
      measureReal_Iic_iidQuantile ν hcont (lt_of_le_of_ne hn (Ne.symm h)), sub_sub_cancel]

/-- **Fixed-quantile i.i.d. prophet inequality.** For `n ≥ 1` independent nonnegative integrable
observations with a common continuous CDF, the fixed-quantile rule earns in expectation at least
`1 - (1 - 1/n)^n` times the expected maximum. It accepts the only observation when `n = 1`.
See Correa, Foncea, Hoeksma, Oosterwijk and Vredeveld, *Recent Developments in Prophet
Inequalities*, §5, footnote 3. -/
public theorem iid_threshold_prophet_inequality [NeZero n]
    (X : Fin n → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hint : ∀ i, Integrable (X i) μ)
    (hpos : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ X i ω) (hind : iIndepFun X μ)
    (ν : Measure ℝ) (hlaw : ∀ i, μ.map (X i) = ν) (hcont : Continuous (cdf ν)) :
    (1 - (1 - 1 / (n : ℝ)) ^ n) *
        (∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂μ) ≤
      ∫ ω, singleThresholdReward X (iidQuantileAcceptanceSet ν n) ω ∂μ := by
  by_cases h : n = 1
  · subst n
    have hsup (ω : Ω) : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) = X 0 ω := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
        (Finset.le_sup' (fun i ↦ X i ω) (Finset.mem_univ 0))
      rw [Subsingleton.elim i 0]
    have hreward (ω : Ω) : singleThresholdReward X (iidQuantileAcceptanceSet ν 1) ω = X 0 ω := by
      simp [singleThresholdReward, iidQuantileAcceptanceSet]
    simp only [hsup, hreward, Nat.cast_one, div_self one_ne_zero, sub_self, pow_one, sub_zero,
      one_mul, le_refl]
  · have hn : 1 < n := lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)) (Ne.symm h)
    have : IsProbabilityMeasure ν := hlaw 0 ▸ (inferInstance : IsProbabilityMeasure (μ.map (X 0)))
    have hcal := measureReal_Iic_iidQuantile ν hcont hn
    simpa only [iidQuantileAcceptanceSet, ite_eq_right h] using
      iid_threshold_prophet_inequality_of_calibrated X hX hint hpos hind ν hlaw hcal

/-- The finite-horizon factor is at least `1 - exp(-1)` for every positive horizon. -/
public theorem one_sub_exp_neg_one_le_iid_prophet_factor {n : ℕ} (hn : 0 < n) :
    1 - Real.exp (-1) ≤ 1 - (1 - 1 / (n : ℝ)) ^ n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact sub_le_sub_left (Real.one_sub_div_pow_le_exp_neg hn') 1

/-- For i.i.d. nonnegative integrable observations with a continuous common CDF, the fixed-quantile
rule earns in expectation at least `1 - 1/e` times the expected maximum. -/
public theorem iid_threshold_prophet_inequality_exp [NeZero n]
    (X : Fin n → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hint : ∀ i, Integrable (X i) μ)
    (hpos : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ X i ω) (hind : iIndepFun X μ)
    (ν : Measure ℝ) (hlaw : ∀ i, μ.map (X i) = ν) (hcont : Continuous (cdf ν)) :
    (1 - Real.exp (-1)) * (∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) ∂μ) ≤
      ∫ ω, singleThresholdReward X (iidQuantileAcceptanceSet ν n) ω ∂μ := by
  refine (mul_le_mul_of_nonneg_right
    (one_sub_exp_neg_one_le_iid_prophet_factor (Nat.pos_of_ne_zero (NeZero.ne n))) ?_).trans
    (iid_threshold_prophet_inequality X hX hint hpos hind ν hlaw hcont)
  apply integral_nonneg_of_ae
  filter_upwards [hpos] with ω hω
  exact (hω 0).trans (Finset.le_sup' (fun i ↦ X i ω) (Finset.mem_univ 0))

end ProbabilityTheory
