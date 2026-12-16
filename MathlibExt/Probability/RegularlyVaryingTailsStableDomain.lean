/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RegularVariation
public import MathlibExt.Probability.StableDistribution
import MathlibExt.Probability.Quantile
import MathlibExt.Probability.RegularVariationKaramata
import MathlibExt.Probability.CharFunTaylorBounds
import MathlibExt.Probability.CharFunStandardizedBinomial
import MathlibExt.Probability.ClassicalLimitTheorems
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Stable domains of attraction from regularly varying tails

Quantile normalization converts regular variation of the combined tail and tail balance into
separate limits for the rescaled tails. Potter bounds dominate the characteristic exponents
after decreasing rearrangement of each half-line.
-/

@[expose] public section

open Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BoundedContinuousFunction
open MathlibExt.Probability.RegularVariation MathlibExt.Probability.StableDistribution

namespace WantedExt.Probability.RegularlyVaryingTailsStableDomain

/-- Quantile normalizer from the combined tail. For a measure `μ` on `ℝ` and `n : ℕ`,
`stableDomainNormalizer μ n` is the infimum of thresholds `x ≥ 0` with
`combinedTail μ x ≤ 1 / n`, when that infimum is positive, and `1` otherwise. -/
noncomputable def stableDomainNormalizer (μ : Measure ℝ) (n : ℕ) : ℝ :=
  let s := sInf {x : ℝ | 0 ≤ x ∧ combinedTail μ x ≤ 1 / (n : ℝ)}
  if 0 < s then s else 1

/-- Truncated-mean centering. For a measure `μ` on `ℝ` and `n : ℕ`,
`stableDomainCentering μ n = n * ∫ y in [-a n, a n], y ∂μ` where `a n` is
`stableDomainNormalizer μ n`. -/
noncomputable def stableDomainCentering (μ : Measure ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * ∫ y in Set.Icc (-stableDomainNormalizer μ n) (stableDomainNormalizer μ n), y ∂μ

private theorem normalizer_pos (μ : Measure ℝ) (n : ℕ) : 0 < stableDomainNormalizer μ n := by
  unfold stableDomainNormalizer
  dsimp only
  split <;> positivity

private def levelSet (μ : Measure ℝ) (n : ℕ) : Set ℝ :=
  {x | 0 ≤ x ∧ combinedTail μ x ≤ 1 / (n : ℝ)}

private theorem levelSet_nonempty (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) :
    (levelSet μ n).Nonempty := by
  have h : 0 < 1 / (n : ℝ) := by positivity
  obtain ⟨x, hx, hx'⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((tendsto_combinedTail_atTop μ).eventually_lt_const h)).exists
  exact ⟨x, hx, hx'.le⟩

private theorem quantile_top {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hRV : IsRegularlyVarying (combinedTail μ) (-α)) :
    Tendsto (fun n => sInf (levelSet μ n)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨x, hbx, hx⟩ := ((eventually_ge_atTop b).and hRV.eventually_pos).exists
  have hzero : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hzero.eventually_lt_const hx] with n hn hsmall
  apply le_csInf (levelSet_nonempty μ hn)
  intro y hy
  by_contra! h
  exact (not_lt_of_ge ((combinedTail_antitone μ (h.le.trans hbx)).trans hy.2)) hsmall

private theorem normalizer_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hRV : IsRegularlyVarying (combinedTail μ) (-α)) :
    stableDomainNormalizer μ =ᶠ[atTop] fun n => sInf (levelSet μ n) := by
  filter_upwards [(quantile_top hRV).eventually_gt_atTop 0] with n hn
  change (if 0 < sInf (levelSet μ n) then sInf (levelSet μ n) else 1) = _
  exact ite_eq_left hn

private theorem normalizer_top {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hRV : IsRegularlyVarying (combinedTail μ) (-α)) :
    Tendsto (stableDomainNormalizer μ) atTop atTop :=
  (quantile_top hRV).congr' (normalizer_eq hRV).symm

-- Compare the quantile with its dilates on either side; the tail may have atoms at the quantile.
private theorem normalizer_tail {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hRV : IsRegularlyVarying (combinedTail μ) (-α)) :
    Tendsto (fun n : ℕ => (n : ℝ) * combinedTail μ (stableDomainNormalizer μ n)) atTop (𝓝 1) := by
  let a := stableDomainNormalizer μ
  let T := combinedTail μ
  have ha := normalizer_top hRV
  have hc : Tendsto (fun c : ℝ => c ^ α) (𝓝 1) (𝓝 1) := by
    have H : ContinuousAt (fun c : ℝ => c ^ α) 1 := continuousAt_id.rpow continuousAt_const
      (Or.inl one_ne_zero)
    simpa using H.tendsto
  have hr (c : ℝ) (h : 0 < c) :
      Tendsto (fun n => T (a n) / T (c * a n)) atTop (𝓝 (c ^ α)) := by
    have H := ((hRV.ratio_tendsto h).comp ha).inv₀ (Real.rpow_pos_of_pos h _).ne'
    simpa only [Function.comp_def, inv_div, Real.rpow_neg h.le, inv_inv] using H
  have hpos (c : ℝ) (h : 0 < c) : ∀ᶠ n in atTop, 0 < T (c * a n) :=
    (ha.const_mul_atTop h).eventually hRV.eventually_pos
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have hs : ∀ᶠ c : ℝ in 𝓝[<] 1, c < 1 := self_mem_nhdsWithin
    have hz : ∀ᶠ c : ℝ in 𝓝[<] 1, 0 < c := (eventually_gt_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds
    obtain ⟨c, hc₁, hc₀, hcb⟩ := (hs.and (hz.and
      ((hc.eventually_const_lt hb).filter_mono nhdsWithin_le_nhds))).exists
    filter_upwards [(hr c hc₀).eventually_const_lt hcb, hpos c hc₀,
      normalizer_eq hRV, eventually_gt_atTop (0 : ℕ)] with n hn hp he hn0
    apply hn.trans_le
    apply (div_le_iff₀ hp).2
    have hlt : c * a n < sInf (levelSet μ n) := by
      rw [← he]; simpa [a] using mul_lt_mul_of_pos_right hc₁ (normalizer_pos μ n)
    have hx : 1 / (n : ℝ) < T (c * a n) := by
      by_contra! h
      exact hlt.not_ge (csInf_le (show BddBelow (levelSet μ n) from ⟨0, fun _ hy => hy.1⟩)
        ⟨mul_nonneg hc₀.le (normalizer_pos μ n).le, h⟩)
    have hprod := (div_lt_iff₀ (Nat.cast_pos.mpr hn0)).1 hx
    nlinarith [mul_nonneg (combinedTail_nonneg μ (a n)) (sub_nonneg.mpr hprod.le)]
  · have hs : ∀ᶠ c : ℝ in 𝓝[>] 1, 1 < c := self_mem_nhdsWithin
    obtain ⟨c, hc₁, hcb⟩ := (hs.and
      ((hc.eventually_lt_const hb).filter_mono nhdsWithin_le_nhds)).exists
    have hc₀ : 0 < c := zero_lt_one.trans hc₁
    filter_upwards [(hr c hc₀).eventually_lt_const hcb, hpos c hc₀,
      normalizer_eq hRV, eventually_gt_atTop (0 : ℕ)] with n hn hp he hn0
    refine lt_of_le_of_lt ((le_div_iff₀ hp).2 ?_) hn
    have hlt : sInf (levelSet μ n) < c * a n := by
      rw [← he]; simpa [a] using mul_lt_mul_of_pos_right hc₁ (normalizer_pos μ n)
    obtain ⟨x, hx, hxc⟩ := exists_lt_of_csInf_lt (levelSet_nonempty μ hn0) hlt
    have hx' : T (c * a n) ≤ 1 / (n : ℝ) := (combinedTail_antitone μ hxc.le).trans hx.2
    have hprod := (le_div_iff₀ (Nat.cast_pos.mpr hn0)).1 hx'
    nlinarith [mul_nonneg (combinedTail_nonneg μ (a n)) (sub_nonneg.mpr hprod)]

private theorem tail_scale {μ : Measure ℝ} [IsProbabilityMeasure μ] {α x : ℝ}
    (hRV : IsRegularlyVarying (combinedTail μ) (-α)) (hx : 0 < x) :
    Tendsto (fun n : ℕ => (n : ℝ) * combinedTail μ (x * stableDomainNormalizer μ n)) atTop
      (𝓝 (x ^ (-α))) := by
  have h := (normalizer_tail hRV).mul ((hRV.ratio_tendsto hx).comp (normalizer_top hRV))
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [(normalizer_top hRV).eventually hRV.eventually_pos] with n hn
  dsimp only [Function.comp_apply]
  field_simp [hn.ne']

private theorem signed_tails {μ : Measure ℝ} [IsProbabilityMeasure μ] {α p x : ℝ}
    (hRV : IsRegularlyVarying (combinedTail μ) (-α)) (hTB : HasTailBalance μ p) (hx : 0 < x) :
    Tendsto (fun n : ℕ => (n : ℝ) * rightTail μ (x * stableDomainNormalizer μ n)) atTop
      (𝓝 (p * x ^ (-α))) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * leftTail μ (x * stableDomainNormalizer μ n)) atTop
      (𝓝 ((1 - p) * x ^ (-α))) := by
  have ha := (normalizer_top hRV).const_mul_atTop hx
  have ht := tail_scale hRV hx
  have hr : Tendsto (fun n : ℕ => (n : ℝ) * rightTail μ (x * stableDomainNormalizer μ n)) atTop
      (𝓝 (p * x ^ (-α))) := by
    apply ((hTB.2.2.2.comp ha).mul ht).congr'
    filter_upwards [ha.eventually hRV.eventually_pos] with n hn
    dsimp only [Function.comp_apply]
    field_simp [hn.ne']
  refine ⟨hr, ?_⟩
  simpa only [combinedTail, mul_add, add_sub_cancel_left, sub_mul, one_mul] using ht.sub hr

open ProbabilityTheory Set

-- The decreasing rearrangement of the positive part of a summand, on the rank scale `(0,n)`.
private noncomputable def rank (ν : Measure ℝ) (a : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  max 0 (cdfQuantile ν (1 - s / n)) / a

private lemma rank_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {a s x : ℝ} {n : ℕ}
    (ha : 0 < a) (hn : 0 < (n : ℝ)) (hs : 0 < s) (hx : 0 < x) :
    rank ν a n s ≤ x ↔ (n : ℝ) * rightTail ν (x * a) ≤ s := by
  have htail : rightTail ν (x * a) = 1 - cdf ν (x * a) := by
    change ν.real (Ioi _) = _
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, cdf_eq_real]
  by_cases hsn : s < n
  · have hu : 1 - s / n ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ((div_lt_one hn).mpr hsn),
      sub_lt_self _ (div_pos hs hn)⟩
    rw [rank, div_le_iff₀ ha, max_le_iff, and_iff_right (mul_nonneg hx.le ha.le),
      cdfQuantile_le_iff ν hu, htail, mul_comm (n : ℝ), ← le_div_iff₀ hn]
    constructor <;> intro h <;> linarith
  · have hu : 1 - s / n ∉ Ioo (0 : ℝ) 1 := fun h =>
      hsn ((div_lt_one hn).mp (sub_pos.mp h.1))
    have ht := mul_le_mul_of_nonneg_left (rightTail_le_one ν (x * a)) hn.le
    simp [rank, cdfQuantile, hu, hx.le, (by linarith : (n : ℝ) * rightTail ν (x * a) ≤ s)]

private lemma rank_limit {ν : Measure ℝ} [IsProbabilityMeasure ν] {a : ℕ → ℝ} {α q : ℝ}
    (ha : ∀ n, 0 < a n) (hα : 0 < α) (hq : 0 ≤ q)
    (ht : ∀ x > 0, Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (x * a n)) atTop
      (𝓝 (q * x ^ (-α)))) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n => rank ν (a n) n s) atTop (𝓝 ((q / s) ^ α⁻¹)) := by
  let r := (q / s) ^ α⁻¹
  have hr : 0 ≤ r := Real.rpow_nonneg (div_nonneg hq hs.le) _
  have hpow : r ^ α = q / s := by
    rw [show r = _ from rfl, ← Real.rpow_mul (div_nonneg hq hs.le), inv_mul_cancel₀ hα.ne',
      Real.rpow_one]
  have hlo (x : ℝ) (hx : 0 < x) (hxr : x < r) : s < q * x ^ (-α) := by
    rw [Real.rpow_neg hx.le, ← div_eq_mul_inv, lt_div_iff₀ (Real.rpow_pos_of_pos hx α)]
    have H := Real.rpow_lt_rpow hx.le hxr hα
    rw [hpow, lt_div_iff₀ hs] at H
    linarith
  have hup (x : ℝ) (hrx : r < x) : q * x ^ (-α) < s := by
    have hx := hr.trans_lt hrx
    rw [Real.rpow_neg hx.le, ← div_eq_mul_inv, div_lt_iff₀ (Real.rpow_pos_of_pos hx α)]
    have H := Real.rpow_lt_rpow hr hrx hα
    rw [hpow, div_lt_iff₀ hs] at H
    linarith
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · by_cases hb0 : b < 0
    · exact Eventually.of_forall fun n => hb0.trans_le (div_nonneg (le_max_left _ _) (ha n).le)
    obtain ⟨x, hbx, hxr⟩ := exists_between hb
    have hx := (le_of_not_gt hb0).trans_lt hbx
    filter_upwards [eventually_gt_atTop (0 : ℕ), (ht x hx).eventually_const_lt (hlo x hx hxr)]
      with n hn h
    exact hbx.trans (lt_of_not_ge fun H => h.not_ge ((rank_le (ha n) (Nat.cast_pos.mpr hn)
      hs hx).mp H))
  · obtain ⟨x, hrx, hxb⟩ := exists_between hb
    have hx := hr.trans_lt hrx
    filter_upwards [eventually_gt_atTop (0 : ℕ), (ht x hx).eventually_lt_const (hup x hrx)]
      with n hn h
    exact ((rank_le (ha n) (Nat.cast_pos.mpr hn) hs hx).mpr h.le).trans_lt hxb

private lemma potter_at_normalizer {μ : Measure ℝ} [IsProbabilityMeasure μ] {α β : ℝ}
    (hRV : IsRegularlyVarying (combinedTail μ) (-α)) (hα : 0 < α) (hβ : α < β) :
    ∃ B > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ Ioc (0 : ℝ) 1,
      (n : ℝ) * combinedTail μ (x * stableDomainNormalizer μ n) ≤ B * x ^ (-β) := by
  obtain ⟨C, Y, hC, -, H⟩ := potter_upper (combinedTail_antitone μ) (combinedTail_nonneg μ)
    ⟨2, combinedTail_le_two μ⟩ hRV.eventually_pos (fun _ => hRV.ratio_tendsto) (neg_lt_zero.mpr hα)
    (sub_pos.mpr hβ)
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [(normalizer_top hRV).eventually_ge_atTop Y,
    (normalizer_top hRV).eventually hRV.eventually_pos,
    (normalizer_tail hRV).eventually_lt_const one_lt_two] with n hn hp htwo x hx
  have h := (div_le_iff₀ hp).1 (H _ hn _ hx)
  rw [show -α - (β - α) = -β by ring, mul_comm (stableDomainNormalizer μ n) x] at h
  calc
    _ ≤ (n : ℝ) * (C * x ^ (-β) * combinedTail μ (stableDomainNormalizer μ n)) := by gcongr
    _ = ((n : ℝ) * combinedTail μ (stableDomainNormalizer μ n)) * (C * x ^ (-β)) := by ring
    _ ≤ 2 * (C * x ^ (-β)) := mul_le_mul_of_nonneg_right htwo.le
      (mul_nonneg hC.le (Real.rpow_nonneg hx.1.le _))
    _ = _ := by ring

private lemma rank_envelope {ν : Measure ℝ} [IsProbabilityMeasure ν] {a β B : ℝ} {n : ℕ}
    (ha : 0 < a) (hn : 0 < (n : ℝ)) (hβ : 0 < β) (hB : 0 < B)
    (h : ∀ x ∈ Ioc (0 : ℝ) 1, (n : ℝ) * rightTail ν (x * a) ≤ B * x ^ (-β))
    {s : ℝ} (hs : B < s) : rank ν a n s ≤ (B / s) ^ β⁻¹ := by
  have hs' := hB.trans hs
  have hb := div_pos hB hs'
  have hx := Real.rpow_pos_of_pos hb β⁻¹
  apply (rank_le ha hn hs' hx).2
  have hle := Real.rpow_le_one hb.le ((div_le_one hs').2 hs.le) (inv_nonneg.mpr hβ.le)
  refine (h _ ⟨hx, hle⟩).trans ?_
  rw [← Real.rpow_mul hb.le, mul_neg, inv_mul_cancel₀ hβ.ne', Real.rpow_neg_one]
  rw [inv_div]; field_simp; norm_num

private lemma rank_nonneg {ν : Measure ℝ} {a : ℝ} (ha : 0 < a) (n : ℕ) (s : ℝ) :
    0 ≤ rank ν a n s := div_nonneg (le_max_left _ _) ha.le

private lemma rank_meas (ν : Measure ℝ) (a : ℝ) (n : ℕ) : Measurable (rank ν a n) := by
  unfold rank
  exact (measurable_const.max ((measurable_cdfQuantile ν).comp
    (measurable_const.sub (measurable_id.div_const _)))).div_const _

private lemma rank_off {ν : Measure ℝ} {a s : ℝ} {n : ℕ} (hn : 0 < (n : ℝ))
    (hs : ¬s ∈ Ioo 0 (n : ℝ)) : rank ν a n s = 0 := by
  have hu : 1 - s / n ∉ Ioo (0 : ℝ) 1 := by
    intro h
    refine hs ⟨?_, (div_lt_one hn).mp (sub_pos.mp h.1)⟩
    have hd : 0 < s / n := by linarith [h.2]
    exact (div_pos_iff_of_pos_right hn).mp hd
  simp [rank, cdfQuantile, hu]

private theorem rank_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {g : ℝ → E} (hg : Measurable g)
    (h0 : g 0 = 0) (a : ℝ) {n : ℕ} (hn : 0 < (n : ℝ)) :
    (∫ s in Ioi 0, g (rank ν a n s)) = (n : ℝ) • ∫ x, g (max 0 x / a) ∂ν := by
  let F (u : ℝ) := g (max 0 (cdfQuantile ν u) / a)
  have hmap : (∫ u in (0 : ℝ)..1, F u) = ∫ x, g (max 0 x / a) ∂ν := by
    rw [← map_cdfQuantile_restrict_Icc ν, integral_map (measurable_cdfQuantile ν).aemeasurable
      (show AEStronglyMeasurable (fun x : ℝ => g (max 0 x / a)) _ from
        (hg.comp ((measurable_const.max measurable_id).div_const a)).aestronglyMeasurable),
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
  have hs (s : ℝ) (h : s ∉ Ioc 0 (n : ℝ)) : g (rank ν a n s) = 0 := by
    rw [rank_off hn (fun hs => h ⟨hs.1, hs.2.le⟩), h0]
  have hres : (∫ s in Ioi 0, g (rank ν a n s)) = ∫ s in Ioc 0 (n : ℝ), g (rank ν a n s) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun s h => hs s (fun h' => h h'.1)),
      setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  rw [hres, ← intervalIntegral.integral_of_le hn.le, ← hmap]
  change (∫ s in (0 : ℝ)..(n : ℝ), F (1 - s / n)) = _
  simp [div_eq_inv_mul, hn.ne']

private noncomputable def trunc (x : ℝ) : ℝ := if x ≤ 1 then x else 0

private noncomputable def jump (t x : ℝ) : ℂ :=
  Complex.exp ((t * x : ℝ) * Complex.I) - 1 - ((t * trunc x : ℝ) : ℂ) * Complex.I

private lemma trunc_meas : Measurable trunc := measurable_id.ite measurableSet_Iic measurable_const

private lemma jump_meas (t : ℝ) : Measurable (jump t) := by
  unfold jump
  have hm := trunc_meas
  fun_prop

private lemma jump_small (t : ℝ) {x : ℝ} (hx : x ≤ 1) : ‖jump t x‖ ≤ t ^ 2 * x ^ 2 := by
  simpa [jump, trunc, hx, mul_pow] using
    MathlibExt.Probability.CharFunTaylorBounds.norm_exp_ofReal_mul_I_sub_one_sub_le (t * x)

private lemma jump_bound (t : ℝ) {x : ℝ} (hx : 0 ≤ x) : ‖jump t x‖ ≤ max 2 (t ^ 2) := by
  by_cases h : x ≤ 1
  · exact (jump_small t h).trans ((mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hx h)).trans
      (le_max_right _ _))
  · simp only [jump, trunc, ite_eq_right h, mul_zero, Complex.ofReal_zero, zero_mul, sub_zero]
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_exp_ofReal_mul_I, norm_one]
    exact (by norm_num : (1 : ℝ) + 1 ≤ 2).trans (le_max_left 2 (t ^ 2))

private lemma jump_cont {t x : ℝ} (hx : x ≠ 1) : ContinuousAt (jump t) x := by
  have hc : ContinuousAt trunc x := by
    rcases lt_or_gt_of_ne hx with h | h
    · exact continuousAt_id.congr_of_eventuallyEq ((eventually_lt_nhds h).mono fun y hy =>
        by simp [trunc, hy.le])
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      exact (eventually_gt_nhds h).mono fun y hy =>
        by simp [trunc, hy.not_ge]
  unfold jump
  fun_prop

private noncomputable def envelope (B C D e s : ℝ) := if s ≤ B then C else D * s ^ e

private lemma envelope_int {B e : ℝ} (hB : 0 < B) (he : e < -1) (C D : ℝ) :
    IntegrableOn (envelope B C D e) (Ioi 0) := by
  have hu : Ioc 0 B ∪ Ioi B = Ioi 0 := by ext x; simp; grind
  rw [← hu]
  apply IntegrableOn.union
  · exact (integrableOn_congr_fun (fun x (hx : x ∈ Ioc 0 B) =>
      show envelope B C D e x = C by simp [envelope, hx.2]) measurableSet_Ioc).2
      (integrableOn_const measure_Ioc_lt_top.ne)
  · exact (integrableOn_congr_fun (fun x (hx : x ∈ Ioi B) =>
      show envelope B C D e x = D * x ^ e by simp [envelope, not_le_of_gt hx])
      measurableSet_Ioi).2 (((integrableOn_Ioi_rpow_iff hB).2 he).const_mul D)

private lemma rank_jump_limit {ν : Measure ℝ} [IsProbabilityMeasure ν] {a : ℕ → ℝ} {α q β B : ℝ}
    (ha : ∀ n, 0 < a n) (hα : 0 < α) (hq : 0 ≤ q) (hβ : 0 < β) (hβ' : β < 2) (hB : 0 < B)
    (H : ∀ᶠ n : ℕ in atTop, ∀ s > B, rank ν (a n) n s ≤ (B / s) ^ β⁻¹)
    (ht : ∀ x > 0, Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (x * a n)) atTop
      (𝓝 (q * x ^ (-α)))) (t : ℝ) :
    Tendsto (fun n => ∫ s in Ioi 0, jump t (rank ν (a n) n s)) atTop
      (𝓝 (∫ s in Ioi 0, jump t ((q / s) ^ α⁻¹))) := by
  let e := 2 / β
  have he : 1 < e := (lt_div_iff₀ hβ).2 (by simpa using hβ')
  apply tendsto_integral_filter_of_dominated_convergence
    (envelope B (max 2 (t ^ 2)) (t ^ 2 * B ^ e) (-e))
  · exact Eventually.of_forall fun n =>
      ((jump_meas t).comp (rank_meas ν (a n) n)).aestronglyMeasurable
  · filter_upwards [H] with n hn
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
    have hpos := rank_nonneg (ν := ν) (ha n) n s
    by_cases h : s ≤ B
    · simpa only [envelope, ite_eq_left h] using jump_bound t hpos
    have hs' : 0 < s := hs
    have hb := div_pos hB hs'
    have hle := hn s (lt_of_not_ge h)
    have hb1 : (B / s) ^ β⁻¹ ≤ 1 := Real.rpow_le_one hb.le ((div_le_one hs').2 (le_of_not_ge h))
      (inv_nonneg.mpr hβ.le)
    calc
      _ ≤ t ^ 2 * rank ν (a n) n s ^ 2 := jump_small _ (hle.trans hb1)
      _ ≤ t ^ 2 * ((B / s) ^ β⁻¹) ^ 2 := by gcongr
      _ = envelope B (max 2 (t ^ 2)) (t ^ 2 * B ^ e) (-e) s := by
        rw [envelope, ite_eq_right h, ← Real.rpow_natCast ((B / s) ^ β⁻¹) 2, ← Real.rpow_mul hb.le,
          show β⁻¹ * (2 : ℕ) = e by dsimp [e]; ring, Real.div_rpow hB.le hs'.le,
          Real.rpow_neg hs'.le]; ring
  · exact envelope_int hB (by linarith) _ _
  · have hne : ∀ᵐ s : ℝ ∂volume, s ≠ q := by simp [ae_iff]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi,
      ae_restrict_of_ae hne] with s hs hsq
    apply (jump_cont (t := t) ?_).tendsto.comp (rank_limit ha hα hq ht hs)
    intro heq
    have hp := congrArg (fun x : ℝ => x ^ α) heq
    rw [← Real.rpow_mul (div_nonneg hq (le_of_lt hs)), inv_mul_cancel₀ hα.ne', Real.rpow_one,
      Real.one_rpow, div_eq_one_iff_eq (ne_of_gt hs)] at hp
    exact hsq hp.symm

private lemma trunc_bounds {x : ℝ} (hx : 0 ≤ x) : 0 ≤ trunc x ∧ trunc x ≤ min 1 x := by
  by_cases h : x ≤ 1 <;> simp [trunc, h, hx, le_min_iff]

-- Division by √n on the rank interval gives an extra factor s⁻¹ᐟ² in the integrable bound.
private lemma rank_center_small {ν : Measure ℝ} [IsProbabilityMeasure ν] {a : ℕ → ℝ} {β B : ℝ}
    (ha : ∀ n, 0 < a n) (hβ : 0 < β) (hβ' : β < 2) (hB : 0 < B)
    (H : ∀ᶠ n : ℕ in atTop, ∀ s > B, rank ν (a n) n s ≤ (B / s) ^ β⁻¹) :
    Tendsto (fun n : ℕ => Real.sqrt n * ∫ x, trunc (max 0 x / a n) ∂ν) atTop (𝓝 0) := by
  let f (n : ℕ) (s : ℝ) := trunc (rank ν (a n) n s) / Real.sqrt n
  have hm : ∀ n, Measurable (f n) := fun n => (trunc_meas.comp (rank_meas ν (a n) n)).div_const _
  have he : 1 < β⁻¹ + 1/2 := by
    have hh : 1/2 < 1/β := one_div_lt_one_div_of_lt hβ hβ'
    rw [one_div β] at hh
    linarith
  have hsq : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hf : Tendsto (fun n => ∫ s in Ioi 0, f n s) atTop (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (envelope B 1 (B ^ β⁻¹) (-(β⁻¹ + 1/2)))
    · exact Eventually.of_forall fun n => (hm n).aestronglyMeasurable
    · filter_upwards [H, eventually_ge_atTop (1 : ℕ)] with n hn hn1
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hsqrt := Real.sqrt_le_sqrt hn'
      rw [Real.sqrt_one] at hsqrt
      have hnn : (0 : ℝ) < n := zero_lt_one.trans_le hn'
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
      have ht := trunc_bounds (rank_nonneg (ν := ν) (ha n) n s)
      have hs' : 0 < s := hs
      change ‖trunc _ / Real.sqrt (n : ℝ)‖ ≤ _
      rw [Real.norm_of_nonneg (div_nonneg ht.1 (Real.sqrt_nonneg _))]
      by_cases h : s ≤ B
      · rw [envelope, ite_eq_left h]
        exact (div_le_one (Real.sqrt_pos.2 hnn)).2 ((ht.2.trans (min_le_left _ _)).trans hsqrt)
      rw [envelope, ite_eq_right h]
      by_cases hsN : s < n
      · calc trunc (rank ν (a n) n s) / Real.sqrt n
            ≤ ((B / s) ^ β⁻¹) / Real.sqrt s := by
              gcongr
              exact (ht.2.trans (min_le_right _ _)).trans (hn s (lt_of_not_ge h))
            _ = _ := by
              rw [Real.div_rpow hB.le hs'.le, Real.sqrt_eq_rpow, Real.rpow_neg hs'.le,
                Real.rpow_add hs']; ring
      · rw [rank_off hnn (fun H => hsN H.2)]; simp [trunc, Real.rpow_nonneg hB.le,
          Real.rpow_nonneg hs'.le, mul_nonneg]
    · exact envelope_int hB (by linarith) _ _
    · refine ae_of_all _ fun s => ?_
      apply squeeze_zero (fun n => div_nonneg (trunc_bounds (rank_nonneg (ν := ν) (ha n) n s)).1
        (Real.sqrt_nonneg _)) (fun n => div_le_div_of_nonneg_right
        ((trunc_bounds (rank_nonneg (ν := ν) (ha n) n s)).2.trans (min_le_left _ _))
        (Real.sqrt_nonneg _)) (tendsto_const_nhds.div_atTop hsq)
  simp only [integral_zero] at hf
  apply hf.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  change (∫ s in Ioi 0, trunc (rank ν (a n) n s) / Real.sqrt n) = _
  rw [integral_div, rank_integral trunc_meas (by simp [trunc]) _ hn', smul_eq_mul,
    div_eq_iff (Real.sqrt_pos.2 hn').ne']
  calc (n : ℝ) * _ = Real.sqrt n ^ 2 * _ := congrArg (· * _) (Real.sq_sqrt hn'.le).symm
       _ = _ := by ring

private noncomputable def shape (α q s : ℝ) := (q / s) ^ α⁻¹

private noncomputable def exponent (α q t : ℝ) : ℂ := ∫ s in Ioi 0, jump t (shape α q s)

private lemma one_side {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α q : ℝ} (hα : 0 < α) (hα' : α < 2) (hq : 0 ≤ q)
    (hRV : IsRegularlyVarying (combinedTail μ) (-α))
    (htail : ∀ x > 0, rightTail ν x ≤ combinedTail μ x)
    (ht : ∀ x > 0, Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (x * stableDomainNormalizer μ n))
      atTop (𝓝 (q * x ^ (-α)))) :
    let a := stableDomainNormalizer μ
    (∀ t, Tendsto (fun n : ℕ => (n : ℝ) • ∫ x, jump t (max 0 x / a n) ∂ν) atTop
      (𝓝 (exponent α q t))) ∧
    Tendsto (fun n : ℕ => Real.sqrt n * ∫ x, trunc (max 0 x / a n) ∂ν) atTop (𝓝 0) := by
  dsimp only
  let β := (2 + α) / 2
  have hb : α < β := by dsimp [β]; linarith
  have hb' : β < 2 := by dsimp [β]; linarith
  obtain ⟨B, hB, hP⟩ := potter_at_normalizer hRV hα hb
  have H : ∀ᶠ n : ℕ in atTop, ∀ s > B, rank ν (stableDomainNormalizer μ n) n s ≤
      (B / s) ^ β⁻¹ := by
    filter_upwards [hP, eventually_gt_atTop (0 : ℕ)] with n hn hn0 s hs
    apply rank_envelope (normalizer_pos μ n) (Nat.cast_pos.mpr hn0) (hα.trans hb) hB _ hs
    exact fun x hx => (mul_le_mul_of_nonneg_left (htail _ (mul_pos hx.1 (normalizer_pos μ n)))
      (Nat.cast_nonneg n)).trans (hn x hx)
  refine ⟨fun t => ?_, rank_center_small (normalizer_pos μ) (hα.trans hb) hb' hB H⟩
  apply (rank_jump_limit (normalizer_pos μ) hα hq (hα.trans hb) hb' hB H ht t).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact rank_integral (jump_meas t) (by simp [jump, trunc]) _ (Nat.cast_pos.mpr hn)

private lemma shape_sq {q α s : ℝ} (hq : 0 ≤ q) (hs : 0 < s) :
    shape α q s ^ 2 = q ^ (2 / α) * s ^ (-(2 / α)) := by
  rw [shape, ← Real.rpow_natCast ((q / s) ^ α⁻¹) 2,
    ← Real.rpow_mul (div_nonneg hq hs.le), show α⁻¹ * ((2 : ℕ) : ℝ) = 2 / α by push_cast; ring,
    Real.div_rpow hq hs.le, Real.rpow_neg hs.le, div_eq_mul_inv]

private lemma shape_dom {q α t C s : ℝ} (hq : 0 ≤ q) (hs : 0 < s)
    (hC : max 2 (t ^ 2) ≤ C) :
    ‖jump t (shape α q s)‖ ≤ envelope 1 C (C * q ^ (2 / α)) (-(2 / α)) s := by
  let x := shape α q s
  have hx : 0 ≤ x := Real.rpow_nonneg (div_nonneg hq hs.le) _
  have hb := (jump_bound t hx).trans hC
  by_cases h : s ≤ 1
  · simpa only [envelope, ite_eq_left h] using hb
  rw [envelope, ite_eq_right h, mul_assoc, ← shape_sq hq hs]
  by_cases h' : x ≤ 1
  · exact (jump_small t h').trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC)
      (sq_nonneg _))
  · apply hb.trans
    apply le_mul_of_one_le_right (by linarith [le_max_left (2 : ℝ) (t^2)])
    exact one_le_pow₀ (le_of_not_ge h')

private lemma exponent_int {q α : ℝ} (hα : 0 < α) (hα' : α < 2) (hq : 0 ≤ q) (t : ℝ) :
    IntegrableOn (fun s => jump t (shape α q s)) (Ioi 0) := by
  have he : 1 < 2 / α := (lt_div_iff₀ hα).2 (by simpa using hα')
  apply (envelope_int (B := 1) (e := -(2/α)) one_pos (by linarith)
      (max 2 (t ^ 2)) (max 2 (t ^ 2) * q ^ (2 / α))).mono'
  · exact ((jump_meas t).comp (by unfold shape; fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
    exact shape_dom hq hs le_rfl

private lemma exponent_cont {q α : ℝ} (hα : 0 < α) (hα' : α < 2) (hq : 0 ≤ q) :
    ContinuousAt (exponent α q) 0 := by
  have he : 1 < 2 / α := (lt_div_iff₀ hα).2 (by simpa using hα')
  apply tendsto_integral_filter_of_dominated_convergence
    (envelope 1 2 (2 * q ^ (2 / α)) (-(2 / α)))
  · exact Eventually.of_forall fun t =>
      ((jump_meas t).comp (by unfold shape; fun_prop)).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one] with t ht
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
    apply shape_dom hq hs
    exact max_le le_rfl (by nlinarith [ht.1, ht.2, mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)])
  · exact envelope_int one_pos (by linarith) _ _
  · refine ae_of_all _ fun s => ?_
    change ContinuousAt (fun t => jump t (shape α q s)) 0
    unfold jump
    fun_prop

-- Rescaling the rank variable gives exact homogeneity except for a linear truncation drift.
private lemma exponent_scale {q α k : ℝ} (hα : 0 < α) (hα' : α < 2) (hq : 0 ≤ q) (hk : 0 < k) :
    ∃ d : ℝ, ∀ t : ℝ, (k : ℂ) * exponent α q t = exponent α q (k ^ α⁻¹ * t) +
      ((d * t : ℝ) : ℂ) * Complex.I := by
  let r := k ^ α⁻¹
  let X := shape α q
  let D (s : ℝ) := r * trunc (X s) - trunc (r * X s)
  have hX (s : ℝ) (hs : 0 < s) : r * X s = shape α (k * q) s := by
    rw [shape, show k * q / s = k * (q / s) by ring, Real.mul_rpow hk.le (div_nonneg hq hs.le)]
    rfl
  have hI (t : ℝ) : IntegrableOn (fun s => jump t (r * X s)) (Ioi 0) :=
    (integrableOn_congr_fun (fun s hs => congrArg (jump t) (hX s hs)) measurableSet_Ioi).2
      (exponent_int hα hα' (mul_nonneg hk.le hq) t)
  have hscale (t : ℝ) : (k : ℂ) * exponent α q t = ∫ s in Ioi 0, jump t (r * X s) := by
    have hh := integral_comp_mul_left_Ioi (fun s => jump t (X s)) 0 (inv_pos.mpr hk)
    rw [mul_zero, inv_inv, Complex.real_smul] at hh
    change (k : ℂ) * (∫ s in Ioi 0, jump t (X s)) = _
    rw [← hh]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => congrArg (jump t) ?_
    rw [hX s hs]
    change (q / (k⁻¹ * s)) ^ α⁻¹ = (k * q / s) ^ α⁻¹
    congr 1
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring
  have hdiff (t s : ℝ) : jump t (r * X s) - jump (r*t) (X s) =
      (t : ℂ) * Complex.I * (D s : ℂ) := by
    simp only [jump, D, Complex.ofReal_mul, Complex.ofReal_sub]
    rw [show (t : ℂ) * (↑r * ↑(X s)) = ↑r * ↑t * ↑(X s) by ring]
    ring
  refine ⟨∫ s in Ioi 0, D s, fun t => ?_⟩
  rw [hscale]
  apply sub_eq_iff_eq_add'.mp
  change (∫ s in Ioi 0, jump t (r * X s)) - (∫ s in Ioi 0, jump (r * t) (X s)) = _
  rw [← integral_sub (hI t) (exponent_int hα hα' hq _)]
  calc
    _ = ∫ s in Ioi 0, (t : ℂ) * Complex.I * (D s : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi fun s _ => hdiff t s
    _ = _ := by rw [integral_const_mul, integral_complex_ofReal]; push_cast; ring

private lemma exponent_re {q α : ℝ} (hα : 0 < α) (hα' : α < 2) (hq : 0 ≤ q) (t : ℝ) :
    (exponent α q t).re = -∫ s in Ioi 0, 1 - Real.cos (t * shape α q s) := by
  have h := (integral_re (exponent_int hα hα' hq t)).symm
  change (exponent α q t).re = ∫ s in Ioi 0, (jump t (shape α q s)).re at h
  rw [h, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with s
  simp only [jump, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re, Complex.mul_I_re,
    Complex.ofReal_im, neg_zero, sub_zero]; ring

private lemma exponent_re_nonpos {q α : ℝ} (hα : 0 < α) (hα' : α < 2) (hq : 0 ≤ q) (t : ℝ) :
    (exponent α q t).re ≤ 0 := by
  rw [exponent_re hα hα' hq]
  exact neg_nonpos.2 (integral_nonneg fun s => sub_nonneg.mpr (Real.cos_le_one _))

private lemma exponent_re_neg {q α t : ℝ} (hα : 0 < α) (hα' : α < 2) (hq : 0 < q)
    (ht : t = 1 ∨ t = -1) : (exponent α q t).re < 0 := by
  rw [exponent_re hα hα' hq.le, neg_lt_zero]
  let F (s : ℝ) := 1 - Real.cos (t * shape α q s)
  have hpoint (s : ℝ) : F s = -(jump t (shape α q s)).re := by
    simp only [F, jump, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero, sub_zero]; ring
  have hI : IntegrableOn F (Ioi 0) := ((exponent_int hα hα' hq.le t).re.neg).congr
    (ae_of_all _ fun s => (hpoint s).symm)
  apply (integral_pos_iff_support_of_nonneg (fun s => sub_nonneg.mpr (Real.cos_le_one _)) hI).2
  have hsub : Ioo q (q+1) ⊆ Function.support F := by
    intro s hs
    have hs0 := hq.trans hs.1
    have hxp : 0 < shape α q s := Real.rpow_pos_of_pos (div_pos hq hs0) _
    have hx1 : shape α q s ≤ 1 := Real.rpow_le_one (div_nonneg hq.le hs0.le)
      ((div_le_one hs0).2 hs.1.le) (inv_nonneg.mpr hα.le)
    have hcos : Real.cos (shape α q s) < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.two_le_pi]) hxp
    change 1 - Real.cos (t * shape α q s) ≠ 0
    rcases ht with rfl | rfl <;> simpa only [one_mul, neg_one_mul, Real.cos_neg] using
      (sub_pos.mpr hcos).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  have hsubset : Ioo q (q + 1) ⊆ Ioi 0 := fun _ hs => hq.trans hs.1
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 hsubset,
    Real.volume_Ioo, ENNReal.ofReal_pos]; linarith

-- The error in replacing the centering exponential by its linear term is negligible after
-- multiplication by n: the rescaled truncated mean is little-o of the inverse square root.
private lemma pow_centered {z : ℕ → ℂ} {d : ℕ → ℝ} {ψ : ℂ}
    (hz : Tendsto (fun n : ℕ => (n : ℂ) * (z n - 1 - (d n : ℂ) * Complex.I)) atTop (𝓝 ψ))
    (hd : Tendsto (fun n : ℕ => Real.sqrt n * d n) atTop (𝓝 0)) :
    Tendsto (fun n => (z n * Complex.exp (-(d n : ℂ) * Complex.I)) ^ n) atTop
      (𝓝 (Complex.exp ψ)) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hd' : Tendsto d atTop (𝓝 0) := by
    apply (hd.div_atTop hs).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne']
  have hexp : Tendsto (fun n => Complex.exp (-(d n : ℂ) * Complex.I)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero] using
      (Complex.continuous_exp.continuousAt.tendsto.comp
        (((Complex.continuous_ofReal.tendsto 0).comp hd').neg.mul_const Complex.I))
  have herr : Tendsto (fun n : ℕ => (n : ℂ) *
      (Complex.exp ((d n : ℂ) * Complex.I) - 1 - (d n : ℂ) * Complex.I)) atTop (𝓝 0) := by
    refine @squeeze_zero_norm' ℕ ℂ _ _ (fun n : ℕ => (Real.sqrt n * d n)^2) atTop ?_ ?_
    · filter_upwards with n
      rw [norm_mul, Complex.norm_natCast, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      exact mul_le_mul_of_nonneg_left
        (MathlibExt.Probability.CharFunTaylorBounds.norm_exp_ofReal_mul_I_sub_one_sub_le _)
        (Nat.cast_nonneg n)
    · simpa using hd.pow 2
  have h := (hz.sub herr).mul hexp
  rw [sub_zero, mul_one] at h
  have hc : Tendsto (fun n : ℕ => (n : ℂ) * (z n * Complex.exp (-(d n : ℂ) * Complex.I) - 1))
      atTop (𝓝 ψ) := by
    apply h.congr fun n => ?_
    have HH : Complex.exp ((d n : ℂ) * Complex.I) * Complex.exp (-(d n : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
    linear_combination -(n : ℂ) * HH
  simpa only [add_sub_cancel] using Complex.tendsto_one_add_pow_exp_of_tendsto hc

private noncomputable def meanPart (μ : Measure ℝ) (a : ℝ) :=
  (∫ y, trunc (max 0 y / a) ∂μ) - ∫ y, trunc (max 0 (-y) / a) ∂μ

private lemma int_trunc (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) (ha : 0 < a)
    (f : ℝ → ℝ) (hf : Measurable f) : Integrable (fun y => trunc (max 0 (f y) / a)) μ := by
  apply Integrable.of_bound
    ((trunc_meas.comp ((measurable_const.max hf).div_const a)).aestronglyMeasurable) 1
  filter_upwards with y
  have hh := trunc_bounds (div_nonneg (le_max_left 0 (f y)) ha.le)
  exact (Real.norm_of_nonneg hh.1).trans_le (hh.2.trans (min_le_left _ _))

private lemma meanPart_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 < a) :
    meanPart μ a = (∫ y in Icc (-a) a, y ∂μ) / a := by
  rw [meanPart, ← integral_sub (int_trunc μ a ha (fun y => y) measurable_id)
    (int_trunc μ a ha (fun y => -y) measurable_neg), ← integral_div,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  rcases le_or_gt 0 y with hy | hy
  · have hlo : -a ≤ y := by linarith
    by_cases hh : y ≤ a <;> simp [trunc, max_eq_right hy, max_eq_left (neg_nonpos.mpr hy),
      hlo, hh, div_le_one ha]
  · have hup : y ≤ a := by linarith
    by_cases hh : -a ≤ y
    · have hd : -(y / a) ≤ 1 := by rw [← neg_div, div_le_one ha]; linarith
      simp [trunc, max_eq_left hy.le, max_eq_right (neg_nonneg.mpr hy.le), hup, hh, neg_div, hd]
    · have h' : ¬ -y ≤ a := by linarith
      simp [trunc, max_eq_left hy.le, max_eq_right (neg_nonneg.mpr hy.le),
        hh, div_le_one ha, h']

private lemma sum_jump (μ : Measure ℝ) [IsProbabilityMeasure μ] (a t : ℝ) (ha : 0 < a) :
    (∫ y, jump t (max 0 y / a) ∂μ) + (∫ y, jump (-t) (max 0 (-y) / a) ∂μ) =
      charFun μ (t / a) - 1 - ((t * meanPart μ a : ℝ) : ℂ) * Complex.I := by
  have hi (u : ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
      Integrable (fun y => jump u (max 0 (f y) / a)) μ :=
    Integrable.of_bound ((jump_meas u).comp
      ((measurable_const.max hf).div_const a)).aestronglyMeasurable
      _ (ae_of_all _ fun y => jump_bound u (div_nonneg (le_max_left _ _) ha.le))
  let e (y : ℝ) := Complex.exp (↑(t / a * y) * Complex.I)
  have he : Integrable e μ := Integrable.of_bound (by dsimp [e]; fun_prop) 1
    (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  have hchar : (∫ y, e y ∂μ) = charFun μ (t / a) := by
    simp only [e, charFun_apply_real, Complex.ofReal_mul]
  let lin (y : ℝ) := trunc (max 0 y / a) - trunc (max 0 (-y) / a)
  have hl : Integrable lin μ := (int_trunc μ a ha (fun y => y) measurable_id).sub
    (int_trunc μ a ha (fun y => -y) measurable_neg)
  have hm : (∫ y, lin y ∂μ) = meanPart μ a :=
    integral_sub (int_trunc μ a ha (fun y => y) measurable_id)
      (int_trunc μ a ha Neg.neg measurable_neg)
  have hzero (u : ℝ) : jump u 0 = 0 := by simp [jump, trunc]
  calc
    _ = ∫ y, jump t (max 0 y / a) + jump (-t) (max 0 (-y) / a) ∂μ :=
      (integral_add (hi t (fun y => y) measurable_id) (hi (-t) (fun y => -y) measurable_neg)).symm
    _ = ∫ y, e y - 1 - (t : ℂ) * Complex.I * (lin y : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards with y
      rcases le_or_gt 0 y with hy | hy
      · simp only [lin, max_eq_right hy, max_eq_left (neg_nonpos.mpr hy), zero_div, hzero, add_zero]
        simp only [e, jump, show t * (y / a) = t / a * y by ring,
          show trunc 0 = 0 by simp [trunc], sub_zero, Complex.ofReal_mul]
        ring
      · simp only [lin, max_eq_left hy.le, max_eq_right (neg_nonneg.mpr hy.le), zero_div, hzero,
          zero_add]
        simp only [e, jump, show -t * (-y / a) = t / a * y by ring,
          show trunc 0 = 0 by simp [trunc], zero_sub, Complex.ofReal_mul,
          Complex.ofReal_neg]
        ring
    _ = _ := by
      have hE : Integrable (fun y => e y - 1) μ := he.sub (integrable_const 1)
      have hL : Integrable (fun y => (t : ℂ) * Complex.I * (lin y : ℂ)) μ := hl.ofReal.const_mul _
      have h1 : (∫ _ : ℝ, (1 : ℂ) ∂μ) = 1 := by simp
      rw [integral_sub hE hL, integral_sub he (integrable_const 1), h1, hchar,
        integral_const_mul, integral_complex_ofReal, hm, Complex.ofReal_mul]
      ring

private noncomputable def normalized (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    ProbabilityMeasure ℝ :=
  ⟨(μ.convPow n).map (fun y => (y - stableDomainCentering μ n) / stableDomainNormalizer μ n), by
    have := isProbabilityMeasure_convPow (ν := μ) n
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance⟩

private lemma limit_char {μ : Measure ℝ} [IsProbabilityMeasure μ] {α p : ℝ}
    (hα : 0 < α) (hα' : α < 2) (hRV : IsRegularlyVarying (combinedTail μ) (-α))
    (hTB : HasTailBalance μ p) (t : ℝ) :
    Tendsto (fun n => charFun (normalized μ n : Measure ℝ) t) atTop
      (𝓝 (Complex.exp (exponent α p t + exponent α (1-p) (-t)))) := by
  let a := stableDomainNormalizer μ
  let ρ := μ.map Neg.neg
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff
    measurable_neg.aemeasurable).2 (inferInstance : IsProbabilityMeasure μ)
  have hr (x : ℝ) : rightTail ρ x = leftTail μ x := by
    unfold rightTail leftTail ρ
    rw [Measure.map_apply measurable_neg measurableSet_Ioi]
    congr 2; ext y; simp
  obtain ⟨hp, hpc⟩ := one_side (ν := μ) hα hα' hTB.1 hRV (fun x _ => rightTail_le_combinedTail μ x)
    (fun x hx => (signed_tails hRV hTB hx).1)
  obtain ⟨hm, hmc⟩ := one_side (ν := ρ) hα hα' (sub_nonneg.mpr hTB.2.1) hRV
    (fun x _ => (hr x).trans_le (le_add_of_nonneg_left (rightTail_nonneg μ x)))
    (fun x hx => by simpa only [hr] using (signed_tails hRV hTB hx).2)
  have hmap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
      [BorelSpace E] [SecondCountableTopology E] (g : ℝ → E) (hg : Measurable g) (n : ℕ) :
      (∫ y, g (max 0 y / a n) ∂ρ) = ∫ y, g (max 0 (-y) / a n) ∂μ := by
    exact integral_map measurable_neg.aemeasurable (show AEStronglyMeasurable
      (fun y : ℝ => g (max 0 y / a n)) ρ from
      (hg.comp ((measurable_const.max measurable_id).div_const _)).aestronglyMeasurable)
  have hcen : Tendsto (fun n : ℕ => Real.sqrt n * (t * meanPart μ (a n))) atTop (𝓝 0) := by
    have H := (hpc.sub hmc).const_mul t
    rw [sub_zero, mul_zero] at H
    refine H.congr fun n => ?_
    change t * (Real.sqrt n * _ - Real.sqrt n *
      (∫ y, trunc (max 0 y / a n) ∂ρ)) = _
    rw [hmap _ trunc_meas, meanPart]; ring
  have hψ := (hp t).add (hm (-t))
  have H := pow_centered (z := fun n => charFun μ (t / a n)) (d := fun n => t * meanPart μ (a n))
    (ψ := exponent α p t + exponent α (1 - p) (-t)) (hψ.congr fun n => by
      change (n : ℝ) • _ + (n : ℝ) • (∫ y, jump (-t) (max 0 y / a n) ∂ρ) = _
      rw [hmap _ (jump_meas _), ← smul_add, sum_jump _ _ _ (normalizer_pos μ n),
        Complex.real_smul, Complex.ofReal_natCast]) hcen
  refine H.congr fun n => ?_
  change _ = charFun ((μ.convPow n).map _) t
  rw [MathlibExt.Probability.CharFunStandardizedBinomial.charFun_map_affine, charFun_convPow,
    mul_pow, ← Complex.exp_nat_mul, div_eq_mul_inv]
  congr 2
  rw [meanPart_eq μ (normalizer_pos μ n)]
  unfold stableDomainCentering
  push_cast; ring

/-- **Regularly varying tails lie in a stable domain of attraction.** Let `μ` be a probability
measure on `ℝ` and `0 < α < 2`. Suppose the combined tail `combinedTail μ` is regularly varying
of index `-α` and `μ` has tail balance `p` for some `p`. With quantile normalizers
`stableDomainNormalizer μ n` and truncated-mean centerings `stableDomainCentering μ n`, there is
a nondegenerate probability measure `G`, stable of index `α`, such that the laws of
`(S n - b n) / a n` (where `S n` has law `Measure.convPow μ n`) converge weakly to `G`: for every
bounded continuous `f : ℝ → ℝ`, integrals of `f` against the normalized laws tend to the integral
of `f` against `G`. In particular `μ` is in the domain of attraction of index `α`.

Sources: X. Gabaix, "The granular origins of aggregate fluctuations", NBER Working Paper 15286,
August 2009, Appendix A, Theorem 5 (Lévy's theorem, stated after R. Durrett, _Probability: Theory
and Examples_, 2nd edition, 1996, p. 153), page 29. Published version: _Econometrica_
79(3):733–772, 2011, https://doi.org/10.3982/ECTA8769. -/
theorem stableDomainOfAttraction_of_regularlyVaryingTails
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (hRV : IsRegularlyVarying (combinedTail μ) (-α))
    (hTB : ∃ p : ℝ, HasTailBalance μ p) :
    ∃ G : Measure ℝ, IsProbabilityMeasure G ∧ IsStable G α ∧ IsNondegenerate G ∧
      (∀ f : ℝ →ᵇ ℝ,
        Tendsto
          (fun n => ∫ x, f x ∂(Measure.map
            (fun y => (y - stableDomainCentering μ n) / stableDomainNormalizer μ n)
            (Measure.convPow μ n)))
          atTop (𝓝 (∫ x, f x ∂G))) ∧
      InDomainOfAttractionIndex μ α := by
  obtain ⟨p, hp⟩ := hTB
  let ψ (t : ℝ) := exponent α p t + exponent α (1 - p) (-t)
  have hq := sub_nonneg.mpr hp.2.1
  have hcont : ContinuousAt (fun t => Complex.exp (ψ t)) 0 := by
    have hc := exponent_cont hα0 hα2 hp.1
    have hc' : ContinuousAt (fun t => exponent α (1 - p) (-t)) 0 :=
      (show ContinuousAt (exponent α (1 - p)) (-0) by simpa using exponent_cont hα0 hα2 hq).comp
        continuousAt_id.neg
    exact Complex.continuous_exp.continuousAt.comp (hc.add hc')
  obtain ⟨G, hG, hweak⟩ := CDIS.exists_tendsto_of_tendsto_charFun hcont
    (limit_char hα0 hα2 hRV hp)
  have hchar (t : ℝ) : charFun (G : Measure ℝ) t = Complex.exp (ψ t) := congrFun hG t
  have hstable : IsStable (G : Measure ℝ) α := by
    refine ⟨inferInstance, hα0, hα2.le, fun k hk => ?_⟩
    have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    obtain ⟨d, hd⟩ := exponent_scale hα0 hα2 hp.1 hk'
    obtain ⟨d', hd'⟩ := exponent_scale hα0 hα2 hq hk'
    let r := (k : ℝ) ^ α⁻¹
    refine ⟨d - d', ?_⟩
    have := isProbabilityMeasure_convPow (ν := (G : Measure ℝ)) k
    apply Measure.ext_of_charFun
    funext t
    have hmap : (G : Measure ℝ).map (fun y => (k : ℝ) ^ (1 / α) * y + (d-d')) =
        ((G : Measure ℝ).map (fun y => r * y)).map (fun y => y + (d - d')) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]; simp [r, one_div, Function.comp_def]
    rw [hmap, charFun_convPow, charFun_map_add_const, charFun_map_mul, hchar, hchar,
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    dsimp only [ψ]
    rw [mul_add, ← Complex.ofReal_natCast, hd, hd', mul_neg]
    rw [Real.inner_apply]
    dsimp only [r]
    push_cast
    ring
  have hnd : IsNondegenerate (G : Measure ℝ) := by
    have hneg : (ψ 1).re < 0 := by
      change (exponent α p 1).re + (exponent α (1-p) (-1)).re < 0
      rcases lt_or_eq_of_le hp.1 with h | h
      · exact add_neg_of_neg_of_nonpos (exponent_re_neg hα0 hα2 h (Or.inl rfl))
          (exponent_re_nonpos hα0 hα2 hq _)
      · exact add_neg_of_nonpos_of_neg (exponent_re_nonpos hα0 hα2 hp.1 _)
          (exponent_re_neg hα0 hα2 (by linarith : 0 < 1-p) (Or.inr rfl))
    have hlt : ‖charFun (G : Measure ℝ) 1‖ < 1 := by
      rw [hchar, Complex.norm_exp]; exact Real.exp_lt_one_iff.mpr hneg
    rintro ⟨x, hx⟩
    rw [hx, charFun_dirac] at hlt
    simp at hlt
  have hw := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hweak
  exact ⟨G, inferInstance, hstable, hnd, hw, G, hstable, hnd, inferInstance, inferInstance,
    stableDomainNormalizer μ, stableDomainCentering μ, normalizer_pos μ, hw⟩

end WantedExt.Probability.RegularlyVaryingTailsStableDomain
