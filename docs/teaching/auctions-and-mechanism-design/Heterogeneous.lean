/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction
import MathlibExt.GameTheory.MechanismDesign.SingleItemReserveAuction
import MathlibExt.GameTheory.MechanismDesign.UniformTwoReserve
import MathlibExt.GameTheory.MechanismDesign.SequentialPostedPriceRevenue
import Mathlib.MeasureTheory.Integral.Layercake

/-! # Heterogeneous uniform bidders: exact receipts and expectations

A client of the actual auction modules for Exercises 9.2, 11.3, 13.1 and 15.3. Bidders are
indexed from `0`, so the course's bidder `k` is index `k - 1` here. Bidder `i` has a value
uniform on `[0, h i]`, and every expectation integrates the realized receipt of an actual
auction rule against the product of the bidders' value laws; no value is sampled.

* Optimal auction: the receipt is the sum of the virtual-score auction's payments. Myerson's
  identity turns its expectation into expected virtual surplus, which on the support box is
  `max 0 (maxᵢ (2 vᵢ - h i))`. The layer-cake formula then integrates `1 - ∏ᵢ Fᵢ`, where `Fᵢ`
  is the distribution function of bidder `i`'s positive virtual value
  (`integral_optimalPay_unif`).
* Second price with a reserve, and Vickrey: the event that the receipt exceeds a level is a box
  or the complement of a box, whose probability is a product of uniform distribution functions.
* Fixed-order offers: the receipt is the total payment of the sequential posted-price mechanism
  `SingleItemPricing.sequentialPostedPrice 1 p` (identity order, ties accept); its expectation
  is the product formula `SingleItemPricing.sequentialPostedPriceRevenue_eq`.
* Reserve rules are kept apart: `SingleItemReserveAuction.reservePay` sells only above the
  reserve (strict), `SingleItemPricing.reserveReceipt` also sells at the reserve (weak).

Results: `optimalRevenue_h2` (`31/48`), `profile_high`, `profile_low`, `isGreatest_h2` and
`optimal_h2_measurable_integrable` (9.2); `distinctPriors` (`1/4`, `29/600`, `0`; 11.3);
`optimalRevenue_h3` (`143/192`), `isLeast_offerPrice`, `trace_offers`, `optimal_at_trace` and
`offerRevenue_h3` (13.1); `commonReserve_not_optimal` (`25/48 < 31/48`),
`strictReserveRevenue_h2`, `reserve_tie_profile` and `profile_reserve_vs_vickrey` (15.3).
-/

open MeasureTheory Set Function
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction
open MathlibExt.GameTheory.MechanismDesign.SingleItemReserveAuction

namespace AtlasTeaching.Auctions.Heterogeneous

/-! ## Uniform value laws -/

/-- The uniform density `1 / h i` on `[0, h i]`. -/
noncomputable def unif {n : ℕ} (h : Fin n → ℝ) (i : Fin n) (_ : ℝ) : ℝ := 1 / h i

/-- The product of the bidders' uniform value laws. -/
noncomputable abbrev lawU {n : ℕ} (h : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi (valueLaw (unif h) (fun _ => 0) h)

theorem unif_integral {n : ℕ} {h : Fin n → ℝ} (hh : ∀ i, 0 < h i) (i : Fin n) :
    ∫ t in (0 : ℝ)..h i, unif h i t = 1 := by
  simp only [unif, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp [(hh i).ne']

/-- The virtual value of the uniform law on `[0, h i]` is `2 t - h i`. -/
theorem virtualValue_unif {n : ℕ} {h : Fin n → ℝ} (hh : ∀ i, 0 < h i)
    (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, unif h i t = 1) (i : Fin n) (t : ℝ) :
    virtualValue (unif h i) 0 (h i) (hf1 i) t = 2 * t - h i := by
  have hi := (hh i).ne'
  simp only [virtualValue, unif, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp
  ring

theorem score_unif {n : ℕ} {h : Fin n → ℝ} (hh : ∀ i, 0 < h i)
    (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, unif h i t = 1) (i : Fin n) {z : ℝ}
    (hz : z ∈ Icc 0 (h i)) : score (unif h) h hf1 i z = 2 * z - h i :=
  (score_of_mem i hz).trans (virtualValue_unif hh hf1 i z)

theorem unif_cont {n : ℕ} (h : Fin n → ℝ) (i : Fin n) : ContinuousOn (unif h i) (Icc 0 (h i)) :=
  continuousOn_const

theorem unif_pos {n : ℕ} {h : Fin n → ℝ} (hh : ∀ i, 0 < h i) (i : Fin n) :
    ∀ t ∈ Icc 0 (h i), 0 < unif h i t :=
  fun _ _ => one_div_pos.2 (hh i)

theorem unif_reg {n : ℕ} {h : Fin n → ℝ} (hh : ∀ i, 0 < h i)
    (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, unif h i t = 1) (i : Fin n) :
    MonotoneOn (virtualValue (unif h i) 0 (h i) (hf1 i)) (Icc 0 (h i)) := fun s _ t _ hst => by
  rw [virtualValue_unif hh hf1, virtualValue_unif hh hf1]; linarith

theorem isProb_valueLaw {n : ℕ} {h : Fin n → ℝ} (hh : ∀ i, 0 < h i) (i : Fin n) :
    IsProbabilityMeasure (valueLaw (unif h) (fun _ => 0) h i) :=
  SingleParameter.isProbabilityMeasure_valueLaw (hh i) (unif_cont h i) (unif_pos hh i)
    (unif_integral hh i)

theorem isProbabilityMeasure_lawU {n : ℕ} {h : Fin n → ℝ} (hh : ∀ i, 0 < h i) :
    IsProbabilityMeasure (lawU h) := by
  have := isProb_valueLaw hh
  infer_instance

/-- The value law is Lebesgue measure on `[0, h i]` scaled by `1 / h i`. -/
theorem valueLaw_unif {n : ℕ} (h : Fin n → ℝ) (i : Fin n) :
    valueLaw (unif h) (fun _ => 0) h i =
      ENNReal.ofReal (1 / h i) • volume.restrict (Icc 0 (h i)) := by
  simp only [valueLaw, unif]
  exact withDensity_const _

theorem valueLaw_unif_real {n : ℕ} {h : Fin n → ℝ} (hh : ∀ i, 0 < h i) (i : Fin n) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (valueLaw (unif h) (fun _ => 0) h i).real s = volume.real (s ∩ Icc 0 (h i)) / h i := by
  rw [valueLaw_unif, measureReal_def, smul_apply, Measure.restrict_apply hs, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (one_div_pos.2 (hh i)).le, ← measureReal_def]
  ring

/-- `P(vᵢ ≤ c) = min c (h i) / h i` for `c ≥ 0`. -/
theorem law_Iic {n : ℕ} {h : Fin n → ℝ} (hh : ∀ i, 0 < h i) (i : Fin n) {c : ℝ} (hc : 0 ≤ c) :
    (valueLaw (unif h) (fun _ => 0) h i).real (Iic c) = min c (h i) / h i := by
  rw [valueLaw_unif_real hh i measurableSet_Iic]
  have e : Iic c ∩ Icc 0 (h i) = Icc 0 (min c (h i)) := by
    ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]; tauto
  rw [e, measureReal_def, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal (le_min hc (hh i).le)]

/-- `P(vᵢ < c) = min c (h i) / h i` for `c ≥ 0`. -/
theorem law_Iio {n : ℕ} {h : Fin n → ℝ} (hh : ∀ i, 0 < h i) (i : Fin n) {c : ℝ} (hc : 0 ≤ c) :
    (valueLaw (unif h) (fun _ => 0) h i).real (Iio c) = min c (h i) / h i := by
  rw [valueLaw_unif_real hh i measurableSet_Iio]
  rcases le_or_gt c (h i) with hle | hlt
  · have e : Iio c ∩ Icc 0 (h i) = Ico 0 c := by
      ext y; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
      constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
    rw [e, measureReal_def, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hc,
      min_eq_left hle]
  · have e : Iio c ∩ Icc 0 (h i) = Icc 0 (h i) := by
      ext y; simp only [mem_inter_iff, mem_Iio, mem_Icc]
      constructor
      · rintro ⟨-, h2⟩; exact h2
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1, h2⟩
    rw [e, measureReal_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (hh i).le,
      min_eq_right hlt.le]

/-- `P(vᵢ > c) = max (h i - c) 0 / h i` for `c ≥ 0`. -/
theorem law_Ioi {n : ℕ} {h : Fin n → ℝ} (hh : ∀ i, 0 < h i) (i : Fin n) {c : ℝ} (hc : 0 ≤ c) :
    (valueLaw (unif h) (fun _ => 0) h i).real (Ioi c) = max (h i - c) 0 / h i := by
  rw [valueLaw_unif_real hh i measurableSet_Ioi]
  have e : Ioi c ∩ Icc 0 (h i) = Ioc c (h i) := by
    ext y; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, h2⟩
  rw [e, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal']

/-- `P(vᵢ ≥ c) = max (h i - c) 0 / h i` for `c ≥ 0`. -/
theorem law_Ici {n : ℕ} {h : Fin n → ℝ} (hh : ∀ i, 0 < h i) (i : Fin n) {c : ℝ} (hc : 0 ≤ c) :
    (valueLaw (unif h) (fun _ => 0) h i).real (Ici c) = max (h i - c) 0 / h i := by
  rw [valueLaw_unif_real hh i measurableSet_Ici]
  have e : Ici c ∩ Icc 0 (h i) = Icc c (h i) := by
    ext y; simp only [mem_inter_iff, mem_Ici, mem_Icc]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, h2⟩
  rw [e, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal']

theorem law_univ {n : ℕ} {h : Fin n → ℝ} (hh : ∀ i, 0 < h i) (i : Fin n) :
    (valueLaw (unif h) (fun _ => 0) h i).real univ = 1 := by
  have := isProb_valueLaw hh i
  exact probReal_univ

/-- Probability of a box under a product law: the product of the marginal probabilities. -/
theorem pi_real_box {n : ℕ} {μ : Fin n → Measure ℝ} [∀ i, SigmaFinite (μ i)] (s : Fin n → Set ℝ) :
    (Measure.pi μ).real (univ.pi s) = ∏ i, (μ i).real (s i) := by
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

/-- Almost every profile has coordinate `i` different from `c`. -/
theorem ae_ne_lawU {n : ℕ} {h : Fin n → ℝ} (hh : ∀ i, 0 < h i) (i : Fin n) (c : ℝ) :
    ∀ᵐ t ∂lawU h, t i ≠ c := by
  have := isProb_valueLaw hh
  have h1 : ∀ᵐ x ∂(valueLaw (unif h) (fun _ => 0) h i), x ≠ c := by
    change ∀ᵐ x ∂((volume.restrict (Icc (0 : ℝ) (h i))).withDensity
      fun t => ENNReal.ofReal (unif h i t)), x ≠ c
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae (Measure.ae_ne volume c))
  exact Measure.tendsto_eval_ae_ae.eventually h1

/-! ## Layer cake and polynomial integrals -/

/-- **Layer cake on a probability space.** A nonnegative integrable receipt that never exceeds
`H` has expectation `∫₀ᴴ P(receipt > y) dy`. -/
theorem integral_eq_layer {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : Integrable g μ) (hg0 : 0 ≤ᵐ[μ] g) {H : ℝ} (hH : 0 ≤ H)
    (hzero : ∀ y, H < y → μ.real {t | y < g t} = 0) :
    ∫ t, g t ∂μ = ∫ y in (0 : ℝ)..H, μ.real {t | y < g t} := by
  rw [hg.integral_eq_integral_meas_lt hg0,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self,
    intervalIntegral.integral_of_le hH]
  rintro y ⟨hy0, hy⟩
  simp only [mem_Ioc, not_and, not_le] at hy
  exact hzero y (hy hy0)

/-- The level probability `y ↦ P(receipt > y)` is antitone, hence integrable on intervals. -/
theorem antitone_level {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (g : α → ℝ) : Antitone fun y => μ.real {t | y < g t} := fun _ _ hyy =>
  measureReal_mono fun _ ht => lt_of_le_of_lt hyy ht

/-- Integral of a cubic polynomial by its antiderivative. -/
theorem integral_cubic (a b c₀ c₁ c₂ c₃ : ℝ) :
    ∫ y in a..b, (c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3) =
      (c₀ * b + c₁ * b ^ 2 / 2 + c₂ * b ^ 3 / 3 + c₃ * b ^ 4 / 4) -
        (c₀ * a + c₁ * a ^ 2 / 2 + c₂ * a ^ 3 / 3 + c₃ * a ^ 4 / 4) := by
  have hd : ∀ y ∈ uIcc a b, HasDerivAt
      (fun y : ℝ => c₀ * y + c₁ * y ^ 2 / 2 + c₂ * y ^ 3 / 3 + c₃ * y ^ 4 / 4)
      (c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3) y := by
    intro y _
    have h1 := (hasDerivAt_id y).const_mul c₀
    have h2 := ((hasDerivAt_pow 2 y).const_mul c₁).div_const 2
    have h3 := ((hasDerivAt_pow 3 y).const_mul c₂).div_const 3
    have h4 := ((hasDerivAt_pow 4 y).const_mul c₃).div_const 4
    convert ((h1.add h2).add h3).add h4 using 1
    · funext x; simp only [Pi.add_apply, id]
    · norm_num; ring
  have hc : Continuous fun y : ℝ => c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3 := by fun_prop
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable a b)

/-! ## Expected optimal revenue for uniform bidders -/

/-- `max 0 (maxᵢ sᵢ)`: the positive part of the largest score. -/
noncomputable def posMax {n : ℕ} [NeZero n] (s : Fin n → ℝ) : ℝ :=
  max 0 (Finset.univ.sup' Finset.univ_nonempty s)

theorem posMax_nonneg {n : ℕ} [NeZero n] (s : Fin n → ℝ) : 0 ≤ posMax s := le_max_left _ _

/-- The score winner collects exactly the positive part of the largest score. -/
theorem sum_mul_scoreWinAlloc_eq {n : ℕ} [NeZero n] (s : Fin n → ℝ) :
    ∑ j, s j * scoreWinAlloc s j = posMax s := by
  obtain ⟨h0, hk⟩ := le_sum_mul_scoreWinAlloc s
  apply le_antisymm
  · have hM : 0 ≤ posMax s := le_max_left _ _
    have hle : ∀ j, s j ≤ posMax s := fun j =>
      (Finset.le_sup' s (Finset.mem_univ j)).trans (le_max_right _ _)
    have hfe := scoreWinAlloc_mem_feasibleSet s
    calc ∑ j, s j * scoreWinAlloc s j ≤ ∑ j, posMax s * scoreWinAlloc s j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hle j) (hfe.1 j)
      _ = posMax s * ∑ j, scoreWinAlloc s j := (Finset.mul_sum _ _ _).symm
      _ ≤ posMax s := mul_le_of_le_one_right hM hfe.2
  · exact max_le h0 (Finset.sup'_le _ _ fun j _ => hk j)

/-- The event that the largest positive virtual value exceeds `y > 0` is the complement of the
box `{vᵢ ≤ (h i + y) / 2 for all i}`. -/
theorem setOf_lt_posMax {n : ℕ} [NeZero n] (h : Fin n → ℝ) {y : ℝ} (hy : 0 < y) :
    {t : Fin n → ℝ | y < posMax fun i => 2 * t i - h i} =
      (univ.pi fun i => Iic ((h i + y) / 2))ᶜ := by
  ext t
  simp only [posMax, mem_ofPred_eq, lt_max_iff, Finset.lt_sup'_iff, Finset.mem_univ, true_and,
    mem_compl_iff, mem_univ_pi, mem_Iic, not_forall, not_le]
  constructor
  · rintro (h0 | ⟨i, hi⟩)
    · exact absurd h0 (not_lt.2 hy.le)
    · exact ⟨i, by linarith⟩
  · rintro ⟨i, hi⟩
    exact Or.inr ⟨i, by linarith⟩

section Generic

variable {n : ℕ} [NeZero n] {h : Fin n → ℝ} (hh : ∀ i, 0 < h i)
  (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, unif h i t = 1)

include hh in
/-- On the support box the virtual-score auction's virtual surplus is
`max 0 (maxᵢ (2 vᵢ - h i))`. -/
theorem ae_virtualSurplus_eq :
    (fun t => ∑ i, virtualValue (unif h i) 0 (h i) (hf1 i) (t i) * optimalAlloc (unif h) h hf1 t i)
      =ᵐ[lawU h] fun t => posMax fun i => 2 * t i - h i := by
  filter_upwards [ae_all_iff.2 (ae_mem_Icc hh (unif_cont h) (unif_pos hh) hf1)] with t ht
  have hs : (fun j => score (unif h) h hf1 j (t j)) = fun j => 2 * t j - h j :=
    funext fun j => score_unif hh hf1 j (ht j)
  simp only [virtualValue_unif hh hf1]
  change ∑ i, (2 * t i - h i) * scoreWinAlloc (fun j => score (unif h) h hf1 j (t j)) i = _
  rw [hs]
  exact sum_mul_scoreWinAlloc_eq _

include hh hf1 in
theorem integrable_posMax :
    Integrable (fun t : Fin n → ℝ => posMax fun i => 2 * t i - h i) (lawU h) := by
  have := isProbabilityMeasure_lawU hh
  have hc : Continuous fun t : Fin n → ℝ => posMax fun i => 2 * t i - h i := by
    unfold posMax
    exact continuous_const.max (Continuous.finset_sup'_apply _ fun i _ => by fun_prop)
  refine Integrable.of_bound hc.aestronglyMeasurable (∑ j, h j) ?_
  filter_upwards [ae_all_iff.2 (ae_mem_Icc hh (unif_cont h) (unif_pos hh) hf1)] with t ht
  rw [Real.norm_of_nonneg (posMax_nonneg _)]
  refine max_le (Finset.sum_nonneg fun j _ => (hh j).le) (Finset.sup'_le _ _ fun i _ => ?_)
  have := (ht i).2
  have := Finset.single_le_sum (fun j _ => (hh j).le) (Finset.mem_univ i)
  linarith

include hh in
/-- **Expected optimal revenue for independent uniform bidders**, as the layer-cake integral of
the survival function of the largest positive virtual value:
`∫₀ᴴ (1 - ∏ᵢ P(vᵢ ≤ (h i + y) / 2)) dy` for any `H` at least every `h i`. -/
theorem integral_optimalPay_unif {H : ℝ} (hH : ∀ i, h i ≤ H) :
    ∫ t, ∑ i, optimalPay (unif h) h hf1 t i ∂(lawU h) =
      ∫ y in (0 : ℝ)..H, (1 - ∏ i, min ((h i + y) / 2) (h i) / h i) := by
  have := isProbabilityMeasure_lawU hh
  have := isProb_valueLaw hh
  have hH0 : 0 ≤ H := (hh 0).le.trans (hH 0)
  rw [integral_sum_optimalPay_eq hh (unif_cont h) (unif_pos hh) (unif_reg hh hf1),
    integral_congr_ae (ae_virtualSurplus_eq hh hf1)]
  have hlev : ∀ y, 0 < y → (lawU h).real {t | y < posMax fun i => 2 * t i - h i} =
      1 - ∏ i, min ((h i + y) / 2) (h i) / h i := by
    intro y hy
    rw [setOf_lt_posMax h hy, measureReal_compl (MeasurableSet.univ_pi fun _ => measurableSet_Iic),
      probReal_univ, pi_real_box]
    congr 1
    exact Finset.prod_congr rfl fun i _ => law_Iic hh i (by linarith [hh i])
  rw [integral_eq_layer (integrable_posMax hh hf1) (ae_of_all _ fun t => posMax_nonneg _) hH0]
  · refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy => ?_)
    rw [uIoc_of_le hH0] at hy
    exact hlev y hy.1
  · intro y hy
    rw [hlev y (by linarith), Finset.prod_eq_one fun i _ => ?_, sub_self]
    rw [min_eq_right (by linarith [hH i, hh i]), div_self (hh i).ne']

end Generic

/-! ## Exercise 9.2: two heterogeneous bidders -/

/-- Bidder `0` is uniform on `[0, 1]` and bidder `1` on `[0, 2]`. -/
def h2 : Fin 2 → ℝ := ![1, 2]

theorem h2_pos (i : Fin 2) : 0 < h2 i := by fin_cases i <;> norm_num [h2]

theorem hf2 (i : Fin 2) : ∫ t in (0 : ℝ)..h2 i, unif h2 i t = 1 := unif_integral h2_pos i

/-- Virtual values `2 v - 1` and `2 v - 2`. -/
example (t : ℝ) : virtualValue (unif h2 0) 0 (h2 0) (hf2 0) t = 2 * t - 1 ∧
    virtualValue (unif h2 1) 0 (h2 1) (hf2 1) t = 2 * t - 2 := by
  rw [virtualValue_unif h2_pos hf2, virtualValue_unif h2_pos hf2]
  norm_num [h2]

/-- **(b) The optimal expected revenue is `31/48`**: the virtual-score auction's payments
integrated against the product of `U[0,1]` and `U[0,2]`. The survival function is
`1 - (1 + y)(2 + y)/8` on `[0, 1]` and `1 - (2 + y)/4` on `[1, 2]`. -/
theorem optimalRevenue_h2 :
    ∫ t, ∑ i, optimalPay (unif h2) h2 hf2 t i ∂(lawU h2) = 31 / 48 := by
  rw [integral_optimalPay_unif h2_pos hf2 (H := 2) (fun i => by fin_cases i <;> norm_num [h2])]
  simp only [Fin.prod_univ_two, h2, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hc : Continuous fun y : ℝ => 1 - min ((1 + y) / 2) 1 / 1 * (min ((2 + y) / 2) 2 / 2) := by
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have e1 : ∫ y in (0 : ℝ)..1, (1 - min ((1 + y) / 2) 1 / 1 * (min ((2 + y) / 2) 2 / 2)) =
      ∫ y in (0 : ℝ)..1, (3 / 4 + (-3 / 8) * y + (-1 / 8) * y ^ 2 + 0 * y ^ 3) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le zero_le_one] at hy
    rw [min_eq_left (by linarith [hy.2]), min_eq_left (by linarith [hy.2])]
    ring
  have e2 : ∫ y in (1 : ℝ)..2, (1 - min ((1 + y) / 2) 1 / 1 * (min ((2 + y) / 2) 2 / 2)) =
      ∫ y in (1 : ℝ)..2, (1 / 2 + (-1 / 4) * y + 0 * y ^ 2 + 0 * y ^ 3) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le one_le_two] at hy
    rw [min_eq_right (by linarith [hy.1]), min_eq_left (by linarith [hy.2])]
    ring
  rw [e1, e2, integral_cubic, integral_cubic]
  norm_num


/-! ### Score winners for two and three bidders -/

theorem win0_two {a b : ℝ} (ha : 0 < a) (hb : b ≤ a) : scoreWinAlloc ![a, b] 0 = 1 :=
  scoreWinAlloc_of_isScoreWinner ⟨ha, fun j => by fin_cases j <;> simp [hb],
    fun j hj => absurd hj (Fin.not_lt_zero j)⟩

theorem lose0_two {a b : ℝ} (h : a < b) : scoreWinAlloc ![a, b] 0 = 0 :=
  scoreWinAlloc_of_not_isScoreWinner fun hw => by
    have := hw.2.1 1
    simp at this
    linarith

theorem lose0_two' {a b : ℝ} (h : a ≤ 0) : scoreWinAlloc ![a, b] 0 = 0 :=
  scoreWinAlloc_of_not_isScoreWinner fun hw => by
    have := hw.1
    simp at this
    linarith

theorem win1_two {a b : ℝ} (hb : 0 < b) (hab : a < b) : scoreWinAlloc ![a, b] 1 = 1 :=
  scoreWinAlloc_of_isScoreWinner ⟨hb, fun j => by fin_cases j <;> simp [hab.le],
    fun j hj => by
      fin_cases j
      · simpa using hab
      · exact absurd hj (by decide)⟩

theorem lose1_two {a b : ℝ} (h : b ≤ max a 0) : scoreWinAlloc ![a, b] 1 = 0 :=
  scoreWinAlloc_of_not_isScoreWinner fun hw => by
    have h1 := hw.1
    have h2 := hw.2.2 0 (by decide)
    simp at h1 h2
    rcases le_max_iff.1 h with h' | h' <;> linarith

/-! ### Threshold payments of the virtual-score auction -/

section Threshold

variable {n : ℕ} {h : Fin n → ℝ} (hh : ∀ i, 0 < h i)
  (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, unif h i t = 1)

include hh in
/-- **A winner pays its critical value.** If bidder `i`'s own-report allocation is `0` below `c`
and `1` above `c` on `[0, t i]`, and `c < t i`, the payment is `c`. -/
theorem optimalPay_eq_threshold {t : Fin n → ℝ} {i : Fin n} {c : ℝ} (hc : 0 ≤ c)
    (hct : c < t i) (h0 : ∀ z, 0 ≤ z → z < c → optimalAlloc (unif h) h hf1 (update t i z) i = 0)
    (h1 : ∀ z, c < z → z ≤ t i → optimalAlloc (unif h) h hf1 (update t i z) i = 1) :
    optimalPay (unif h) h hf1 t i = c := by
  have hm := monotone_optimalAlloc_update hh (unif_reg hh hf1) t i
  have hint := integral_step_eq hm (hc.trans hct.le) h0 h1 hc
  change myersonPayment (fun z => optimalAlloc (unif h) h hf1 (update t i z) i) (t i) = c
  rw [myersonPayment, hint, h1 (t i) hct le_rfl, max_eq_left (by linarith)]
  ring

include hh in
/-- **A loser pays nothing.** If the own report is below the critical value `c`, the payment
is `0`. -/
theorem optimalPay_eq_zero_of_lt {t : Fin n → ℝ} {i : Fin n} {c : ℝ} (hc : 0 ≤ c)
    (hti : 0 ≤ t i) (htc : t i < c)
    (h0 : ∀ z, 0 ≤ z → z < c → optimalAlloc (unif h) h hf1 (update t i z) i = 0) :
    optimalPay (unif h) h hf1 t i = 0 := by
  have hm := monotone_optimalAlloc_update hh (unif_reg hh hf1) t i
  have hint := integral_step_eq hm hti h0 (fun z hz hz' => absurd (hz.trans_le hz') (by linarith))
    hc
  change myersonPayment (fun z => optimalAlloc (unif h) h hf1 (update t i z) i) (t i) = 0
  rw [myersonPayment, hint, h0 (t i) hti htc, max_eq_right (by linarith)]
  ring

end Threshold

/-! ### (a) Winners and payments at two profiles -/

theorem scores_h2 {t : Fin 2 → ℝ} (h0 : t 0 ∈ Icc 0 1) (h1 : t 1 ∈ Icc 0 2) :
    (fun j => score (unif h2) h2 hf2 j (t j)) = ![2 * t 0 - 1, 2 * t 1 - 2] := by
  funext j
  fin_cases j
  · simpa [h2] using score_unif h2_pos hf2 0 (z := t 0) (by simpa [h2] using h0)
  · simpa [h2] using score_unif h2_pos hf2 1 (z := t 1) (by simpa [h2] using h1)

theorem optimalAlloc_h2 {t : Fin 2 → ℝ} (h0 : t 0 ∈ Icc 0 1) (h1 : t 1 ∈ Icc 0 2) (i : Fin 2) :
    optimalAlloc (unif h2) h2 hf2 t i = scoreWinAlloc ![2 * t 0 - 1, 2 * t 1 - 2] i := by
  change scoreWinAlloc (fun j => score (unif h2) h2 hf2 j (t j)) i = _
  rw [scores_h2 h0 h1]

/-- At `(4/5, 6/5)` the virtual values are `(3/5, 2/5)`. Bidder `0` wins with the lower bid and
pays `7/10`, the least report whose virtual value reaches `2/5` (bidder `0` wins ties). Bidder
`1` pays nothing. The Vickrey auction would sell to bidder `1` at `4/5`. -/
theorem profile_high :
    optimalAlloc (unif h2) h2 hf2 ![4 / 5, 6 / 5] 0 = 1 ∧
    optimalAlloc (unif h2) h2 hf2 ![4 / 5, 6 / 5] 1 = 0 ∧
    optimalPay (unif h2) h2 hf2 ![4 / 5, 6 / 5] 0 = 7 / 10 ∧
    optimalPay (unif h2) h2 hf2 ![4 / 5, 6 / 5] 1 = 0 ∧
    vickreyWinner (![4 / 5, 6 / 5] : Fin 2 → ℝ) = 1 ∧
    vickreyPrice (![4 / 5, 6 / 5] : Fin 2 → ℝ) = 4 / 5 := by
  have m0 : ∀ z ∈ Icc (0 : ℝ) 1, update (![4 / 5, 6 / 5] : Fin 2 → ℝ) 0 z = ![z, 6 / 5] :=
    fun z _ => by funext j; fin_cases j <;> simp
  have m1 : ∀ z ∈ Icc (0 : ℝ) 2, update (![4 / 5, 6 / 5] : Fin 2 → ℝ) 1 z = ![4 / 5, z] :=
    fun z _ => by funext j; fin_cases j <;> simp
  have a0 : optimalAlloc (unif h2) h2 hf2 ![4 / 5, 6 / 5] 0 = 1 := by
    rw [optimalAlloc_h2 (by norm_num) (by norm_num)]
    exact win0_two (by norm_num) (by norm_num)
  have a1 : optimalAlloc (unif h2) h2 hf2 ![4 / 5, 6 / 5] 1 = 0 := by
    rw [optimalAlloc_h2 (by norm_num) (by norm_num)]
    exact lose1_two (by norm_num)
  refine ⟨a0, a1, ?_, ?_, ?_, ?_⟩
  · refine optimalPay_eq_threshold h2_pos hf2 (c := 7 / 10) (by norm_num) (by norm_num)
      (fun z hz hzc => ?_) (fun z hcz hzt => ?_)
    · have hz' : z ∈ Icc (0 : ℝ) 1 := ⟨hz, by linarith⟩
      rw [m0 z hz', optimalAlloc_h2 (by simpa using hz') (by norm_num)]
      exact lose0_two (by simp; linarith)
    · have hz' : z ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by simp at hzt; linarith⟩
      rw [m0 z hz', optimalAlloc_h2 (by simpa using hz') (by norm_num)]
      exact win0_two (by simp; linarith) (by simp; linarith)
  · refine optimalPay_eq_zero_of_lt h2_pos hf2 (c := 13 / 10) (by norm_num) (by norm_num)
      (by norm_num) (fun z hz hzc => ?_)
    have hz' : z ∈ Icc (0 : ℝ) 2 := ⟨hz, by linarith⟩
    rw [m1 z hz', optimalAlloc_h2 (by norm_num) (by simpa using hz')]
    exact lose1_two (by simp; norm_num; linarith)
  · rw [SingleItemPricing.vickreyWinner_finTwo]; norm_num
  · rw [SingleItemPricing.vickreyPrice_finTwo]; norm_num

/-- At `(3/10, 6/5)` the virtual values are `(-2/5, 2/5)`. Bidder `1` wins and pays `1`, the
infimum of its winning reports, which is not itself winning; bidder `0` pays nothing. Vickrey
would charge bidder `1` only `3/10`. -/
theorem profile_low :
    optimalAlloc (unif h2) h2 hf2 ![3 / 10, 6 / 5] 0 = 0 ∧
    optimalAlloc (unif h2) h2 hf2 ![3 / 10, 6 / 5] 1 = 1 ∧
    optimalPay (unif h2) h2 hf2 ![3 / 10, 6 / 5] 0 = 0 ∧
    optimalPay (unif h2) h2 hf2 ![3 / 10, 6 / 5] 1 = 1 ∧
    vickreyWinner (![3 / 10, 6 / 5] : Fin 2 → ℝ) = 1 ∧
    vickreyPrice (![3 / 10, 6 / 5] : Fin 2 → ℝ) = 3 / 10 := by
  have m0 : ∀ z ∈ Icc (0 : ℝ) 1, update (![3 / 10, 6 / 5] : Fin 2 → ℝ) 0 z = ![z, 6 / 5] :=
    fun z _ => by funext j; fin_cases j <;> simp
  have m1 : ∀ z ∈ Icc (0 : ℝ) 2, update (![3 / 10, 6 / 5] : Fin 2 → ℝ) 1 z = ![3 / 10, z] :=
    fun z _ => by funext j; fin_cases j <;> simp
  have a0 : optimalAlloc (unif h2) h2 hf2 ![3 / 10, 6 / 5] 0 = 0 := by
    rw [optimalAlloc_h2 (by norm_num) (by norm_num)]
    exact lose0_two' (by norm_num)
  have a1 : optimalAlloc (unif h2) h2 hf2 ![3 / 10, 6 / 5] 1 = 1 := by
    rw [optimalAlloc_h2 (by norm_num) (by norm_num)]
    exact win1_two (by norm_num) (by norm_num)
  refine ⟨a0, a1, ?_, ?_, ?_, ?_⟩
  · refine optimalPay_eq_zero_of_lt h2_pos hf2 (c := 7 / 10) (by norm_num) (by norm_num)
      (by norm_num) (fun z hz hzc => ?_)
    have hz' : z ∈ Icc (0 : ℝ) 1 := ⟨hz, by linarith⟩
    rw [m0 z hz', optimalAlloc_h2 (by simpa using hz') (by norm_num)]
    rcases le_or_gt z (1 / 2) with hle | hlt
    · exact lose0_two' (by simp; linarith)
    · exact lose0_two (by simp; norm_num; linarith)
  · refine optimalPay_eq_threshold h2_pos hf2 (c := 1) (by norm_num) (by norm_num)
      (fun z hz hzc => ?_) (fun z hcz hzt => ?_)
    · have hz' : z ∈ Icc (0 : ℝ) 2 := ⟨hz, by linarith⟩
      rw [m1 z hz', optimalAlloc_h2 (by norm_num) (by simpa using hz')]
      exact lose1_two (by simp; norm_num; linarith)
    · have hz' : z ∈ Icc (0 : ℝ) 2 := ⟨by linarith, by simp at hzt; linarith⟩
      rw [m1 z hz', optimalAlloc_h2 (by norm_num) (by simpa using hz')]
      exact win1_two (by simp; linarith) (by simp; norm_num; linarith)
  · rw [SingleItemPricing.vickreyWinner_finTwo]; norm_num
  · rw [SingleItemPricing.vickreyPrice_finTwo]; norm_num

/-! ### (b) and (c): optimality, measurability and integrability -/

/-- `31/48` is the greatest expected revenue over all feasible Bayesian incentive-compatible,
interim individually rational mechanisms with integrable payments, and the virtual-score
auction attains it. -/
theorem isGreatest_h2 :
    IsGreatest {R | ∃ p x, IsFeasibleBICIR (unif h2) h2 p x ∧ R = ∫ t, ∑ i, x t i ∂(lawU h2)}
      (31 / 48) := by
  rw [← optimalRevenue_h2]
  exact isGreatest_optimalRevenue h2_pos (unif_cont h2) (unif_pos h2_pos) (unif_reg h2_pos hf2)

/-- **(c)** The optimal mechanism's allocation and payments are measurable, and its payments
are integrable jointly and in every own-report slice. -/
theorem optimal_h2_measurable_integrable :
    (∀ i, Measurable fun t => optimalAlloc (unif h2) h2 hf2 t i) ∧
    (∀ i, Measurable fun t => optimalPay (unif h2) h2 hf2 t i) ∧
    (∀ i, Integrable (fun t => optimalPay (unif h2) h2 hf2 t i) (lawU h2)) ∧
    (∀ i s, Integrable (fun t => optimalPay (unif h2) h2 hf2 (update t i s) i) (lawU h2)) :=
  ⟨measurable_optimalAlloc h2_pos (unif_cont h2) (unif_pos h2_pos),
    measurable_optimalPay h2_pos (unif_cont h2) (unif_pos h2_pos),
    integrable_optimalPay h2_pos (unif_cont h2) (unif_pos h2_pos),
    integrable_optimalPay_update h2_pos (unif_cont h2) (unif_pos h2_pos)⟩


/-! ## Exercise 15.3: a common reserve, and the decision at the reserve

For bidders uniform on `[0, 1]` and `[0, 2]`, second price with the common reserve `1/2` earns
`25/48`, whether a bid equal to the reserve buys or not, while the optimum is `31/48`. -/

/-- The level sets of the second-price receipt with reserve `1/2`, when a bid equal to the
reserve buys: below `1/2` the receipt exceeds `y` exactly when something is sold. -/
theorem setOf_lt_weakReceipt_low {y : ℝ} (hy0 : 0 < y) (hy : y < 1 / 2) :
    {t : Fin 2 → ℝ | y < if 1 / 2 ≤ max (t 0) (t 1) then max (1 / 2) (min (t 0) (t 1)) else 0} =
      (univ.pi fun _ => Iio (1 / 2))ᶜ := by
  ext t
  simp only [mem_ofPred_eq, mem_compl_iff, mem_univ_pi, Fin.forall_fin_two, mem_Iio,
    not_and_or, not_lt]
  constructor
  · intro hlt
    split_ifs at hlt with hs
    · exact le_max_iff.1 hs
    · linarith
  · intro hs
    rw [ite_eq_left (le_max_iff.2 hs)]
    exact lt_of_lt_of_le hy (le_max_left _ _)

/-- Above `1/2` the receipt exceeds `y` exactly when both values do. -/
theorem setOf_lt_weakReceipt_high {y : ℝ} (hy : 1 / 2 ≤ y) :
    {t : Fin 2 → ℝ | y < if 1 / 2 ≤ max (t 0) (t 1) then max (1 / 2) (min (t 0) (t 1)) else 0} =
      univ.pi fun _ => Ioi y := by
  ext t
  simp only [mem_ofPred_eq, mem_univ_pi, Fin.forall_fin_two, mem_Ioi]
  split_ifs with hs
  · rw [lt_max_iff, lt_min_iff]
    constructor
    · rintro (h | h)
      · linarith
      · exact h
    · exact Or.inr
  · constructor
    · intro h; linarith
    · rintro ⟨h0, -⟩
      exact absurd (le_max_iff.2 (Or.inl (by linarith))) hs

/-- The weak-rule receipt as a function of the profile. -/
noncomputable def weakReceipt (t : Fin 2 → ℝ) : ℝ :=
  if 1 / 2 ≤ max (t 0) (t 1) then max (1 / 2) (min (t 0) (t 1)) else 0

theorem weakReceipt_eq (t : Fin 2 → ℝ) :
    SingleItemPricing.reserveReceipt (1 / 2) t = weakReceipt t :=
  SingleItemPricing.reserveReceipt_finTwo (1 / 2) t

theorem weakReceipt_nonneg (t : Fin 2 → ℝ) : 0 ≤ weakReceipt t := by
  unfold weakReceipt
  split_ifs
  · exact (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (le_max_left _ _)
  · exact le_rfl

theorem measurable_weakReceipt : Measurable weakReceipt := by
  unfold weakReceipt
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  exact measurableSet_le measurable_const
    (by fun_prop : Continuous fun t : Fin 2 → ℝ => max (t 0) (t 1)).measurable

theorem integrable_weakReceipt : Integrable weakReceipt (lawU h2) := by
  have := isProbabilityMeasure_lawU h2_pos
  refine Integrable.of_bound measurable_weakReceipt.aestronglyMeasurable 2 ?_
  filter_upwards [ae_all_iff.2 (ae_mem_Icc h2_pos (unif_cont h2) (unif_pos h2_pos) hf2)]
    with t ht
  rw [Real.norm_of_nonneg (weakReceipt_nonneg t)]
  have h1 := (ht 1).2
  simp only [h2, Matrix.cons_val_one] at h1
  unfold weakReceipt
  split_ifs
  · exact max_le (by norm_num) ((min_le_right _ _).trans h1)
  · norm_num

/-- **Second price with common reserve `1/2`, a bid at the reserve buying, earns `25/48`.**
The realized receipt `max (1/2) (min v₀ v₁)` when the higher value reaches `1/2` is integrated
against `U[0,1] × U[0,2]`: it exceeds a level `y < 1/2` with probability `1 - (1/2)(1/4)` and a
level `y ≥ 1/2` with probability `(1 - y)(2 - y)/2`. -/
theorem weakReserveRevenue_h2 :
    ∫ t, SingleItemPricing.reserveReceipt (1 / 2) t ∂(lawU h2) = 25 / 48 := by
  have := isProbabilityMeasure_lawU h2_pos
  have := isProb_valueLaw h2_pos
  simp only [weakReceipt_eq]
  have hhigh : ∀ y, 1 / 2 ≤ y → (lawU h2).real {t | y < weakReceipt t} =
      max (1 - y) 0 / 1 * (max (2 - y) 0 / 2) := by
    intro y hy
    unfold weakReceipt
    rw [setOf_lt_weakReceipt_high hy, pi_real_box, Fin.prod_univ_two,
      law_Ioi h2_pos 0 (by linarith), law_Ioi h2_pos 1 (by linarith)]
    simp [h2]
  have hlow : ∀ y, 0 < y → y < 1 / 2 → (lawU h2).real {t | y < weakReceipt t} = 7 / 8 := by
    intro y hy0 hy
    unfold weakReceipt
    rw [setOf_lt_weakReceipt_low hy0 hy,
      measureReal_compl (MeasurableSet.univ_pi fun _ => measurableSet_Iio), probReal_univ,
      pi_real_box, Fin.prod_univ_two, law_Iio h2_pos 0 (by norm_num),
      law_Iio h2_pos 1 (by norm_num)]
    norm_num [h2]
  rw [integral_eq_layer integrable_weakReceipt (ae_of_all _ weakReceipt_nonneg) zero_le_one
    (fun y hy => by rw [hhigh y (by linarith), max_eq_right (by linarith)]; ring)]
  have hii : ∀ a b : ℝ, IntervalIntegrable (fun y => (lawU h2).real {t | y < weakReceipt t})
      volume a b := fun a b => (antitone_level (lawU h2) weakReceipt).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2) (hii _ _) (hii _ _)]
  have e1 : ∫ y in (0 : ℝ)..1 / 2, (lawU h2).real {t | y < weakReceipt t} =
      ∫ y in (0 : ℝ)..1 / 2, (7 / 8 + 0 * y + 0 * y ^ 2 + 0 * y ^ 3) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (1 / 2 : ℝ)] with y hy hmem
    rw [uIoc_of_le (by norm_num)] at hmem
    rw [hlow y hmem.1 (lt_of_le_of_ne hmem.2 hy)]
    ring
  have e2 : ∫ y in (1 / 2 : ℝ)..1, (lawU h2).real {t | y < weakReceipt t} =
      ∫ y in (1 / 2 : ℝ)..1, (1 + (-3 / 2) * y + (1 / 2) * y ^ 2 + 0 * y ^ 3) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le (by norm_num)] at hy
    rw [hhigh y hy.1, max_eq_left (by linarith [hy.2]), max_eq_left (by linarith [hy.2])]
    ring
  rw [e1, e2, integral_cubic, integral_cubic]
  norm_num

/-- The receipt of the score-based reserve auction (a bid equal to the reserve does not buy). -/
theorem sum_reservePay_h2 {t : Fin 2 → ℝ} (h0 : 0 ≤ t 0) (h1 : 0 ≤ t 1) :
    ∑ i, reservePay (1 / 2) t i =
      if 1 / 2 < max (t 0) (t 1) then max (1 / 2) (min (t 0) (t 1)) else 0 := by
  rw [Fin.sum_univ_two, reservePay_eq_reservePrice_mul (by norm_num) t 0 h0,
    reservePay_eq_reservePrice_mul (by norm_num) t 1 h1]
  have p0 : reservePrice (1 / 2) t 0 = max (t 1) (1 / 2) := by
    have he : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [reservePrice, he, Finset.fold_singleton]
  have p1 : reservePrice (1 / 2) t 1 = max (t 0) (1 / 2) := by
    have he : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
    rw [reservePrice, he, Finset.fold_singleton]
  have hs : (fun j => reserveScore (n := 2) (1 / 2) j (t j)) = ![t 0 - 1 / 2, t 1 - 1 / 2] := by
    funext j; fin_cases j <;> rfl
  have a : ∀ i, reserveAlloc (1 / 2) t i = scoreWinAlloc ![t 0 - 1 / 2, t 1 - 1 / 2] i := by
    intro i
    change scoreWinAlloc (fun j => reserveScore (1 / 2) j (t j)) i = _
    rw [hs]
  rw [p0, p1, a 0, a 1]
  rcases le_or_gt (t 1) (t 0) with h10 | h01
  · rcases le_or_gt (t 0) (1 / 2) with hlo | hhi
    · rw [lose0_two' (by linarith), lose1_two (by
        rw [le_max_iff]; right; linarith), ite_eq_right (by rw [max_eq_left h10]; linarith)]
      ring
    · rw [win0_two (by linarith) (by linarith), lose1_two (by
        rw [le_max_iff]; left; linarith), ite_eq_left (by rw [max_eq_left h10]; exact hhi),
        min_eq_right h10]
      simp only [mul_zero, mul_one, add_zero]
      exact max_comm _ _
  · rcases le_or_gt (t 1) (1 / 2) with hlo | hhi
    · rw [lose0_two (by linarith), lose1_two (by rw [le_max_iff]; right; linarith),
        ite_eq_right (by rw [max_eq_right h01.le]; linarith)]
      ring
    · rw [lose0_two (by linarith), win1_two (by linarith) (by linarith),
        ite_eq_left (by rw [max_eq_right h01.le]; exact hhi), min_eq_left h01.le]
      simp only [mul_zero, mul_one, zero_add]
      exact max_comm _ _

/-- **Changing the decision at a bid equal to the reserve leaves expected revenue unchanged.**
The score-based reserve auction (no sale at a bid equal to `1/2`) and the second-price rule in
which such a bid buys have the same expected receipt, `25/48`, because the event that the higher
value equals `1/2` has probability zero. -/
theorem strictReserveRevenue_h2 :
    ∫ t, ∑ i, reservePay (1 / 2) t i ∂(lawU h2) = 25 / 48 := by
  rw [← weakReserveRevenue_h2]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 (ae_mem_Icc h2_pos (unif_cont h2) (unif_pos h2_pos) hf2),
    ae_ne_lawU h2_pos 0 (1 / 2), ae_ne_lawU h2_pos 1 (1 / 2)] with t ht hn0 hn1
  rw [sum_reservePay_h2 (ht 0).1 (ht 1).1, weakReceipt_eq, weakReceipt]
  have hne : max (t 0) (t 1) ≠ 1 / 2 := by
    rcases max_choice (t 0) (t 1) with h | h <;> rw [h] <;> assumption
  by_cases hs : (1 : ℝ) / 2 < max (t 0) (t 1)
  · rw [ite_eq_left hs, ite_eq_left hs.le]
  · rw [ite_eq_right hs, ite_eq_right fun h => hs (lt_of_le_of_ne h (Ne.symm hne))]

/-- At the profile `(1/2, 1/4)` the two rules differ: the score-based auction sells nothing, while
the rule in which a bid equal to the reserve buys sells to bidder `0` at `1/2`. -/
theorem reserve_tie_profile :
    ∑ i, reservePay (1 / 2) (![1 / 2, 1 / 4] : Fin 2 → ℝ) i = 0 ∧
    SingleItemPricing.reserveReceipt (1 / 2) (![1 / 2, 1 / 4] : Fin 2 → ℝ) = 1 / 2 := by
  constructor
  · rw [sum_reservePay_h2 (by norm_num) (by norm_num)]; norm_num
  · rw [weakReceipt_eq, weakReceipt]; norm_num

/-- **(a) A common reserve of `1/2` followed by second price is not optimal for heterogeneous
uniform bidders.** The score-based reserve auction is admissible and earns `25/48`, strictly
below the greatest admissible revenue `31/48`. -/
theorem commonReserve_not_optimal :
    IsFeasibleBICIR (unif h2) h2 (reserveAlloc (1 / 2)) (reservePay (1 / 2)) ∧
    ∫ t, ∑ i, reservePay (1 / 2) t i ∂(lawU h2) = 25 / 48 ∧
    IsGreatest {R | ∃ p x, IsFeasibleBICIR (unif h2) h2 p x ∧ R = ∫ t, ∑ i, x t i ∂(lawU h2)}
      (31 / 48) ∧
    (25 : ℝ) / 48 < 31 / 48 :=
  ⟨isFeasibleBICIR_scoreAuction (measurable_reserveScore _) (monotone_reserveScore _) h2_pos
      (unif_cont h2) (unif_pos h2_pos) hf2,
    strictReserveRevenue_h2, isGreatest_h2, by norm_num⟩

/-- **(c)** At `(4/5, 1/10)` the reserve auction collects `1/2`; at `(4/5, 1/10, 1/5)` the
three-bidder Vickrey auction collects `1/5`. -/
theorem profile_reserve_vs_vickrey :
    SingleItemPricing.reserveReceipt (1 / 2) (![4 / 5, 1 / 10] : Fin 2 → ℝ) = 1 / 2 ∧
    vickreyPrice (![4 / 5, 1 / 10, 1 / 5] : Fin 3 → ℝ) = 1 / 5 := by
  constructor
  · rw [weakReceipt_eq, weakReceipt]; norm_num
  · have hw : vickreyWinner (![4 / 5, 1 / 10, 1 / 5] : Fin 3 → ℝ) = 0 := by
      have hm := vickreyWinner_max (![4 / 5, 1 / 10, 1 / 5] : Fin 3 → ℝ) 0
      generalize hW : vickreyWinner (![4 / 5, 1 / 10, 1 / 5] : Fin 3 → ℝ) = W at hm
      fin_cases W
      · rfl
      · norm_num at hm
      · norm_num at hm
    have he : (Finset.univ.erase (0 : Fin 3)).image (![4 / 5, 1 / 10, 1 / 5] : Fin 3 → ℝ) =
        {1 / 10, 1 / 5} := by
      rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide, Finset.image_insert,
        Finset.image_singleton]
      rfl
    unfold vickreyPrice
    rw [dite_eq_left (by rw [hw, he]; simp)]
    simp only [hw, he]
    apply le_antisymm
    · exact Finset.max'_le _ _ _ fun y hy => by
        rw [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> norm_num
    · exact Finset.le_max' _ _ (by simp)


/-! ## Exercise 11.3: distinct priors are not interchangeable

With one `U[0,1]` bidder the optimal revenue is `1/4`. Adding a bidder whose value is
`U[0,1/10]` and running Vickrey earns `29/600`; adding a bidder whose value is `0` earns `0`. -/

/-- One bidder, uniform on `[0, 1]`. -/
def h1 : Fin 1 → ℝ := ![1]

theorem h1_pos (i : Fin 1) : 0 < h1 i := by fin_cases i; norm_num [h1]

theorem hf1 (i : Fin 1) : ∫ t in (0 : ℝ)..h1 i, unif h1 i t = 1 := unif_integral h1_pos i

/-- **The optimal one-bidder revenue is `1/4`.** -/
theorem optimalRevenue_h1 : ∫ t, ∑ i, optimalPay (unif h1) h1 hf1 t i ∂(lawU h1) = 1 / 4 := by
  rw [integral_optimalPay_unif h1_pos hf1 (H := 1) (fun i => by fin_cases i; norm_num [h1])]
  have e : ∫ y in (0 : ℝ)..1, (1 - ∏ i, min ((h1 i + y) / 2) (h1 i) / h1 i) =
      ∫ y in (0 : ℝ)..1, (1 / 2 + (-1 / 2) * y + 0 * y ^ 2 + 0 * y ^ 3) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le zero_le_one] at hy
    have e0 : h1 0 = 1 := rfl
    rw [Fin.prod_univ_one, e0, min_eq_left (by linarith [hy.2])]
    ring
  rw [e, integral_cubic]
  norm_num

theorem isGreatest_h1 :
    IsGreatest {R | ∃ p x, IsFeasibleBICIR (unif h1) h1 p x ∧ R = ∫ t, ∑ i, x t i ∂(lawU h1)}
      (1 / 4) := by
  rw [← optimalRevenue_h1]
  exact isGreatest_optimalRevenue h1_pos (unif_cont h1) (unif_pos h1_pos) (unif_reg h1_pos hf1)

/-- Bidder `0` uniform on `[0, 1]`, extra bidder `1` uniform on `[0, 1/10]`. -/
noncomputable def hx : Fin 2 → ℝ := ![1, 1 / 10]

theorem hx_pos (i : Fin 2) : 0 < hx i := by fin_cases i <;> norm_num [hx]

theorem hfx (i : Fin 2) : ∫ t in (0 : ℝ)..hx i, unif hx i t = 1 := unif_integral hx_pos i

/-- **(a) Vickrey with an extra `U[0,1/10]` bidder earns `29/600 < 1/4`.** The realized price is
the lower value; it exceeds `y` with probability `(1 - y)(1 - 10 y)` on `[0, 1/10]`. -/
theorem vickreyRevenue_hx : ∫ b, vickreyPrice b ∂(lawU hx) = 29 / 600 := by
  have := isProbabilityMeasure_lawU hx_pos
  have := isProb_valueLaw hx_pos
  simp only [SingleItemPricing.vickreyPrice_finTwo]
  have hsupp := ae_all_iff.2 (ae_mem_Icc hx_pos (unif_cont hx) (unif_pos hx_pos) hfx)
  have hint : Integrable (fun b : Fin 2 → ℝ => min (b 0) (b 1)) (lawU hx) := by
    have hc : Continuous fun b : Fin 2 → ℝ => min (b 0) (b 1) := by fun_prop
    refine Integrable.of_bound hc.aestronglyMeasurable 1 ?_
    filter_upwards [hsupp] with b hb
    rw [Real.norm_of_nonneg (le_min (hb 0).1 (hb 1).1)]
    exact (min_le_left _ _).trans (hb 0).2
  have hnn : 0 ≤ᵐ[lawU hx] fun b => min (b 0) (b 1) := by
    filter_upwards [hsupp] with b hb
    exact le_min (hb 0).1 (hb 1).1
  have hlev : ∀ y, 0 < y → (lawU hx).real {b | y < min (b 0) (b 1)} =
      max (hx 0 - y) 0 / hx 0 * (max (hx 1 - y) 0 / hx 1) := by
    intro y hy
    have e : {b : Fin 2 → ℝ | y < min (b 0) (b 1)} = univ.pi fun _ => Ioi y := by
      ext b
      simp only [mem_ofPred_eq, mem_univ_pi, Fin.forall_fin_two, mem_Ioi, lt_min_iff]
    rw [e, pi_real_box, Fin.prod_univ_two, law_Ioi hx_pos 0 hy.le, law_Ioi hx_pos 1 hy.le]
  have e0 : hx 0 = 1 := rfl
  have e1 : hx 1 = 1 / 10 := rfl
  rw [integral_eq_layer hint hnn (H := 1 / 10) (by norm_num) fun y hy => by
    rw [hlev y (by linarith), e1, max_eq_right (by linarith : (1 : ℝ) / 10 - y ≤ 0)]
    ring]
  have e : ∫ y in (0 : ℝ)..1 / 10, (lawU hx).real {b | y < min (b 0) (b 1)} =
      ∫ y in (0 : ℝ)..1 / 10, (1 + (-11) * y + 10 * y ^ 2 + 0 * y ^ 3) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy => ?_)
    rw [uIoc_of_le (by norm_num)] at hy
    rw [hlev y hy.1, e0, e1, max_eq_left (by linarith [hy.2]), max_eq_left (by linarith [hy.2])]
    ring
  rw [e, integral_cubic]
  norm_num

/-- Bidder `0` uniform on `[0, 1]`; the extra bidder's value is identically `0`. -/
noncomputable def zeroExtraLaw : Fin 2 → Measure ℝ :=
  ![volume.restrict (Icc (0 : ℝ) 1), Measure.dirac 0]

theorem isProb_zeroExtraLaw (i : Fin 2) : IsProbabilityMeasure (zeroExtraLaw i) := by
  fin_cases i
  · change IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1))
    exact ⟨by simp [Real.volume_Icc]⟩
  · change IsProbabilityMeasure (Measure.dirac (0 : ℝ))
    infer_instance

/-- **(b) Vickrey with an extra bidder of value `0` earns nothing.** -/
theorem vickreyRevenue_zeroExtra : ∫ b, vickreyPrice b ∂(Measure.pi zeroExtraLaw) = 0 := by
  have := isProb_zeroExtraLaw
  simp only [SingleItemPricing.vickreyPrice_finTwo]
  have h0 : ∀ᵐ b ∂(Measure.pi zeroExtraLaw), 0 ≤ b 0 := by
    refine (Measure.tendsto_eval_ae_ae (μ := zeroExtraLaw) (i := 0)).eventually ?_
    change ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), 0 ≤ x
    exact (ae_restrict_mem measurableSet_Icc).mono fun x hx => hx.1
  have h1 : ∀ᵐ b ∂(Measure.pi zeroExtraLaw), b 1 = 0 := by
    have hd : ∀ᵐ x ∂(zeroExtraLaw 1), x = 0 := by
      change ∀ᵐ x ∂(Measure.dirac (0 : ℝ)), x = 0
      rw [ae_dirac_eq]
      exact Filter.eventually_pure.2 rfl
    exact (Measure.tendsto_eval_ae_ae (μ := zeroExtraLaw) (i := 1)).eventually
      (p := fun x => x = 0) hd
  rw [integral_congr_ae ((h0.and h1).mono fun b hb =>
    show min (b 0) (b 1) = (0 : ℝ) by rw [hb.2]; exact min_eq_right hb.1), integral_zero]

/-- **Exercise 11.3 in one statement.** The optimal one-bidder revenue `1/4` exceeds what
Vickrey earns with one extra bidder drawn from either of these other laws. -/
theorem distinctPriors :
    ∫ t, ∑ i, optimalPay (unif h1) h1 hf1 t i ∂(lawU h1) = 1 / 4 ∧
    ∫ b, vickreyPrice b ∂(lawU hx) = 29 / 600 ∧
    ∫ b, vickreyPrice b ∂(Measure.pi zeroExtraLaw) = 0 ∧ (29 : ℝ) / 600 < 1 / 4 :=
  ⟨optimalRevenue_h1, vickreyRevenue_hx, vickreyRevenue_zeroExtra, by norm_num⟩

/-! ## Exercise 13.1: fixed-order offers to three bidders -/

/-- Bidders `0, 1, 2` uniform on `[0, 1]`, `[0, 2]`, `[0, 1]`. -/
def h3 : Fin 3 → ℝ := ![1, 2, 1]

theorem h3_pos (i : Fin 3) : 0 < h3 i := by fin_cases i <;> norm_num [h3]

theorem hf3 (i : Fin 3) : ∫ t in (0 : ℝ)..h3 i, unif h3 i t = 1 := unif_integral h3_pos i

theorem h3_0 : h3 0 = 1 := rfl
theorem h3_1 : h3 1 = 2 := rfl
theorem h3_2 : h3 2 = 1 := rfl

/-- **The optimal revenue, `E[maxᵢ φᵢ⁺] = 143/192`.** The survival function is
`1 - ((1 + y)/2)² (2 + y)/4` on `[0, 1]` and `1 - (2 + y)/4` on `[1, 2]`. -/
theorem optimalRevenue_h3 :
    ∫ t, ∑ i, optimalPay (unif h3) h3 hf3 t i ∂(lawU h3) = 143 / 192 := by
  rw [integral_optimalPay_unif h3_pos hf3 (H := 2) (fun i => by fin_cases i <;> norm_num [h3])]
  have hc : Continuous fun y : ℝ => 1 - ∏ i, min ((h3 i + y) / 2) (h3 i) / h3 i := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have e1 : ∫ y in (0 : ℝ)..1, (1 - ∏ i, min ((h3 i + y) / 2) (h3 i) / h3 i) =
      ∫ y in (0 : ℝ)..1, (7 / 8 + (-5 / 16) * y + (-1 / 4) * y ^ 2 + (-1 / 16) * y ^ 3) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le zero_le_one] at hy
    rw [Fin.prod_univ_three, h3_0, h3_1, h3_2, min_eq_left (by linarith [hy.2]),
      min_eq_left (by linarith [hy.2])]
    ring
  have e2 : ∫ y in (1 : ℝ)..2, (1 - ∏ i, min ((h3 i + y) / 2) (h3 i) / h3 i) =
      ∫ y in (1 : ℝ)..2, (1 / 2 + (-1 / 4) * y + 0 * y ^ 2 + 0 * y ^ 3) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le one_le_two] at hy
    rw [Fin.prod_univ_three, h3_0, h3_1, h3_2, min_eq_right (by linarith [hy.1]),
      min_eq_left (by linarith [hy.2])]
    ring
  rw [e1, e2, integral_cubic, integral_cubic]
  norm_num

/-- The threshold `t = 143/384`, half the optimal revenue. -/
noncomputable def offerThreshold : ℝ := 143 / 384

theorem offerThreshold_eq :
    offerThreshold = (1 / 2) * ∫ t, ∑ i, optimalPay (unif h3) h3 hf3 t i ∂(lawU h3) := by
  rw [optimalRevenue_h3, offerThreshold]; norm_num

/-- The posted prices `pᵢ = (t + h i)/2`, the zero of `φᵢ - t`. -/
noncomputable def offerPrice (i : Fin 3) : ℝ := (offerThreshold + h3 i) / 2

theorem offerPrice_eq : offerPrice = ![527 / 768, 911 / 768, 527 / 768] := by
  funext i
  fin_cases i <;> norm_num [offerPrice, offerThreshold, h3]

/-- `pᵢ` is the least value in the support whose virtual value reaches `t`. -/
theorem isLeast_offerPrice (i : Fin 3) :
    IsLeast {v | v ∈ Icc 0 (h3 i) ∧ offerThreshold ≤ virtualValue (unif h3 i) 0 (h3 i) (hf3 i) v}
      (offerPrice i) := by
  have ht : offerThreshold = 143 / 384 := rfl
  have hi : 1 ≤ h3 i := by fin_cases i <;> norm_num [h3]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, fun v hv => ?_⟩
  · unfold offerPrice; rw [ht]; linarith
  · unfold offerPrice; rw [ht]; linarith
  · rw [virtualValue_unif h3_pos hf3]; unfold offerPrice; linarith
  · have := hv.2
    rw [virtualValue_unif h3_pos hf3] at this
    unfold offerPrice
    linarith

/-- The fixed-order offers of Theorem 13.1: the sequential posted-price mechanism in the
identity order `0, 1, 2` at the prices `offerPrice`. -/
noncomputable abbrev offers := SingleItemPricing.sequentialPostedPrice 1 offerPrice

/-- **(b) Trace at `(3/5, 13/10, 9/10)`.** Bidder `0` declines `527/768` (`3/5 < 527/768`);
bidder `1` is the first to accept and buys at `911/768`, which is the seller's receipt. -/
theorem trace_offers :
    ¬ SingleItemPricing.IsFirstAcceptor 1 offerPrice ![3 / 5, 13 / 10, 9 / 10] 0 ∧
    SingleItemPricing.IsFirstAcceptor 1 offerPrice ![3 / 5, 13 / 10, 9 / 10] 1 ∧
    offers.alloc ![3 / 5, 13 / 10, 9 / 10] 1 = 1 ∧
    offers.pay ![3 / 5, 13 / 10, 9 / 10] 1 = 911 / 768 ∧
    ∑ i, offers.pay ![3 / 5, 13 / 10, 9 / 10] i = 911 / 768 := by
  have hp0 : offerPrice 0 = 527 / 768 := by rw [offerPrice_eq]; rfl
  have hp1 : offerPrice 1 = 911 / 768 := by rw [offerPrice_eq]; rfl
  have h0 : ¬ SingleItemPricing.IsFirstAcceptor 1 offerPrice ![3 / 5, 13 / 10, 9 / 10] 0 := by
    rw [SingleItemPricing.isFirstAcceptor_one_iff, hp0]
    intro h
    have := h.1
    norm_num at this
  have h1 : SingleItemPricing.IsFirstAcceptor 1 offerPrice ![3 / 5, 13 / 10, 9 / 10] 1 := by
    rw [SingleItemPricing.isFirstAcceptor_one_iff, hp1]
    refine ⟨by norm_num, fun j hj => ?_⟩
    have hj0 : j = 0 := by
      fin_cases j
      · rfl
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
    subst hj0
    rw [hp0]
    norm_num
  refine ⟨h0, h1, SingleItemPricing.sequentialPostedPrice_alloc_of_isFirstAcceptor (h := h1),
    ?_, ?_⟩
  · rw [SingleItemPricing.sequentialPostedPrice_pay_of_isFirstAcceptor (h := h1), hp1]
  · rw [SingleItemPricing.sum_pay_sequentialPostedPrice_of_isFirstAcceptor (hi := h1), hp1]

/-- **(d) Expected receipt of the offers**, exactly `441245793215/695784701952 ≈ 0.634`: the
integral of the mechanism's total payment against `U[0,1] × U[0,2] × U[0,1]`, evaluated by the
provider's product formula (bidder `i` pays `pᵢ` with probability
`P(vᵢ ≥ pᵢ) ∏_{j < i} P(vⱼ < pⱼ)`). -/
theorem offerRevenue_h3 :
    ∫ v, ∑ i, offers.pay v i ∂(lawU h3) = 441245793215 / 695784701952 := by
  have := isProb_valueLaw h3_pos
  change SingleItemPricing.sequentialPostedPriceRevenue (valueLaw (unif h3) (fun _ => 0) h3) 1
    offerPrice = _
  rw [SingleItemPricing.sequentialPostedPriceRevenue_eq, Fin.sum_univ_three]
  have f0 : Finset.univ.filter (fun j : Fin 3 => (1 : Equiv.Perm (Fin 3)).symm j <
      (1 : Equiv.Perm (Fin 3)).symm 0) = ∅ := by
    simp only [Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply]; decide
  have f1 : Finset.univ.filter (fun j : Fin 3 => (1 : Equiv.Perm (Fin 3)).symm j <
      (1 : Equiv.Perm (Fin 3)).symm 1) = {0} := by
    simp only [Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply]; decide
  have f2 : Finset.univ.filter (fun j : Fin 3 => (1 : Equiv.Perm (Fin 3)).symm j <
      (1 : Equiv.Perm (Fin 3)).symm 2) = {0, 1} := by
    simp only [Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply]; decide
  have hp0 : offerPrice 0 = 527 / 768 := by rw [offerPrice_eq]; rfl
  have hp1 : offerPrice 1 = 911 / 768 := by rw [offerPrice_eq]; rfl
  have hp2 : offerPrice 2 = 527 / 768 := by rw [offerPrice_eq]; rfl
  rw [f0, f1, f2, Finset.prod_empty, Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_singleton,
    law_Ici h3_pos 0 (by rw [hp0]; norm_num), law_Iio h3_pos 0 (by rw [hp0]; norm_num),
    law_Ici h3_pos 1 (by rw [hp1]; norm_num), law_Iio h3_pos 1 (by rw [hp1]; norm_num),
    law_Ici h3_pos 2 (by rw [hp2]; norm_num), hp0, hp1, hp2, h3_0, h3_1, h3_2]
  norm_num

/-- **(c) The optimal auction at the same profile.** The virtual values are `(1/5, 3/5, 4/5)`:
bidder `2` wins and pays `4/5`, the infimum of its winning reports; at `4/5` it ties bidder `1`
and loses. The highest bid is bidder `1`'s; Vickrey would sell to it at `9/10`. -/
theorem optimal_at_trace :
    optimalAlloc (unif h3) h3 hf3 ![3 / 5, 13 / 10, 9 / 10] 2 = 1 ∧
    optimalAlloc (unif h3) h3 hf3 ![3 / 5, 13 / 10, 9 / 10] 0 = 0 ∧
    optimalAlloc (unif h3) h3 hf3 ![3 / 5, 13 / 10, 9 / 10] 1 = 0 ∧
    optimalPay (unif h3) h3 hf3 ![3 / 5, 13 / 10, 9 / 10] 2 = 4 / 5 ∧
    vickreyWinner (![3 / 5, 13 / 10, 9 / 10] : Fin 3 → ℝ) = 1 ∧
    vickreyPrice (![3 / 5, 13 / 10, 9 / 10] : Fin 3 → ℝ) = 9 / 10 := by
  have scores : ∀ z ∈ Icc (0 : ℝ) 1,
      (fun j => score (unif h3) h3 hf3 j ((![3 / 5, 13 / 10, z] : Fin 3 → ℝ) j)) =
        ![1 / 5, 3 / 5, 2 * z - 1] := by
    intro z hz
    funext j
    fin_cases j
    · change score (unif h3) h3 hf3 0 (3 / 5) = 1 / 5
      rw [score_unif h3_pos hf3 0 (by rw [h3_0]; norm_num), h3_0]
      norm_num
    · change score (unif h3) h3 hf3 1 (13 / 10) = 3 / 5
      rw [score_unif h3_pos hf3 1 (by rw [h3_1]; norm_num), h3_1]
      norm_num
    · change score (unif h3) h3 hf3 2 z = 2 * z - 1
      rw [score_unif h3_pos hf3 2 (by rw [h3_2]; exact hz), h3_2]
  have upd : ∀ z, update (![3 / 5, 13 / 10, 9 / 10] : Fin 3 → ℝ) 2 z = ![3 / 5, 13 / 10, z] :=
    fun z => by funext j; fin_cases j <;> simp
  have alloc : ∀ z ∈ Icc (0 : ℝ) 1, ∀ i,
      optimalAlloc (unif h3) h3 hf3 ![3 / 5, 13 / 10, z] i =
        scoreWinAlloc ![1 / 5, 3 / 5, 2 * z - 1] i := by
    intro z hz i
    change scoreWinAlloc (fun j => score (unif h3) h3 hf3 j ((![3 / 5, 13 / 10, z] : Fin 3 → ℝ) j))
      i = _
    rw [scores z hz]
  have win : ∀ z, 4 / 5 < z → IsScoreWinner (![1 / 5, 3 / 5, 2 * z - 1] : Fin 3 → ℝ) 2 :=
    fun z hz => ⟨by simp; linarith, fun j => by fin_cases j <;> simp <;> linarith,
      fun j hj => by
        fin_cases j
        · simp; linarith
        · simp; linarith
        · exact absurd hj (by decide)⟩
  have hv : (![3 / 5, 13 / 10, 9 / 10] : Fin 3 → ℝ) = ![3 / 5, 13 / 10, 9 / 10] := rfl
  have a2 := (alloc (9 / 10) (by norm_num) 2).trans
    (scoreWinAlloc_of_isScoreWinner (win (9 / 10) (by norm_num)))
  have aother : ∀ i, i ≠ 2 → optimalAlloc (unif h3) h3 hf3 ![3 / 5, 13 / 10, 9 / 10] i = 0 :=
    fun i hi => (alloc (9 / 10) (by norm_num) i).trans
      (scoreWinAlloc_of_not_isScoreWinner fun hw => hi (hw.unique (win (9 / 10) (by norm_num))))
  refine ⟨a2, aother 0 (by decide), aother 1 (by decide), ?_, ?_, ?_⟩
  · refine optimalPay_eq_threshold h3_pos hf3 (c := 4 / 5) (by norm_num) (by norm_num)
      (fun z hz hzc => ?_) (fun z hcz hzt => ?_)
    · rw [upd z, alloc z ⟨hz, by linarith⟩]
      exact scoreWinAlloc_of_not_isScoreWinner fun hw => by
        have := hw.2.2 1 (by decide)
        simp at this
        linarith
    · have hzt' : z ≤ 9 / 10 := by simpa using hzt
      rw [upd z, alloc z ⟨by linarith, by linarith⟩]
      exact scoreWinAlloc_of_isScoreWinner (win z hcz)
  · have hm := vickreyWinner_max (![3 / 5, 13 / 10, 9 / 10] : Fin 3 → ℝ) 1
    generalize hW : vickreyWinner (![3 / 5, 13 / 10, 9 / 10] : Fin 3 → ℝ) = W at hm
    fin_cases W
    · norm_num at hm
    · rfl
    · norm_num at hm
  · have hw : vickreyWinner (![3 / 5, 13 / 10, 9 / 10] : Fin 3 → ℝ) = 1 := by
      have hm := vickreyWinner_max (![3 / 5, 13 / 10, 9 / 10] : Fin 3 → ℝ) 1
      generalize hW : vickreyWinner (![3 / 5, 13 / 10, 9 / 10] : Fin 3 → ℝ) = W at hm
      fin_cases W
      · norm_num at hm
      · rfl
      · norm_num at hm
    have he : (Finset.univ.erase (1 : Fin 3)).image (![3 / 5, 13 / 10, 9 / 10] : Fin 3 → ℝ) =
        {3 / 5, 9 / 10} := by
      rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide, Finset.image_insert,
        Finset.image_singleton]
      rfl
    unfold vickreyPrice
    rw [dite_eq_left (by rw [hw, he]; simp)]
    simp only [hw, he]
    apply le_antisymm
    · exact Finset.max'_le _ _ _ fun y hy => by
        rw [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> norm_num
    · exact Finset.le_max' _ _ (by simp)

/-- The offers earn more than half of the optimum here (about `0.85` of it). -/
theorem offers_vs_optimum :
    (1 / 2 : ℝ) * (143 / 192) ≤ 441245793215 / 695784701952 ∧
    (441245793215 : ℝ) / 695784701952 < 143 / 192 := by
  norm_num


/-! ## Exact threshold endpoints (9.2, 13.1(c)) and the optimal auction at 15.3(c)'s profile

Who wins on each own-report slice through the exercise profiles, including the report equal
to the critical value, and the optimal two-bidder auction's realized receipt at the profile of
15.3(c). -/

/-- **9.2(a), bidder `0`'s slice at `(·, 6/5)`.** Bidder `1`'s virtual value is `2/5`; bidder `0`
wins exactly when its report is at least `7/10`. At `7/10` the virtual values tie at `2/5` and the
smaller index wins. -/
theorem threshold_high (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
    optimalAlloc (unif h2) h2 hf2 ![z, 6 / 5] 0 = if 7 / 10 ≤ z then 1 else 0 := by
  rw [optimalAlloc_h2 (by simpa using hz) (by norm_num)]
  split_ifs with h
  · exact win0_two (by simp; linarith) (by simp; norm_num; linarith)
  · exact lose0_two (by simp; norm_num; linarith)

/-- At the endpoint `(7/10, 6/5)` bidder `0` wins and bidder `1` does not. -/
theorem endpoint_high :
    optimalAlloc (unif h2) h2 hf2 ![7 / 10, 6 / 5] 0 = 1 ∧
    optimalAlloc (unif h2) h2 hf2 ![7 / 10, 6 / 5] 1 = 0 := by
  constructor
  · rw [threshold_high _ ⟨by norm_num, by norm_num⟩]; norm_num
  · rw [optimalAlloc_h2 (by norm_num) (by norm_num)]
    exact lose1_two (by norm_num)

/-- The payment `7/10` of `profile_high` is the least report with which bidder `0` wins. -/
theorem isLeast_threshold_high :
    IsLeast {z ∈ Icc (0 : ℝ) 1 | optimalAlloc (unif h2) h2 hf2 ![z, 6 / 5] 0 = 1} (7 / 10) ∧
    optimalPay (unif h2) h2 hf2 ![4 / 5, 6 / 5] 0 = 7 / 10 := by
  refine ⟨⟨⟨⟨by norm_num, by norm_num⟩, endpoint_high.1⟩, fun z hz => ?_⟩, profile_high.2.2.1⟩
  have hw := hz.2
  rw [threshold_high z hz.1] at hw
  by_contra hlt
  rw [ite_eq_right hlt] at hw
  norm_num at hw

/-- **9.2(a), bidder `1`'s slice at `(3/10, ·)`.** Bidder `0`'s virtual value is `-2/5`; bidder
`1` wins exactly when its virtual value `2 z - 2` is positive, that is `1 < z`. -/
theorem threshold_low (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 2) :
    optimalAlloc (unif h2) h2 hf2 ![3 / 10, z] 1 = if 1 < z then 1 else 0 := by
  rw [optimalAlloc_h2 (by norm_num) (by simpa using hz)]
  split_ifs with h
  · exact win1_two (by simp; linarith) (by simp; norm_num; linarith)
  · exact lose1_two (by simp; norm_num; linarith)

/-- At the endpoint `(3/10, 1)` nobody wins: both virtual values are nonpositive. -/
theorem endpoint_low :
    optimalAlloc (unif h2) h2 hf2 ![3 / 10, 1] 0 = 0 ∧
    optimalAlloc (unif h2) h2 hf2 ![3 / 10, 1] 1 = 0 := by
  constructor
  · rw [optimalAlloc_h2 (by norm_num) (by norm_num)]
    exact lose0_two' (by norm_num)
  · rw [threshold_low _ ⟨by norm_num, by norm_num⟩]; norm_num

/-- The payment `1` of `profile_low` is the infimum of bidder `1`'s winning reports, and it is
not itself a winning report. -/
theorem isGLB_threshold_low :
    IsGLB {z ∈ Icc (0 : ℝ) 2 | optimalAlloc (unif h2) h2 hf2 ![3 / 10, z] 1 = 1} 1 ∧
    (1 : ℝ) ∉ {z ∈ Icc (0 : ℝ) 2 | optimalAlloc (unif h2) h2 hf2 ![3 / 10, z] 1 = 1} ∧
    optimalPay (unif h2) h2 hf2 ![3 / 10, 6 / 5] 1 = 1 := by
  refine ⟨⟨fun z hz => ?_, fun b hb => ?_⟩, fun h1 => ?_, profile_low.2.2.2.1⟩
  · have hw := hz.2
    rw [threshold_low z hz.1] at hw
    by_contra hlt
    rw [ite_eq_right fun h => hlt h.le] at hw
    norm_num at hw
  · by_contra hlt
    have hb1 : 1 < b := not_le.1 hlt
    have hm : min b 2 ≤ 2 := min_le_right b 2
    have hm' : min b 2 ≤ b := min_le_left b 2
    have hm1 : 1 < min b 2 := lt_min hb1 (by norm_num)
    have hmem : (1 + min b 2) / 2 ∈
        {z ∈ Icc (0 : ℝ) 2 | optimalAlloc (unif h2) h2 hf2 ![3 / 10, z] 1 = 1} := by
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [threshold_low _ ⟨by linarith, by linarith⟩, ite_eq_left (by linarith)]
    have := hb hmem
    linarith
  · have hw := h1.2
    rw [threshold_low 1 h1.1, ite_eq_right (lt_irrefl 1)] at hw
    norm_num at hw

/-- The allocation on bidder `2`'s own-report slice through the profile of 13.1. -/
theorem alloc_h3_slice (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) (i : Fin 3) :
    optimalAlloc (unif h3) h3 hf3 ![3 / 5, 13 / 10, z] i =
      scoreWinAlloc ![1 / 5, 3 / 5, 2 * z - 1] i := by
  have hs : (fun j => score (unif h3) h3 hf3 j ((![3 / 5, 13 / 10, z] : Fin 3 → ℝ) j)) =
      ![1 / 5, 3 / 5, 2 * z - 1] := by
    funext j
    fin_cases j
    · change score (unif h3) h3 hf3 0 (3 / 5) = 1 / 5
      rw [score_unif h3_pos hf3 0 (by rw [h3_0]; norm_num), h3_0]
      norm_num
    · change score (unif h3) h3 hf3 1 (13 / 10) = 3 / 5
      rw [score_unif h3_pos hf3 1 (by rw [h3_1]; norm_num), h3_1]
      norm_num
    · change score (unif h3) h3 hf3 2 z = 2 * z - 1
      rw [score_unif h3_pos hf3 2 (by rw [h3_2]; exact hz), h3_2]
  change scoreWinAlloc (fun j => score (unif h3) h3 hf3 j ((![3 / 5, 13 / 10, z] : Fin 3 → ℝ) j))
    i = _
  rw [hs]

/-- **13.1(c), bidder `2`'s slice.** Bidder `2` wins exactly when `4/5 < z`. At `4/5` its virtual
value `3/5` ties bidder `1`'s, and the smaller index wins. -/
theorem threshold_h3 (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
    optimalAlloc (unif h3) h3 hf3 ![3 / 5, 13 / 10, z] 2 = if 4 / 5 < z then 1 else 0 := by
  rw [alloc_h3_slice z hz]
  split_ifs with h
  · exact scoreWinAlloc_of_isScoreWinner ⟨by simp; linarith,
      fun j => by fin_cases j <;> simp <;> linarith,
      fun j hj => by
        fin_cases j
        · simp; linarith
        · simp; linarith
        · exact absurd hj (by decide)⟩
  · exact scoreWinAlloc_of_not_isScoreWinner fun hw => by
      have := hw.2.2 1 (by decide)
      simp at this
      linarith

/-- At the endpoint `(3/5, 13/10, 4/5)` bidder `1` wins the tie; bidders `0` and `2` do not. -/
theorem endpoint_h3 :
    optimalAlloc (unif h3) h3 hf3 ![3 / 5, 13 / 10, 4 / 5] 1 = 1 ∧
    optimalAlloc (unif h3) h3 hf3 ![3 / 5, 13 / 10, 4 / 5] 0 = 0 ∧
    optimalAlloc (unif h3) h3 hf3 ![3 / 5, 13 / 10, 4 / 5] 2 = 0 := by
  have hw : IsScoreWinner (![1 / 5, 3 / 5, 2 * (4 / 5) - 1] : Fin 3 → ℝ) 1 :=
    ⟨by norm_num, fun j => by fin_cases j <;> norm_num, fun j hj => by
      fin_cases j
      · norm_num
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)⟩
  have hz : (4 / 5 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [alloc_h3_slice _ hz]
    exact scoreWinAlloc_of_isScoreWinner hw
  · rw [alloc_h3_slice _ hz]
    exact scoreWinAlloc_of_not_isScoreWinner fun h0 => absurd (h0.unique hw) (by decide)
  · rw [alloc_h3_slice _ hz]
    exact scoreWinAlloc_of_not_isScoreWinner fun h2' => absurd (h2'.unique hw) (by decide)

/-- The payment `4/5` of `optimal_at_trace` is the infimum of bidder `2`'s winning reports, and it
is not itself a winning report. -/
theorem isGLB_threshold_h3 :
    IsGLB {z ∈ Icc (0 : ℝ) 1 | optimalAlloc (unif h3) h3 hf3 ![3 / 5, 13 / 10, z] 2 = 1}
      (4 / 5) ∧
    (4 / 5 : ℝ) ∉
      {z ∈ Icc (0 : ℝ) 1 | optimalAlloc (unif h3) h3 hf3 ![3 / 5, 13 / 10, z] 2 = 1} ∧
    optimalPay (unif h3) h3 hf3 ![3 / 5, 13 / 10, 9 / 10] 2 = 4 / 5 := by
  refine ⟨⟨fun z hz => ?_, fun b hb => ?_⟩, fun h1 => ?_, optimal_at_trace.2.2.2.1⟩
  · have hw := hz.2
    rw [threshold_h3 z hz.1] at hw
    by_contra hlt
    rw [ite_eq_right fun h => hlt h.le] at hw
    norm_num at hw
  · by_contra hlt
    have hb1 : 4 / 5 < b := not_le.1 hlt
    have hm : min b 1 ≤ 1 := min_le_right b 1
    have hm' : min b 1 ≤ b := min_le_left b 1
    have hm1 : 4 / 5 < min b 1 := lt_min hb1 (by norm_num)
    have hmem : (4 / 5 + min b 1) / 2 ∈
        {z ∈ Icc (0 : ℝ) 1 | optimalAlloc (unif h3) h3 hf3 ![3 / 5, 13 / 10, z] 2 = 1} := by
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [threshold_h3 _ ⟨by linarith, by linarith⟩, ite_eq_left (by linarith)]
    have := hb hmem
    linarith
  · have hw := h1.2
    rw [threshold_h3 _ h1.1, ite_eq_right (lt_irrefl _)] at hw
    norm_num at hw

/-- Two bidders uniform on `[0, 1]`. -/
def h11 : Fin 2 → ℝ := fun _ => 1

theorem h11_pos (i : Fin 2) : 0 < h11 i := one_pos

theorem hf11 (i : Fin 2) : ∫ t in (0 : ℝ)..h11 i, unif h11 i t = 1 := unif_integral h11_pos i

/-- **15.3(c) at Exercise 15.2's profile, with the optimal two-bidder auction.** For two bidders
uniform on `[0, 1]`, at `(4/5, 1/10)` the virtual-score auction gives the item to bidder `0`, its
payments equal the reserve auction's at the common reserve `1/2` bidder by bidder, and they sum
to `1/2`. The three-bidder Vickrey auction at `(4/5, 1/10, 1/5)` collects `1/5`, which is less. -/
theorem optimal_vs_vickrey_profile :
    optimalAlloc (unif h11) h11 hf11 ![4 / 5, 1 / 10] 0 = 1 ∧
    (∀ i, optimalPay (unif h11) h11 hf11 ![4 / 5, 1 / 10] i =
      reservePay (1 / 2) ![4 / 5, 1 / 10] i) ∧
    ∑ i, optimalPay (unif h11) h11 hf11 ![4 / 5, 1 / 10] i = 1 / 2 ∧
    vickreyPrice (![4 / 5, 1 / 10, 1 / 5] : Fin 3 → ℝ) = 1 / 5 ∧
    vickreyPrice (![4 / 5, 1 / 10, 1 / 5] : Fin 3 → ℝ) <
      ∑ i, optimalPay (unif h11) h11 hf11 ![4 / 5, 1 / 10] i := by
  have hstrict : StrictMonoOn (virtualValue (unif h11 0) 0 (h11 0) (hf11 0)) (Icc 0 (h11 0)) :=
    fun s _ t _ hst => by
      rw [virtualValue_unif h11_pos hf11, virtualValue_unif h11_pos hf11]; linarith
  have hr : (1 / 2 : ℝ) ∈ Icc 0 (h11 0) := ⟨by norm_num, by norm_num [h11]⟩
  have hφr : virtualValue (unif h11 0) 0 (h11 0) (hf11 0) (1 / 2) = 0 := by
    rw [virtualValue_unif h11_pos hf11]; norm_num [h11]
  have ht : ∀ j, (![4 / 5, 1 / 10] : Fin 2 → ℝ) j ∈ Icc 0 (h11 0) := fun j => by
    fin_cases j <;> norm_num [h11]
  have hlink : ∀ i, optimalPay (unif h11) h11 hf11 ![4 / 5, 1 / 10] i =
      reservePay (1 / 2) ![4 / 5, 1 / 10] i := fun i =>
    optimalPay_eq_reservePay (g := unif h11 0) (H := h11 0) (hg1 := hf11 0) hstrict hr hφr ht i
  have hs : (fun j => score (unif h11) h11 hf11 j ((![4 / 5, 1 / 10] : Fin 2 → ℝ) j)) =
      ![3 / 5, -4 / 5] := by
    funext j
    fin_cases j
    · change score (unif h11) h11 hf11 0 (4 / 5) = 3 / 5
      rw [score_unif h11_pos hf11 0 (by norm_num [h11])]; norm_num [h11]
    · change score (unif h11) h11 hf11 1 (1 / 10) = -4 / 5
      rw [score_unif h11_pos hf11 1 (by norm_num [h11])]; norm_num [h11]
  have hsum : ∑ i, optimalPay (unif h11) h11 hf11 ![4 / 5, 1 / 10] i = 1 / 2 := by
    rw [Finset.sum_congr rfl fun i _ => hlink i, sum_reservePay_h2 (by norm_num) (by norm_num)]
    norm_num
  have hv := profile_reserve_vs_vickrey.2
  refine ⟨?_, hlink, hsum, hv, by rw [hv, hsum]; norm_num⟩
  change scoreWinAlloc (fun j => score (unif h11) h11 hf11 j ((![4 / 5, 1 / 10] : Fin 2 → ℝ) j))
    0 = 1
  rw [hs]
  exact win0_two (by norm_num) (by norm_num)

end AtlasTeaching.Auctions.Heterogeneous
