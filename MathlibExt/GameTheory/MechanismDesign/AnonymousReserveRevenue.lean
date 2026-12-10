/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.BidOrderStatistics
public import MathlibExt.GameTheory.MechanismDesign.ExtremalSecondBidTail
public import MathlibExt.GameTheory.MechanismDesign.SequentialPostedPriceRevenue
public import MathlibExt.GameTheory.MechanismDesign.UniformTwoReserve

import Mathlib.MeasureTheory.Integral.Layercake

@[expose] public section

/-! # Anonymous reserve versus anonymous pricing: the `π²/6` upper bound

For finitely many (at least one) independent bidders with arbitrary probability laws `μ i` on
`ℝ` (not necessarily identical, regular, bounded or integrable), the second-price auction with a
common reserve `r` collects `reserveReceipt r b`. The revenue is the lower integral

`anonymousReserveRevenue μ r = ∫⁻ b, ENNReal.ofReal (reserveReceipt r b) ∂Measure.pi μ`

in `ℝ≥0∞`, so it is meaningful even when the second-highest value has infinite mean. For
`r ≥ 0` the receipt is nonnegative and this is the expected revenue; for `r < 0` negative
receipts are counted as `0`. The anonymous
reserve benchmark `anonymousReserveBenchmark μ` is its supremum over reserves `r ≥ 0`, next to
the anonymous pricing benchmark `anonymousPricingBenchmark μ` over common prices.

## Main results

* `reserveReceipt_eq_ite`, `anonymousReceipt_eq_ite`: for a reserve or price `≥ 0`, the receipts
  in terms of `highestBid` and `secondHighestBid`.
* `anonymousReserveRevenue_eq`: for `r ≥ 0`,
  `AR(r) = r P(highestBid ≥ r) + ∫_{t > r} P(secondHighestBid > t) dt`, by the layer-cake
  formula. This is the inclusive-tail form of Lemma 7 of Jin, Lu, Tang and Xiao (due to
  Cesa-Bianchi, Gentile and Mansour): a value equal to the reserve sells.
* `one_sub_div_le_prod_of_benchmark_le`: if anonymous pricing earns at most `A`, then
  `∏ μ i (Iio x) ≥ 1 - A/x` (first-order bound on the highest value).
* `pi_lt_secondHighestBid_le_of_benchmark_le`: then also
  `P(secondHighestBid > t) ≤ tailBound (A / t) = 1 - c (1 - log c)` with `c = 1 - A / t`, for
  `t > A > 0` (second-order bound).
* `anonymousReserveBenchmark_le`: `AR ≤ (π²/6) · AP` (Theorem 2 of Jin, Lu, Tang and Xiao,
  upper bound).
* `integrable_reserveReceipt`, `ofReal_integral_reserveReceipt`: when `AP < ∞` the receipt at
  every reserve `r ≥ 0` is integrable and its Bochner integral is the extended revenue.

## References

* Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
  *SIAM Journal on Computing*, doi:10.1137/19M126178X; §4 and Theorem 2 of the author version
  arXiv:1804.00480v2 (2020).
* N. Cesa-Bianchi, C. Gentile and Y. Mansour, "Regret minimization for reserve prices in
  second-price auctions", *IEEE Transactions on Information Theory* 61(1) (2015), 549–564;
  the revenue formula as cited in Lemma 7 of Jin, Lu, Tang and Xiao.
-/

open MeasureTheory Finset Real Filter Topology Set
open scoped ENNReal NNReal

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

variable {n : ℕ}

section Receipts

/-- For a common price `p ≥ 0`, `anonymousReceipt p b = if p ≤ highestBid b then p else 0`.
For `p > 0` the price sells exactly when some bid reaches it. At `p = 0` both sides are `0`
whatever the bids: `0 ≤ highestBid b` always holds because the highest bid is clamped at `0`,
so the identity does not say that the price sells. -/
theorem anonymousReceipt_eq_ite {p : ℝ} (hp : 0 ≤ p) (b : Fin n → ℝ) :
    anonymousReceipt p b = if p ≤ highestBid b then p else 0 := by
  classical
  rcases hp.lt_or_eq with hp | rfl
  · by_cases h : ∃ i, p ≤ b i <;> simp [anonymousReceipt, le_highestBid_iff hp, h]
  · simp [anonymousReceipt]

variable [Nonempty (Fin n)]

/-- With at least one bidder, `max 0 (vickreyPrice b) = secondHighestBid b`: the highest other
bid, clipped at zero, is the second-highest bid. -/
theorem max_zero_vickreyPrice (b : Fin n → ℝ) : max 0 (vickreyPrice b) = secondHighestBid b := by
  classical
  have hiff : ∀ x : ℝ, 0 ≤ x → (x < max 0 (vickreyPrice b) ↔ x < secondHighestBid b) := by
    intro x hx
    rw [lt_secondHighestBid_iff hx, lt_max_iff, or_iff_right (not_lt.2 hx)]
    have hvp : x < vickreyPrice b ↔ ∃ j, j ≠ vickreyWinner b ∧ x < b j := by
      unfold vickreyPrice
      split_ifs with h
      · constructor
        · intro hlt
          by_contra hne
          push Not at hne
          refine absurd hlt (not_lt.2 (Finset.max'_le _ _ _ fun y hy => ?_))
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
          exact hne j (Finset.mem_erase.1 hj).1
        · rintro ⟨j, hj, hxj⟩
          exact hxj.trans_le (Finset.le_max' _ _
            (Finset.mem_image.2 ⟨j, Finset.mem_erase.2 ⟨hj, mem_univ j⟩, rfl⟩))
      · constructor
        · intro hlt; exact absurd hlt (not_lt.2 hx)
        · rintro ⟨j, hj, -⟩
          exact absurd ⟨b j, Finset.mem_image.2 ⟨j, Finset.mem_erase.2 ⟨hj, mem_univ j⟩, rfl⟩⟩
            h
    rw [hvp]
    constructor
    · rintro ⟨j, hj, hxj⟩
      exact ⟨vickreyWinner b, j, Ne.symm hj, hxj.trans_le (vickreyWinner_max b j), hxj⟩
    · rintro ⟨i, j, hij, hi, hj⟩
      by_cases hiw : i = vickreyWinner b
      · exact ⟨j, fun h => hij (hiw.trans h.symm), hj⟩
      · exact ⟨i, hiw, hi⟩
  have h0 := le_max_left 0 (vickreyPrice b)
  have h1 := secondHighestBid_nonneg b
  rcases lt_trichotomy (max 0 (vickreyPrice b)) (secondHighestBid b) with h | h | h
  · exact absurd ((hiff _ h0).2 h) (lt_irrefl _)
  · exact h
  · exact absurd ((hiff _ h1).1 h) (lt_irrefl _)

/-- With at least one bidder and a reserve `r ≥ 0`,
`reserveReceipt r b = if r ≤ highestBid b then max r (secondHighestBid b) else 0`: the item
sells when some bid reaches the reserve (a bid equal to the reserve sells), at the larger of the
reserve and the second-highest bid. -/
theorem reserveReceipt_eq_ite {r : ℝ} (hr : 0 ≤ r) (b : Fin n → ℝ) :
    reserveReceipt r b = if r ≤ highestBid b then max r (secondHighestBid b) else 0 := by
  have hw : ∀ i, b i ≤ b (vickreyWinner b) := vickreyWinner_max b
  have hmax : max r (vickreyPrice b) = max r (secondHighestBid b) := by
    rw [← max_zero_vickreyPrice, ← max_assoc, max_eq_left hr]
  rw [reserveReceipt_eq, hmax]
  rcases hr.lt_or_eq with hr' | rfl
  · have hiff : r ≤ b (vickreyWinner b) ↔ r ≤ highestBid b := by
      rw [le_highestBid_iff hr']
      exact ⟨fun h => ⟨_, h⟩, fun ⟨i, hi⟩ => hi.trans (hw i)⟩
    by_cases h : r ≤ highestBid b
    · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h]
  · rw [ite_eq_left (highestBid_nonneg b), max_eq_right (secondHighestBid_nonneg b)]
    split_ifs with h
    · rfl
    · push Not at h
      refine (le_antisymm (not_lt.1 fun hpos => ?_) (secondHighestBid_nonneg b)).symm
      obtain ⟨i, -, -, hi, -⟩ := (lt_secondHighestBid_iff le_rfl).1 hpos
      exact absurd (hi.trans_le (hw i)) (not_lt.2 h.le)

end Receipts

section Revenue

/-- **Anonymous-reserve revenue** at reserve `r`: the lower integral
`∫⁻ b, ENNReal.ofReal (reserveReceipt r b) ∂Measure.pi μ` in `ℝ≥0∞`, so no integrability is
needed. Negative receipts count as `0`. For probability laws `μ i` and `r ≥ 0` the receipt is
nonnegative and this is the expected revenue of the second-price auction with reserve `r` under
independent values; for `r < 0` it can differ from the expected receipt. -/
noncomputable def anonymousReserveRevenue [Nonempty (Fin n)] (μ : Fin n → Measure ℝ) (r : ℝ) :
    ℝ≥0∞ :=
  ∫⁻ b, ENNReal.ofReal (reserveReceipt r b) ∂Measure.pi μ

/-- **Anonymous reserve benchmark**: the supremum in `ℝ≥0∞` over reserves `r ≥ 0`. -/
noncomputable def anonymousReserveBenchmark [Nonempty (Fin n)] (μ : Fin n → Measure ℝ) : ℝ≥0∞ :=
  ⨆ r ∈ Ici (0 : ℝ), anonymousReserveRevenue μ r

variable (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]

lemma measurableSet_le_highestBid (p : ℝ) : MeasurableSet {b : Fin n → ℝ | p ≤ highestBid b} :=
  measurableSet_le measurable_const measurable_highestBid

/-- For probability laws `μ i` and a price `p ≥ 0`, the expected receipt of the common price `p`
under independent values satisfies
`ofReal (∫ v, anonymousReceipt p v ∂Measure.pi μ) = ofReal p * P(p ≤ highestBid)`. -/
theorem ofReal_integral_anonymousReceipt {p : ℝ} (hp : 0 ≤ p) :
    ENNReal.ofReal (∫ v, anonymousReceipt p v ∂Measure.pi μ) =
      ENNReal.ofReal p * Measure.pi μ {b | p ≤ highestBid b} := by
  rcases hp.lt_or_eq with hp | rfl
  · have hQ : ∏ i, μ i (Iio p) ≤ 1 := Finset.prod_le_one fun i _ => prob_le_one
    rw [expectedAnonymousRevenue_eq, pi_le_highestBid μ hp, ENNReal.ofReal_mul hp.le]
    congr 1
    rw [ENNReal.ofReal_sub _ (Finset.prod_nonneg fun i _ => measureReal_nonneg),
      ENNReal.ofReal_one]
    simp only [measureReal_def, ← ENNReal.toReal_prod]
    rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hQ)]
  · simp [expectedAnonymousRevenue_eq]

/-- For probability laws `μ i` and a price `p ≥ 0`,
`ofReal p * P(p ≤ highestBid) ≤ anonymousPricingBenchmark μ`: the sale probability times the
price is at most the anonymous pricing benchmark. -/
theorem ofReal_mul_measure_le_highestBid_le_anonymousPricingBenchmark {p : ℝ} (hp : 0 ≤ p) :
    ENNReal.ofReal p * Measure.pi μ {b | p ≤ highestBid b} ≤ anonymousPricingBenchmark μ := by
  rw [← ofReal_integral_anonymousReceipt μ hp]
  exact ofReal_integral_anonymousReceipt_le_benchmark μ hp

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- Translation of a lower integral over a ray:
`∫⁻ t in Ioi 0, g (p + t) = ∫⁻ t in Ioi p, g t`. -/
private lemma setLIntegral_Ioi_zero_comp_add (g : ℝ → ℝ≥0∞) (p : ℝ) :
    ∫⁻ t in Ioi 0, g (p + t) = ∫⁻ t in Ioi p, g t := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_add_right_eq_self (μ := volume) ((Ioi p).indicator g) p]
  congr 1
  funext t
  simp only [Set.indicator, Set.mem_Ioi]
  by_cases ht : 0 < t
  · rw [ite_eq_left ht, ite_eq_left (by linarith), add_comm]
  · rw [ite_eq_right ht, ite_eq_right (by linarith)]

variable [Nonempty (Fin n)]

lemma measurable_reserveReceipt {r : ℝ} (hr : 0 ≤ r) : Measurable (reserveReceipt (n := n) r) := by
  have : reserveReceipt (n := n) r =
      fun b => if r ≤ highestBid b then max r (secondHighestBid b) else 0 :=
    funext (reserveReceipt_eq_ite hr)
  rw [this]
  exact Measurable.ite (measurableSet_le_highestBid r)
    (measurable_const.max measurable_secondHighestBid) measurable_const

lemma reserveReceipt_nonneg {r : ℝ} (hr : 0 ≤ r) (b : Fin n → ℝ) : 0 ≤ reserveReceipt r b := by
  rw [reserveReceipt_eq_ite hr]
  split_ifs
  · exact hr.trans (le_max_left _ _)
  · exact le_rfl

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- **Layer-cake formula for the reserve revenue**, the inclusive-tail form of Lemma 7 of
Jin–Lu–Tang–Xiao (due to Cesa-Bianchi, Gentile and Mansour). With at least one bidder, for every
reserve `r ≥ 0`, as an identity in `ℝ≥0∞`,
`AR(r) = ofReal r * P(r ≤ highestBid) + ∫⁻ t in Ioi r, P(t < secondHighestBid)`. The paper
prints the first term as `p (1 - D₁(p)) = p P(highest > p)`; the two differ when the highest
value has an atom at the reserve (one bidder of value `1` with reserve `1` earns `1`, where the
printed form gives `0`), and the inclusive form here follows the paper's proof. -/
theorem anonymousReserveRevenue_eq {r : ℝ} (hr : 0 ≤ r) :
    anonymousReserveRevenue μ r =
      ENNReal.ofReal r * Measure.pi μ {b | r ≤ highestBid b} +
        ∫⁻ t in Ioi r, Measure.pi μ {b | t < secondHighestBid b} := by
  have hpt : ∀ b : Fin n → ℝ, ENNReal.ofReal (reserveReceipt r b) =
      {b | r ≤ highestBid b}.indicator (fun _ => ENNReal.ofReal r) b +
        ENNReal.ofReal (max (secondHighestBid b - r) 0) := by
    intro b
    rw [reserveReceipt_eq_ite hr]
    by_cases h : r ≤ highestBid b
    · rw [ite_eq_left h, Set.indicator_of_mem (show b ∈ {b | r ≤ highestBid b} from h),
        ← ENNReal.ofReal_add hr (le_max_right _ _)]
      congr 1
      rcases le_total r (secondHighestBid b) with h' | h'
      · rw [max_eq_right h', max_eq_left (by linarith)]; ring
      · rw [max_eq_left h', max_eq_right (by linarith)]; ring
    · rw [ite_eq_right h, Set.indicator_of_notMem (show b ∉ {b | r ≤ highestBid b} from h),
        zero_add]
      have := secondHighestBid_le_highestBid b
      rw [max_eq_right (by push Not at h; linarith), ENNReal.ofReal_zero]
  rw [anonymousReserveRevenue]
  simp_rw [hpt]
  rw [lintegral_add_left ((measurable_const.indicator (measurableSet_le_highestBid r))),
    lintegral_indicator_const (measurableSet_le_highestBid r)]
  congr 1
  have hm : Measurable fun b : Fin n → ℝ => max (secondHighestBid b - r) 0 :=
    (measurable_secondHighestBid.sub_const r).max measurable_const
  rw [lintegral_eq_lintegral_meas_lt (f := fun b : Fin n → ℝ => max (secondHighestBid b - r) 0) _
    (Eventually.of_forall fun b => le_max_right _ _) hm.aemeasurable,
    ← setLIntegral_Ioi_zero_comp_add (fun t => Measure.pi μ {b | t < secondHighestBid b}) r]
  refine setLIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) fun t (ht : (0 : ℝ) < t) => ?_
  congr 1
  ext b
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    rcases le_total (secondHighestBid b - r) 0 with h' | h'
    · rw [max_eq_right h'] at h; exact absurd h (not_lt.2 ht.le)
    · rw [max_eq_left h'] at h; linarith
  · intro h
    exact lt_max_of_lt_left (by linarith)

omit [Nonempty (Fin n)] in
/-- First-order bound: for probability laws `μ i`, if `anonymousPricingBenchmark μ ≤ ofReal A`
with `A ≥ 0`, then `1 - A / x ≤ ∏ μ i (Iio x)` at every price `x > 0`. -/
theorem one_sub_div_le_prod_of_benchmark_le {A : ℝ} (hA : 0 ≤ A)
    (hAP : anonymousPricingBenchmark μ ≤ ENNReal.ofReal A) {x : ℝ} (hx : 0 < x) :
    1 - A / x ≤ ∏ i, (μ i (Iio x)).toReal := by
  have h := (ofReal_integral_anonymousReceipt_le_benchmark μ hx.le).trans hAP
  rw [expectedAnonymousRevenue_eq, ENNReal.ofReal_le_ofReal_iff hA] at h
  simp only [measureReal_def] at h
  have h3 : 1 - ∏ i, (μ i (Iio x)).toReal ≤ A / x := by
    rw [le_div_iff₀ hx]; nlinarith
  linarith

omit [Nonempty (Fin n)] in
/-- Second-order bound: for probability laws `μ i`, if `anonymousPricingBenchmark μ ≤ ofReal A`
with `A > 0`, then for every `t > A` the upper tail of the second-highest bid satisfies
`P(t < secondHighestBid) ≤ ofReal (tailBound (A / t))`, where
`tailBound (A / t) = 1 - c (1 - log c)` with `c = 1 - A / t`. -/
theorem pi_lt_secondHighestBid_le_of_benchmark_le {A : ℝ} (hA : 0 < A)
    (hAP : anonymousPricingBenchmark μ ≤ ENNReal.ofReal A) {t : ℝ} (ht : A < t) :
    Measure.pi μ {b | t < secondHighestBid b} ≤ ENNReal.ofReal (tailBound (A / t)) := by
  classical
  have ht0 : 0 < t := hA.trans ht
  set F : Fin n → ℝ := fun i => (μ i (Iic t)).toReal with hF
  have hF0 : ∀ i, 0 ≤ F i := fun i => ENNReal.toReal_nonneg
  have hF1 : ∀ i, F i ≤ 1 := fun i => by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ i) (s := Iic t))
    simpa using this
  set c : ℝ := 1 - A / t with hc
  have hcpos : 0 < c := by rw [hc, sub_pos, div_lt_one ht0]; exact ht
  have hcF : c ≤ ∏ i, F i := by
    refine (one_sub_div_le_prod_of_benchmark_le μ hA.le hAP ht0).trans
      (Finset.prod_le_prod₀ (fun i _ => ENNReal.toReal_nonneg) fun i _ => ?_)
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Iio_subset_Iic_self)
  have hkey := le_prod_add_sum_of_le_prod F hF0 hF1 hcpos hcF
  rw [pi_lt_secondHighestBid_eq μ ht0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have : tailBound (A / t) = 1 - c * (1 - Real.log c) := by rw [tailBound, hc]; ring
  rw [this]
  linarith

/-- The `π²/6` bound at a fixed reserve: with at least one bidder and probability laws `μ i`,
if `anonymousPricingBenchmark μ ≤ ofReal A` with `A > 0`, then every reserve `r ≥ 0` has
`anonymousReserveRevenue μ r ≤ ofReal (A * (π² / 6))`. -/
theorem anonymousReserveRevenue_le {A : ℝ} (hA : 0 < A)
    (hAP : anonymousPricingBenchmark μ ≤ ENNReal.ofReal A) {r : ℝ} (hr : 0 ≤ r) :
    anonymousReserveRevenue μ r ≤ ENNReal.ofReal (A * (π ^ 2 / 6)) := by
  set T : ℝ → ℝ≥0∞ := fun t => Measure.pi μ {b | t < secondHighestBid b}
  have hTA : ∫⁻ t in Ioi A, T t ≤ ENNReal.ofReal (A * (π ^ 2 / 6 - 1)) := by
    rw [← lintegral_tailBound hA]
    exact setLIntegral_mono' measurableSet_Ioi fun t ht =>
      pi_lt_secondHighestBid_le_of_benchmark_le μ hA hAP ht
  have hsplit : ENNReal.ofReal (A * (π ^ 2 / 6)) =
      ENNReal.ofReal A + ENNReal.ofReal (A * (π ^ 2 / 6 - 1)) := by
    rw [← ENNReal.ofReal_add hA.le (mul_nonneg hA.le basel_sub_one_nonneg)]
    congr 1; ring
  rw [anonymousReserveRevenue_eq μ hr, hsplit]
  rcases le_or_gt r A with hrA | hrA
  · have h1 : ENNReal.ofReal r * Measure.pi μ {b | r ≤ highestBid b} ≤ ENNReal.ofReal r :=
      mul_le_of_le_one_right' prob_le_one
    have h2 : ∫⁻ t in Ioi r, T t ≤
        ENNReal.ofReal (A - r) + ENNReal.ofReal (A * (π ^ 2 / 6 - 1)) := by
      rw [← Ioc_union_Ioi_eq_Ioi hrA, lintegral_union measurableSet_Ioi
        (Set.disjoint_left.2 fun t (h1 : t ∈ Ioc r A) (h2 : t ∈ Ioi A) =>
          absurd h1.2 (not_le.2 h2))]
      refine add_le_add ?_ hTA
      calc ∫⁻ t in Ioc r A, T t ≤ ∫⁻ _ in Ioc r A, 1 :=
            lintegral_mono fun t => prob_le_one
        _ = ENNReal.ofReal (A - r) := by simp [Real.volume_Ioc]
    calc ENNReal.ofReal r * Measure.pi μ {b | r ≤ highestBid b} + ∫⁻ t in Ioi r, T t
        ≤ ENNReal.ofReal r + (ENNReal.ofReal (A - r) +
            ENNReal.ofReal (A * (π ^ 2 / 6 - 1))) := add_le_add h1 h2
      _ = ENNReal.ofReal A + ENNReal.ofReal (A * (π ^ 2 / 6 - 1)) := by
        rw [← add_assoc, ← ENNReal.ofReal_add hr (by linarith)]
        congr 2; ring
  · have h1 : ENNReal.ofReal r * Measure.pi μ {b | r ≤ highestBid b} ≤ ENNReal.ofReal A :=
      (ofReal_mul_measure_le_highestBid_le_anonymousPricingBenchmark μ hr).trans hAP
    have h2 : ∫⁻ t in Ioi r, T t ≤ ∫⁻ t in Ioi A, T t :=
      lintegral_mono_set (Ioi_subset_Ioi hrA.le)
    exact add_le_add h1 (h2.trans hTA)

/-- **Theorem 2 of Jin–Lu–Tang–Xiao, upper bound.** For finitely many (at least one)
independent bidders with arbitrary probability laws `μ i` on `ℝ`, the anonymous reserve
benchmark is at most `π²/6` times the anonymous pricing benchmark:
`anonymousReserveBenchmark μ ≤ ofReal (π² / 6) * anonymousPricingBenchmark μ`. -/
theorem anonymousReserveBenchmark_le :
    anonymousReserveBenchmark μ ≤ ENNReal.ofReal (π ^ 2 / 6) * anonymousPricingBenchmark μ := by
  by_cases htop : anonymousPricingBenchmark μ = ⊤
  · rw [htop, ENNReal.mul_top (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)]
    exact le_top
  set a := (anonymousPricingBenchmark μ).toReal
  have hfin : ∀ ε : ℝ, 0 < ε →
      anonymousReserveBenchmark μ ≤ ENNReal.ofReal ((a + ε) * (π ^ 2 / 6)) := by
    intro ε hε
    have ha : 0 ≤ a := ENNReal.toReal_nonneg
    refine iSup₂_le fun r hr => anonymousReserveRevenue_le μ (by linarith) ?_ hr
    rw [← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal ((a + ε) * (π ^ 2 / 6))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal ((a + 0) * (π ^ 2 / 6)))) :=
    ((ENNReal.continuous_ofReal.comp ((continuous_const.add continuous_id).mul
      continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => hfin ε hε)
  rwa [add_zero, mul_comm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal htop] at this

omit [∀ i, IsProbabilityMeasure (μ i)] in
lemma anonymousReserveRevenue_le_benchmark {r : ℝ} (hr : 0 ≤ r) :
    anonymousReserveRevenue μ r ≤ anonymousReserveBenchmark μ :=
  le_iSup₂ (f := fun r (_ : r ∈ Ici (0 : ℝ)) => anonymousReserveRevenue μ r) r hr

/-- For probability laws `μ i` with `anonymousPricingBenchmark μ ≠ ⊤`, the reserve receipt is
integrable at every reserve `r ≥ 0`, even though values need not have finite means. -/
theorem integrable_reserveReceipt (h : anonymousPricingBenchmark μ ≠ ⊤) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (reserveReceipt r) (Measure.pi μ) := by
  refine ⟨(measurable_reserveReceipt hr).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (reserveReceipt_nonneg hr))]
  refine lt_of_le_of_lt ((anonymousReserveRevenue_le_benchmark μ hr).trans
    (anonymousReserveBenchmark_le μ)) ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.lt_top

/-- For probability laws `μ i` with `anonymousPricingBenchmark μ ≠ ⊤` and a reserve `r ≥ 0`,
`ofReal (∫ b, reserveReceipt r b ∂Measure.pi μ) = anonymousReserveRevenue μ r`. The hypothesis
`r ≥ 0` is needed: for a negative reserve the receipt can be negative, and the lower integral
counts negative receipts as `0`. -/
theorem ofReal_integral_reserveReceipt (h : anonymousPricingBenchmark μ ≠ ⊤) {r : ℝ}
    (hr : 0 ≤ r) :
    ENNReal.ofReal (∫ b, reserveReceipt r b ∂Measure.pi μ) = anonymousReserveRevenue μ r :=
  ofReal_integral_eq_lintegral_ofReal (integrable_reserveReceipt μ h hr)
    (Eventually.of_forall (reserveReceipt_nonneg hr))

/-- The real-valued form of the upper bound: for probability laws `μ i` with
`anonymousPricingBenchmark μ ≠ ⊤` and a reserve `r ≥ 0`,
`∫ b, reserveReceipt r b ∂Measure.pi μ ≤ π² / 6 * (anonymousPricingBenchmark μ).toReal`. -/
theorem integral_reserveReceipt_le (h : anonymousPricingBenchmark μ ≠ ⊤) {r : ℝ} (hr : 0 ≤ r) :
    ∫ b, reserveReceipt r b ∂Measure.pi μ ≤ π ^ 2 / 6 * (anonymousPricingBenchmark μ).toReal := by
  have h1 := (anonymousReserveRevenue_le_benchmark μ hr).trans (anonymousReserveBenchmark_le μ)
  rw [← ofReal_integral_reserveReceipt μ h hr, ← ENNReal.ofReal_toReal h,
    ← ENNReal.ofReal_mul (by positivity)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

end Revenue

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
