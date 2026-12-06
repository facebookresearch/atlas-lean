/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.CappedEqualRevenue
public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.Program
public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral
import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.GeneralAuction
import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.SupportEnvelope
import MathlibExt.GameTheory.MechanismDesign.InterimOfDominant

@[expose] public section

/-! # The capped equal-revenue family: optimal revenue `2 - 1 / H`

Two independent bidders (`cappedEqualRevenueLaws H`). Bidder `0` has the capped equal-revenue
law `cappedEqualRevenueLaw H`: its values lie in `[1, H]`, it accepts a price `p ∈ [1, H]` with
probability `1 / p`, and its highest value `H` is an atom of mass `1 / H`. Bidder `1` has the
value `1`. Throughout the cap is `H ≥ 1`.

* **Revenue curves.** On `[0, 1]` the raw revenue curve `q ↦ q · quantilePrice q` of bidder `0`
  is `min (H q) 1` and that of bidder `1` is `q` (`revenueCurve_cappedEqualRevenueLaw`,
  `revenueCurve_dirac_one`). For `0 < q < 1 / H` the price of quantile `q` is `H`, which sells
  with probability exactly `1 / H`, not `q`; the value `H q` is the revenue of posting `H` with
  probability `H q` and making no offer otherwise.
* **Ex ante relaxation.** The ex ante program of these curves has greatest value `2 - 1 / H`,
  attained by the quantiles `1 / H` for bidder `0` and `1 - 1 / H` for bidder `1`
  (`isGreatest_exAnteValues_cappedEqualRevenue`, `exAnteRevenue_cappedEqualRevenue`).
* **Optimal revenue.** Consider mechanisms with a measurable allocation rule `p`, `p t i ∈ [0, 1]`
  and `∑ i, p t i ≤ 1` at every profile, and payments `x` with each `t ↦ x t i` integrable under
  the product law. If the interim rules are incentive compatible for all types and reports in
  `[0, ∞)` and give the type `0` a nonnegative utility, the expected revenue is at most
  `2 - 1 / H` (`integral_sum_payment_le_cappedEqualRevenue`). The same bound holds when incentive
  compatibility and participation are required only on the carriers `[1, H]` and `{1}` of the two
  laws (`integral_sum_payment_le_cappedEqualRevenue_carrier`). Posting the price `H` to bidder
  `0` and, only if bidder `0` refuses, the price `1` to bidder `1` (`sequentialPostedPrice` in
  index order) satisfies every one of these conditions, with payment slices integrable at every
  report, and earns exactly `2 - 1 / H`. So
  `2 - 1 / H` is the greatest expected revenue in each of these classes
  (`isGreatest_cappedEqualRevenue_revenue`, `isGreatest_cappedEqualRevenue_revenue_of_slices`,
  `isGreatest_cappedEqualRevenue_revenue_carrier`).

The interim rules are the Bochner integrals `interimAlloc`, `interimPayment` of report slices
under the product law; at a report whose payment slice is not integrable the interim payment is
`0` by convention. The variant with slices requires integrable payment slices at every report
`s ≥ 0`, so that the interim payment is an expected payment at every legal report.

Since the best anonymous price and the best anonymous reserve earn `1`
(`cappedEqualRevenue_exact_benchmarks`), the optimum is `2 - 1 / H` times either benchmark. Over
`H ≥ 1` these values have least upper bound `2`, which no cap attains
(`isLUB_cappedEqualRevenue_optimum`). This concerns this family only; it is not a bound on the
ratio for other laws.

Source: the simple-versus-optimal mechanisms course notes, Unit 7, Problem 7.5 (the ex ante
relaxation of this instance equals the revenue of the offers) and Unit 9, Problem 9.5 (the ratio
`2 - 1 / H` stays below its supremum `2`). The instance itself, with its anonymous benchmarks, is
that of `CappedEqualRevenue`, which documents its origin.
-/

open Set MeasureTheory Filter Topology
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation (exAnteValues exAnteRevenue)

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

variable {H : ℝ}

/-! ### Revenue curves -/

/-- Acceptance probabilities at every real price, for a cap `H ≥ 1`. -/
private theorem cappedEqualRevenueLaw_real_Ici_eq (hH : 1 ≤ H) (p : ℝ) :
    (cappedEqualRevenueLaw H).real (Ici p) =
      if p ≤ 1 then 1 else if p ≤ H then 1 / p else 0 := by
  split_ifs with h1 h2
  · rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ,
      cappedEqualRevenueLaw_real_Iio_of_le_one hH h1, sub_zero]
  · exact cappedEqualRevenueLaw_real_Ici (le_of_lt (not_le.mp h1)) h2
  · rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ,
      cappedEqualRevenueLaw_real_Iio_of_lt (not_le.mp h2), sub_self]

/-- **Revenue curve of bidder `0`.** For a cap `H ≥ 1` and `q ∈ [0, 1]`, the raw revenue curve
`revenueCurve (cappedEqualRevenueLaw H) q = q · quantilePrice q` is `min (H q) 1`. For
`0 < q ≤ 1 / H` the price of quantile `q` is the highest value `H`, and the curve is `H q`; posting
`H` sells with probability exactly `1 / H` (the atom at `H`), so for `q < 1 / H` the value `H q`
is the revenue of posting `H` with probability `H q` and making no offer otherwise, not the
expected receipt `1` of posting `H`. For `1 / H ≤ q ≤ 1` the quantile price is `1 / q`, which sells
with probability exactly `q`. At `q = 0` the curve is `0`: the price of quantile `0` is `0` by the
real-supremum convention, not `H`. -/
theorem revenueCurve_cappedEqualRevenueLaw (hH : 1 ≤ H) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    revenueCurve (cappedEqualRevenueLaw H) q = min (H * q) 1 := by
  have hH0 : 0 < H := by linarith
  obtain ⟨hq0, hq1⟩ := hq
  rcases hq0.eq_or_lt with h | h
  · subst h; simp [revenueCurve]
  by_cases hqH : q ≤ 1 / H
  · have hset : {p | q ≤ (cappedEqualRevenueLaw H).real (Ici p)} = Iic H := by
      ext p
      simp only [mem_ofPred_eq, mem_Iic, cappedEqualRevenueLaw_real_Ici_eq hH]
      split_ifs with h1 h2
      · exact ⟨fun _ => h1.trans hH, fun _ => hq1⟩
      · refine ⟨fun _ => h2, fun _ => hqH.trans ?_⟩
        exact one_div_le_one_div_of_le (by linarith [not_le.mp h1]) h2
      · exact ⟨fun h' => absurd h' (not_le.mpr h), fun h' => absurd h' h2⟩
    rw [revenueCurve, quantilePrice_eq_of_setOf_eq_Iic hset]
    have : q * H ≤ 1 := by rwa [le_div_iff₀ hH0] at hqH
    rw [min_eq_left (by linarith), mul_comm]
  · rw [not_le] at hqH
    have hqinv : 1 / q < H := by
      rw [div_lt_iff₀ h]; rw [div_lt_iff₀ hH0] at hqH; linarith
    have hset : {p | q ≤ (cappedEqualRevenueLaw H).real (Ici p)} = Iic (1 / q) := by
      ext p
      simp only [mem_ofPred_eq, mem_Iic, cappedEqualRevenueLaw_real_Ici_eq hH]
      split_ifs with h1 h2
      · exact ⟨fun _ => h1.trans (by rw [le_div_iff₀ h]; linarith), fun _ => hq1⟩
      · rw [le_div_iff₀ (by linarith [not_le.mp h1] : (0 : ℝ) < p), le_div_iff₀ h, mul_comm]
      · refine ⟨fun h' => absurd h' (not_le.mpr h), fun h' => ?_⟩
        exact absurd (h'.trans hqinv.le) h2
    rw [revenueCurve, quantilePrice_eq_of_setOf_eq_Iic hset]
    have : 1 ≤ H * q := by rw [div_lt_iff₀ hH0] at hqH; linarith
    rw [min_eq_right this]
    field_simp

/-- **Revenue curve of bidder `1`.** For `q ∈ [0, 1]`, the raw revenue curve of the point mass at
`1` is `q`: for `q > 0` the price of quantile `q` is `1`, which sells with probability `1`. -/
theorem revenueCurve_dirac_one {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    revenueCurve (Measure.dirac (1 : ℝ)) q = q := by
  rcases hq.1.eq_or_lt with h | h
  · subst h; simp [revenueCurve]
  · rw [revenueCurve, quantilePrice_dirac ⟨h, hq.2⟩, mul_one]

/-- For a cap `H ≥ 1`, both laws of the instance give no mass to negative values. -/
private theorem cappedEqualRevenueLaws_Iio_zero (hH : 1 ≤ H) (i : Fin 2) :
    cappedEqualRevenueLaws H i (Iio 0) = 0 := by
  fin_cases i
  · change cappedEqualRevenueLaw H (Iio 0) = 0
    have h := cappedEqualRevenueLaw_real_Iio_of_le_one hH (p := 0) zero_le_one
    rwa [measureReal_eq_zero_iff] at h
  · change Measure.dirac (1 : ℝ) (Iio 0) = 0
    rw [Measure.dirac_apply' _ measurableSet_Iio]
    simp

/-! ### The ex ante relaxation -/

/-- **Ex ante program.** Let bidder `0` have the capped equal-revenue law with cap `H ≥ 1`
(values in `[1, H]`, a price `p ∈ [1, H]` accepted with probability `1 / p`, an atom of mass
`1 / H` at the highest value `H`) and bidder `1` the value `1`. Let `R i` be their raw revenue
curves `q ↦ q · sSup {v | q ≤ (ν i).real [v, ∞)}`, which are `min (H q) 1` and `q` on `[0, 1]`.
Over quantiles `q` with `q 0, q 1 ≥ 0` and `q 0 + q 1 ≤ 1`, the values `R 0 (q 0) + R 1 (q 1)`
have greatest element `2 - 1 / H`, attained at `q 0 = 1 / H` and `q 1 = 1 - 1 / H`. This is the
computation of the course notes, Unit 7, Problem 7.5. -/
theorem isGreatest_exAnteValues_cappedEqualRevenue (hH : 1 ≤ H) :
    IsGreatest
      (exAnteValues fun i q => q * sSup {v | q ≤ (cappedEqualRevenueLaws H i).real (Ici v)})
      (2 - 1 / H) := by
  have hH0 : 0 < H := by linarith
  have hinv : 1 / H ≤ 1 := by rw [div_le_one hH0]; exact hH
  have hinv0 : 0 ≤ 1 / H := by positivity
  have e : H * (1 / H) = 1 := by field_simp
  have R0 : ∀ q ∈ Icc (0 : ℝ) 1,
      q * sSup {v | q ≤ (cappedEqualRevenueLaws H 0).real (Ici v)} = min (H * q) 1 :=
    fun q hq => revenueCurve_cappedEqualRevenueLaw hH hq
  have R1 : ∀ q ∈ Icc (0 : ℝ) 1,
      q * sSup {v | q ≤ (cappedEqualRevenueLaws H 1).real (Ici v)} = q :=
    fun q hq => revenueCurve_dirac_one hq
  refine ⟨⟨![1 / H, 1 - 1 / H], ⟨fun i => ?_, ?_⟩, ?_⟩, ?_⟩
  · fin_cases i
    · exact hinv0
    · change 0 ≤ 1 - 1 / H
      linarith
  · rw [Fin.sum_univ_two]
    change 1 / H + (1 - 1 / H) ≤ 1
    linarith
  · change ∑ i : Fin 2, _ = _
    rw [Fin.sum_univ_two]
    change 1 / H * sSup {v | 1 / H ≤ (cappedEqualRevenueLaws H 0).real (Ici v)} +
      (1 - 1 / H) * sSup {v | 1 - 1 / H ≤ (cappedEqualRevenueLaws H 1).real (Ici v)} = _
    rw [R0 _ ⟨hinv0, hinv⟩, R1 _ ⟨by linarith, by linarith⟩, e, min_self]
    ring
  · rintro _ ⟨q, ⟨hq0, hqs⟩, rfl⟩
    rw [Fin.sum_univ_two] at hqs
    change ∑ i : Fin 2, _ ≤ _
    rw [Fin.sum_univ_two]
    beta_reduce
    have h0 : q 0 ∈ Icc (0 : ℝ) 1 := ⟨hq0 0, by linarith [hq0 1]⟩
    have h1 : q 1 ∈ Icc (0 : ℝ) 1 := ⟨hq0 1, by linarith [hq0 0]⟩
    rw [R0 _ h0, R1 _ h1]
    rcases le_total (H * q 0) 1 with h | h
    · rw [min_eq_left h]
      have hq : q 0 ≤ 1 / H := by rw [le_div_iff₀ hH0]; linarith
      nlinarith [mul_nonneg (sub_nonneg.2 hH) (sub_nonneg.2 hq)]
    · rw [min_eq_right h]
      have hq : 1 / H ≤ q 0 := by rw [div_le_iff₀ hH0]; linarith
      linarith

/-- **Ex ante revenue of the instance.** For a cap `H ≥ 1`, the ex ante revenue `exAnteRevenue`
of the raw revenue curves of the capped equal-revenue law with cap `H` (bidder `0`) and of the
value `1` (bidder `1`), which are `min (H q) 1` and `q` on `[0, 1]`, is `2 - 1 / H` (course notes,
Unit 7, Problem 7.5). -/
theorem exAnteRevenue_cappedEqualRevenue (hH : 1 ≤ H) :
    exAnteRevenue (fun i q => q * sSup {v | q ≤ (cappedEqualRevenueLaws H i).real (Ici v)}) =
      2 - 1 / H :=
  (isGreatest_exAnteValues_cappedEqualRevenue hH).csSup_eq

/-! ### The upper bound for mechanisms -/

/-- **Optimal-revenue upper bound, all reports.** Let bidder `0` have the capped equal-revenue law
with cap `H ≥ 1` (values in `[1, H]`, an atom of mass `1 / H` at the highest value `H`) and bidder
`1` the value `1`, independently. Consider a mechanism with a measurable allocation rule `p`,
`p t i ∈ [0, 1]` and `∑ i, p t i ≤ 1` at every profile, and payments `x` with each `t ↦ x t i`
integrable under the product law. If its interim rules are incentive compatible for all types and
reports in `[0, ∞)` and the type `0` has a nonnegative interim utility, its expected revenue is at
most `2 - 1 / H`. The interim payment at a report whose payment slice is not integrable is `0` by
convention. -/
theorem integral_sum_payment_le_cappedEqualRevenue (hH : 1 ≤ H)
    {p x : (Fin 2 → ℝ) → Fin 2 → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi (cappedEqualRevenueLaws H)))
    (hIC : ∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (cappedEqualRevenueLaws H)) p i)
      (interimPayment (Measure.pi (cappedEqualRevenueLaws H)) x i) 0 b)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi (cappedEqualRevenueLaws H)) p i)
      (interimPayment (Measure.pi (cappedEqualRevenueLaws H)) x i) 0) :
    ∫ t, ∑ i, x t i ∂(Measure.pi (cappedEqualRevenueLaws H)) ≤ 2 - 1 / H := by
  rw [← exAnteRevenue_cappedEqualRevenue hH]
  exact ExAnteRelaxation.integral_sum_payment_le_exAnteRevenue_raw (cappedEqualRevenueLaws H)
    (cappedEqualRevenueLaws_Iio_zero hH) hpm hp hfeas hx hIC hIR
    (fun i => (isRegular_cappedEqualRevenueLaws hH i).concaveOn_Icc
      (cappedEqualRevenueLaws_Iio_zero hH i))
    (isGreatest_exAnteValues_cappedEqualRevenue hH).bddAbove

/-- The carriers `[1, H]` of bidder `0`'s law and `{1}` of bidder `1`'s law. -/
private theorem cappedEqualRevenueLaws_compl_carrier (hH : 1 ≤ H) (i : Fin 2) :
    cappedEqualRevenueLaws H i ((![Icc 1 H, {1}] : Fin 2 → Set ℝ) i)ᶜ = 0 := by
  fin_cases i
  · exact ae_iff.1 (ae_cappedEqualRevenueLaw_mem hH)
  · change Measure.dirac (1 : ℝ) ({1} : Set ℝ)ᶜ = 0
    rw [Measure.dirac_apply' _ (measurableSet_singleton 1).compl]
    simp

/-- **Optimal-revenue upper bound, carriers.** Let bidder `0` have the capped equal-revenue law
with cap `H ≥ 1` (carried by `[1, H]`, with an atom of mass `1 / H` at the highest value `H`) and
bidder `1` the value `1` (carried by `{1}`), independently. Consider a mechanism with a measurable
allocation rule `p`, `p t i ∈ [0, 1]` and `∑ i, p t i ≤ 1` at every profile, and payments `x` with
each `t ↦ x t i` integrable under the product law. If its interim rules are incentive compatible
for every report and type in the bidder's carrier, and every type in the carrier has a nonnegative
interim utility, its expected revenue is at most `2 - 1 / H`. No condition is imposed at reports or
types outside the carriers. -/
theorem integral_sum_payment_le_cappedEqualRevenue_carrier (hH : 1 ≤ H)
    {p x : (Fin 2 → ℝ) → Fin 2 → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi (cappedEqualRevenueLaws H)))
    (hIC : ∀ i, ∀ s ∈ (![Icc 1 H, {1}] : Fin 2 → Set ℝ) i,
      ∀ t ∈ (![Icc 1 H, {1}] : Fin 2 → Set ℝ) i,
      t * interimAlloc (Measure.pi (cappedEqualRevenueLaws H)) p i s -
        interimPayment (Measure.pi (cappedEqualRevenueLaws H)) x i s ≤
      truthfulUtility (interimAlloc (Measure.pi (cappedEqualRevenueLaws H)) p i)
        (interimPayment (Measure.pi (cappedEqualRevenueLaws H)) x i) t)
    (hIR : ∀ i, ∀ t ∈ (![Icc 1 H, {1}] : Fin 2 → Set ℝ) i,
      0 ≤ truthfulUtility (interimAlloc (Measure.pi (cappedEqualRevenueLaws H)) p i)
        (interimPayment (Measure.pi (cappedEqualRevenueLaws H)) x i) t) :
    ∫ t, ∑ i, x t i ∂(Measure.pi (cappedEqualRevenueLaws H)) ≤ 2 - 1 / H := by
  rw [← exAnteRevenue_cappedEqualRevenue hH]
  exact ExAnteRelaxation.integral_sum_payment_le_exAnteRevenue_support (cappedEqualRevenueLaws H)
    (cappedEqualRevenueLaws_Iio_zero hH) (cappedEqualRevenueLaws_compl_carrier hH) hpm hp hfeas
    hx hIC hIR
    (fun i => (isRegular_cappedEqualRevenueLaws hH i).concaveOn_Icc
      (cappedEqualRevenueLaws_Iio_zero hH i))
    (fun i _ _ _ hq hcq => ExAnteRelaxation.raw_revenueCurve_majorizes _ hq hcq)
    (isGreatest_exAnteValues_cappedEqualRevenue hH).bddAbove

/-! ### The offers attain the bound -/

section Offers

variable (H)

private theorem measurable_cappedEqualRevenueOffers_alloc (i : Fin 2) :
    Measurable fun t => (sequentialPostedPrice 1 (cappedEqualRevenueOffers H)).alloc t i := by
  classical
  simp_rw [sequentialPostedPrice_alloc]
  exact Measurable.ite (measurableSet_setOf_isFirstAcceptor _ _ i) measurable_const
    measurable_const

private theorem cappedEqualRevenueOffers_alloc_mem (t : Fin 2 → ℝ) (i : Fin 2) :
    (sequentialPostedPrice 1 (cappedEqualRevenueOffers H)).alloc t i ∈ Icc (0 : ℝ) 1 := by
  classical
  rw [sequentialPostedPrice_alloc]
  split_ifs <;> norm_num

private theorem sum_cappedEqualRevenueOffers_alloc_le (t : Fin 2 → ℝ) :
    ∑ i, (sequentialPostedPrice 1 (cappedEqualRevenueOffers H)).alloc t i ≤ 1 :=
  (sequentialPostedPrice_alloc_mem 1 _ t).2

variable {H}

private theorem abs_cappedEqualRevenueOffers_pay_le (hH : 1 ≤ H) (t : Fin 2 → ℝ) (i : Fin 2) :
    |(sequentialPostedPrice 1 (cappedEqualRevenueOffers H)).pay t i| ≤ H := by
  classical
  rw [sequentialPostedPrice_pay]
  split_ifs
  · fin_cases i
    · change |H| ≤ H
      rw [abs_of_pos (by linarith)]
    · change |(1 : ℝ)| ≤ H
      rw [abs_one]; exact hH
  · simp; linarith

private theorem ae_cappedEqualRevenueLaws_nonneg (hH : 1 ≤ H) :
    ∀ᵐ t ∂Measure.pi (cappedEqualRevenueLaws H), ∀ j, 0 ≤ t j := by
  filter_upwards [ae_cappedEqualRevenueLaws hH] with t ht j
  fin_cases j
  · exact zero_le_one.trans ht.1.1
  · change 0 ≤ t 1
    rw [ht.2]; exact zero_le_one

private theorem integrable_cappedEqualRevenueOffers_alloc_slice (i : Fin 2) (s : ℝ) :
    Integrable (fun t => (sequentialPostedPrice 1 (cappedEqualRevenueOffers H)).alloc
      (Function.update t i s) i) (Measure.pi (cappedEqualRevenueLaws H)) :=
  integrable_reportSlice_of_bounded (measurable_cappedEqualRevenueOffers_alloc H i) (C := 1)
    (fun t => abs_le.2 ⟨by linarith [(cappedEqualRevenueOffers_alloc_mem H t i).1],
      (cappedEqualRevenueOffers_alloc_mem H t i).2⟩) s

private theorem integrable_cappedEqualRevenueOffers_pay_slice (hH : 1 ≤ H) (i : Fin 2) (s : ℝ) :
    Integrable (fun t => (sequentialPostedPrice 1 (cappedEqualRevenueOffers H)).pay
      (Function.update t i s) i) (Measure.pi (cappedEqualRevenueLaws H)) :=
  integrable_reportSlice_of_bounded (measurable_sequentialPostedPrice_pay 1 _ i)
    (abs_cappedEqualRevenueOffers_pay_le hH · i) s

/-- The offers (the price `H` to bidder `0`, then `1` to bidder `1` only if bidder `0` refuses):
integrable payments and payment slices, interim incentive compatibility on `[0, ∞)` and interim
participation at every type `v ≥ 0`. -/
private theorem cappedEqualRevenueOffers_admissible (hH : 1 ≤ H) :
    let M := sequentialPostedPrice 1 (cappedEqualRevenueOffers H)
    let μ := Measure.pi (cappedEqualRevenueLaws H)
    (∀ i, Integrable (fun t => M.pay t i) μ) ∧
      HasIntegrableReportSlices μ M.pay (fun _ => Ici 0) ∧
      (∀ i b, IsIncentiveCompatibleOn (interimAlloc μ M.alloc i) (interimPayment μ M.pay i) 0 b) ∧
      ∀ i v, 0 ≤ v →
        0 ≤ truthfulUtility (interimAlloc μ M.alloc i) (interimPayment μ M.pay i) v := by
  intro M μ
  refine ⟨fun i => integrable_sequentialPostedPrice_pay _ 1 _ i,
    fun i s _ => integrable_cappedEqualRevenueOffers_pay_slice hH i s, fun i b => ?_,
    fun i v hv => ?_⟩
  · exact QuasilinearMechanism.isIncentiveCompatibleOn_interim_of_isDSIC M
      (sequentialPostedPrice_isDSIC 1 _) μ (ae_cappedEqualRevenueLaws_nonneg hH) le_rfl i
      (fun s _ => integrable_cappedEqualRevenueOffers_alloc_slice i s)
      (fun s _ => integrable_cappedEqualRevenueOffers_pay_slice hH i s)
  · exact QuasilinearMechanism.truthfulUtility_interim_nonneg_of_isIndividuallyRational M
      (sequentialPostedPrice_isIndividuallyRational 1 _) μ (ae_cappedEqualRevenueLaws_nonneg hH) i
      hv (integrable_cappedEqualRevenueOffers_alloc_slice i v)
      (integrable_cappedEqualRevenueOffers_pay_slice hH i v)

end Offers

/-! ### The optimum -/

/-- **Optimal revenue of the instance, all reports.** Let bidder `0` have the capped equal-revenue
law with cap `H ≥ 1` (values in `[1, H]`, an atom of mass `1 / H` at the highest value `H`) and
bidder `1` the value `1`, independently. Then `2 - 1 / H` is the greatest expected revenue over
mechanisms with a measurable allocation rule `p`, `p t i ∈ [0, 1]` and `∑ i, p t i ≤ 1` at every
profile, payments `x` with each `t ↦ x t i` integrable under the product law, interim rules
incentive compatible for all types and reports in `[0, ∞)`, and a nonnegative interim utility at
type `0`. It is attained by posting the price `H` to bidder `0` and, only if bidder `0` refuses,
the price `1` to bidder `1` (course notes, Unit 7, Problem 7.5). -/
theorem isGreatest_cappedEqualRevenue_revenue (hH : 1 ≤ H) :
    IsGreatest {r : ℝ | ∃ p x : (Fin 2 → ℝ) → Fin 2 → ℝ,
      (∀ i, Measurable fun t => p t i) ∧ (∀ t i, p t i ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, ∑ i, p t i ≤ 1) ∧
      (∀ i, Integrable (fun t => x t i) (Measure.pi (cappedEqualRevenueLaws H))) ∧
      (∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (cappedEqualRevenueLaws H)) p i)
        (interimPayment (Measure.pi (cappedEqualRevenueLaws H)) x i) 0 b) ∧
      (∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi (cappedEqualRevenueLaws H)) p i)
        (interimPayment (Measure.pi (cappedEqualRevenueLaws H)) x i) 0) ∧
      r = ∫ t, ∑ i, x t i ∂(Measure.pi (cappedEqualRevenueLaws H))} (2 - 1 / H) := by
  obtain ⟨hx, -, hIC, hIR⟩ := cappedEqualRevenueOffers_admissible hH
  refine ⟨⟨_, _, measurable_cappedEqualRevenueOffers_alloc H,
    cappedEqualRevenueOffers_alloc_mem H, sum_cappedEqualRevenueOffers_alloc_le H, hx, hIC,
    fun i => hIR i 0 le_rfl, (cappedEqualRevenue_offerRevenue hH).symm⟩, ?_⟩
  rintro _ ⟨p, x, hpm, hp, hfeas, hx, hIC, hIR, rfl⟩
  exact integral_sum_payment_le_cappedEqualRevenue hH hpm hp hfeas hx hIC hIR

/-- **Optimal revenue of the instance, with integrable payment slices.** Let bidder `0` have the
capped equal-revenue law with cap `H ≥ 1` (values in `[1, H]`, an atom of mass `1 / H` at the
highest value `H`) and bidder `1` the value `1`, independently. Then `2 - 1 / H` is the greatest
expected revenue over mechanisms with a measurable allocation rule `p`, `p t i ∈ [0, 1]` and
`∑ i, p t i ≤ 1` at every profile, payments `x` with each `t ↦ x t i` integrable under the
product law and with integrable payment slices at every report `s ≥ 0` (so every interim payment
is an expected payment), interim rules incentive compatible for all types and reports in
`[0, ∞)`, and a nonnegative interim utility at type `0`. It is attained by posting the price `H`
to bidder `0` and, only if bidder `0` refuses, the price `1` to bidder `1`. -/
theorem isGreatest_cappedEqualRevenue_revenue_of_slices (hH : 1 ≤ H) :
    IsGreatest {r : ℝ | ∃ p x : (Fin 2 → ℝ) → Fin 2 → ℝ,
      (∀ i, Measurable fun t => p t i) ∧ (∀ t i, p t i ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, ∑ i, p t i ≤ 1) ∧
      (∀ i, Integrable (fun t => x t i) (Measure.pi (cappedEqualRevenueLaws H))) ∧
      HasIntegrableReportSlices (Measure.pi (cappedEqualRevenueLaws H)) x (fun _ => Ici 0) ∧
      (∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (cappedEqualRevenueLaws H)) p i)
        (interimPayment (Measure.pi (cappedEqualRevenueLaws H)) x i) 0 b) ∧
      (∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi (cappedEqualRevenueLaws H)) p i)
        (interimPayment (Measure.pi (cappedEqualRevenueLaws H)) x i) 0) ∧
      r = ∫ t, ∑ i, x t i ∂(Measure.pi (cappedEqualRevenueLaws H))} (2 - 1 / H) := by
  obtain ⟨hx, hsl, hIC, hIR⟩ := cappedEqualRevenueOffers_admissible hH
  refine ⟨⟨_, _, measurable_cappedEqualRevenueOffers_alloc H,
    cappedEqualRevenueOffers_alloc_mem H, sum_cappedEqualRevenueOffers_alloc_le H, hx, hsl, hIC,
    fun i => hIR i 0 le_rfl, (cappedEqualRevenue_offerRevenue hH).symm⟩, ?_⟩
  rintro _ ⟨p, x, hpm, hp, hfeas, hx, -, hIC, hIR, rfl⟩
  exact integral_sum_payment_le_cappedEqualRevenue hH hpm hp hfeas hx hIC hIR

/-- **Optimal revenue of the instance, carriers.** Let bidder `0` have the capped equal-revenue
law with cap `H ≥ 1` (carried by `[1, H]`, with an atom of mass `1 / H` at the highest value `H`)
and bidder `1` the value `1` (carried by `{1}`), independently. Then `2 - 1 / H` is the greatest
expected revenue over mechanisms with a measurable allocation rule `p`, `p t i ∈ [0, 1]` and
`∑ i, p t i ≤ 1` at every profile, payments `x` with each `t ↦ x t i` integrable under the
product law, interim rules incentive compatible for every report and type in the bidder's
carrier, and a nonnegative interim utility at every type in the carrier. It is attained by
posting the price `H` to bidder `0` and, only if bidder `0` refuses, the price `1` to bidder
`1`. -/
theorem isGreatest_cappedEqualRevenue_revenue_carrier (hH : 1 ≤ H) :
    IsGreatest {r : ℝ | ∃ p x : (Fin 2 → ℝ) → Fin 2 → ℝ,
      (∀ i, Measurable fun t => p t i) ∧ (∀ t i, p t i ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, ∑ i, p t i ≤ 1) ∧
      (∀ i, Integrable (fun t => x t i) (Measure.pi (cappedEqualRevenueLaws H))) ∧
      (∀ i, ∀ s ∈ (![Icc 1 H, {1}] : Fin 2 → Set ℝ) i,
        ∀ t ∈ (![Icc 1 H, {1}] : Fin 2 → Set ℝ) i,
        t * interimAlloc (Measure.pi (cappedEqualRevenueLaws H)) p i s -
          interimPayment (Measure.pi (cappedEqualRevenueLaws H)) x i s ≤
        truthfulUtility (interimAlloc (Measure.pi (cappedEqualRevenueLaws H)) p i)
          (interimPayment (Measure.pi (cappedEqualRevenueLaws H)) x i) t) ∧
      (∀ i, ∀ t ∈ (![Icc 1 H, {1}] : Fin 2 → Set ℝ) i,
        0 ≤ truthfulUtility (interimAlloc (Measure.pi (cappedEqualRevenueLaws H)) p i)
          (interimPayment (Measure.pi (cappedEqualRevenueLaws H)) x i) t) ∧
      r = ∫ t, ∑ i, x t i ∂(Measure.pi (cappedEqualRevenueLaws H))} (2 - 1 / H) := by
  obtain ⟨hx, -, hIC, hIR⟩ := cappedEqualRevenueOffers_admissible hH
  have hS0 : ∀ i, ∀ t ∈ (![Icc 1 H, {1}] : Fin 2 → Set ℝ) i, t ∈ Icc (0 : ℝ) H := by
    intro i t ht
    fin_cases i
    · exact ⟨zero_le_one.trans ht.1, ht.2⟩
    · change t ∈ ({1} : Set ℝ) at ht
      rw [ht]; exact ⟨zero_le_one, hH⟩
  refine ⟨⟨_, _, measurable_cappedEqualRevenueOffers_alloc H,
    cappedEqualRevenueOffers_alloc_mem H, sum_cappedEqualRevenueOffers_alloc_le H, hx,
    fun i s hs t ht => hIC i H s (hS0 i s hs) t (hS0 i t ht),
    fun i t ht => hIR i t (hS0 i t ht).1, (cappedEqualRevenue_offerRevenue hH).symm⟩, ?_⟩
  rintro _ ⟨p, x, hpm, hp, hfeas, hx, hIC, hIR, rfl⟩
  exact integral_sum_payment_le_cappedEqualRevenue_carrier hH hpm hp hfeas hx hIC hIR

/-- **The optimum over the family.** The numbers `2 - 1 / H` for caps `H ≥ 1`, the optimal revenues
of `isGreatest_cappedEqualRevenue_revenue`, have least upper bound `2`, and no cap attains `2`.
Since the best anonymous price and the best anonymous reserve of each instance earn `1`
(`cappedEqualRevenue_exact_benchmarks`), these are also the ratios of the optimum to either
benchmark. This is a statement about this family only (course notes, Unit 9, Problem 9.5). -/
theorem isLUB_cappedEqualRevenue_optimum :
    IsLUB ((fun H : ℝ => 2 - 1 / H) '' Ici 1) 2 ∧
      (2 : ℝ) ∉ (fun H : ℝ => 2 - 1 / H) '' Ici 1 := by
  refine ⟨⟨?_, fun b hb => ?_⟩, ?_⟩
  · rintro _ ⟨H, hH, rfl⟩
    exact (cappedEqualRevenue_ratio_lt_two (lt_of_lt_of_le one_pos hH)).le
  · by_contra hlt
    push Not at hlt
    obtain ⟨H, hH1, hHgt⟩ := exists_cappedEqualRevenue_gt hlt
    exact absurd (hb ⟨H, hH1, rfl⟩) (not_le.2 hHgt)
  · rintro ⟨H, hH, h⟩
    exact (cappedEqualRevenue_ratio_lt_two (lt_of_lt_of_le one_pos hH)).ne h

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
