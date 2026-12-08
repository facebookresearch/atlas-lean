/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PersonalizedReserveFactorTwo
import MathlibExt.GameTheory.MechanismDesign.TriangularValueLaw
import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.TriangularInfLaw
import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.CappedEqualRevenue
import Mathlib.Tactic.FinCases

/-! # Clients for the factor-two monopoly-reserve guarantee

* **Triangular laws** `TRI(v, r)` have an atom of mass `r / (v + r)` at the top value `v`. The
  raw revenue curve `min (v q) (r (1 - q))` is maximized exactly at the atom's quantile
  `m = r / (v + r)`, its largest maximizer, and the monopoly reserve is the top value `v`: the
  atom straddles the monopoly quantile. For any independent triangular bidders, the eager auction
  with reserves equal to the top values earns at least half of every mechanism in the class.
* **Bounded supports**: the packaged theorem `exists_monopolyReserve_two_mul_of_bounded` applies
  to triangular laws, whose supports are bounded by their top values.
* **Kink at the maximizer**: for `TRI(1, 1)` the revenue curve is `min(q, 1 - q)`. The sign
  condition `rightSlope_nonneg_of_reserve_le` applies at every interior quantile other than the
  maximizer `1/2`, and at `1/2` itself the price reaches the reserve while the right slope is
  `-1`, so the exclusion of the maximizer cannot be dropped.
* **Flat maximum**: for the capped equal-revenue law with cap `2` (acceptance `1 / p` on
  `[1, 2]`, an atom of mass `1/2` at `2`), the revenue curve is `min(2q, 1)`. Every quantile in
  `[1/2, 1]` maximizes it; the largest maximizing quantile is `1`, whose price is `1`, while
  `2`, the price at the quantile `1/2`, is a higher monopoly price earning the same `1`. The
  factor-two theorem at the largest maximizing quantile uses the reserve `1`, not `2`.
* **Quantile domain**: the public statements use the existing `RevenueCurveLaw.quantileLaw`,
  which is by definition Lebesgue measure restricted to `(0, 1]`. It equals `unitUniform` on
  `[0, 1)` only as a measure (the sets differ). The probability instance is the one of
  `quantileLaw`; the bare restriction has none, and the removed `unitLaw` and its instance are
  gone.
-/

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw (rightSlope)
open MathlibExt.GameTheory.MechanismDesign.SingleParameter (interimAlloc interimPayment
  truthfulUtility IsIncentiveCompatibleOn)

namespace MathlibExtTest.GameTheory.MechanismDesign.PersonalizedReserveFactorTwo

/-- The atom quantile of a triangular law. -/
noncomputable def triQuantile (θ : TriParam) : ℝ := θ.r / (θ.v + θ.r)

theorem triQuantile_mem (θ : TriParam) : triQuantile θ ∈ Ioc (0 : ℝ) 1 := by
  have hv := θ.v_pos; have hr := θ.r_pos
  refine ⟨by unfold triQuantile; positivity, ?_⟩
  unfold triQuantile; rw [div_le_one (by linarith)]; linarith

theorem revenueCurve_triQuantile (θ : TriParam) :
    revenueCurve (triLaw θ) (triQuantile θ) = θ.v * triQuantile θ := by
  have hv := θ.v_pos; have hr := θ.r_pos
  rw [revenueCurve_triLaw θ (triQuantile_mem θ).1 (triQuantile_mem θ).2]
  apply min_eq_left
  unfold triQuantile
  rw [show θ.r * (1 - θ.r / (θ.v + θ.r)) = θ.v * (θ.r / (θ.v + θ.r)) by field_simp; ring]

theorem triLaw_max (θ : TriParam) : ∀ q ∈ Ioc (0 : ℝ) 1,
    revenueCurve (triLaw θ) q ≤ revenueCurve (triLaw θ) (triQuantile θ) := by
  intro q hq
  have hv := θ.v_pos; have hr := θ.r_pos
  rw [revenueCurve_triQuantile, revenueCurve_triLaw θ hq.1 hq.2]
  rcases le_total q (triQuantile θ) with h | h
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h hv.le)
  · refine (min_le_right _ _).trans ?_
    have : θ.r * (1 - triQuantile θ) = θ.v * triQuantile θ := by
      unfold triQuantile; field_simp; ring
    nlinarith

theorem triLaw_strict (θ : TriParam) : ∀ q ∈ Ioc (0 : ℝ) 1, triQuantile θ < q →
    revenueCurve (triLaw θ) q < revenueCurve (triLaw θ) (triQuantile θ) := by
  intro q hq hlt
  have hv := θ.v_pos; have hr := θ.r_pos
  rw [revenueCurve_triQuantile, revenueCurve_triLaw θ hq.1 hq.2]
  have : θ.r * (1 - triQuantile θ) = θ.v * triQuantile θ := by
    unfold triQuantile; field_simp; ring
  exact (min_le_right _ _).trans_lt (by nlinarith)

/-- The monopoly reserve of a triangular law is its top value. -/
theorem quantilePrice_triQuantile (θ : TriParam) :
    quantilePrice (triLaw θ) (triQuantile θ) = θ.v := by
  have h := revenueCurve_triQuantile θ
  rw [revenueCurve, mul_comm] at h
  exact mul_right_cancel₀ (triQuantile_mem θ).1.ne' h

/-- **Triangular client.** For any three independent triangular bidders (each with a top atom),
the eager auction with reserves equal to the top values earns at least half of the expected
revenue of every mechanism in the general class. -/
example (θ : Fin 3 → TriParam) {p x : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hpm : ∀ i, Measurable fun t => p t i) (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1)
    (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi fun j => triLaw (θ j)))
    (hIC : ∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi fun j => triLaw (θ j)) p i)
      (interimPayment (Measure.pi fun j => triLaw (θ j)) x i) 0 b)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi fun j => triLaw (θ j)) p i)
      (interimPayment (Measure.pi fun j => triLaw (θ j)) x i) 0) :
    ∫ t, ∑ i, x t i ∂(Measure.pi fun j => triLaw (θ j)) ≤
      2 * eagerReserveRevenue (Measure.pi fun j => triLaw (θ j)) (fun i => (θ i).v) := by
  have h := integral_sum_payment_le_two_mul_eagerReserve (fun j => triLaw (θ j))
    (fun j => triLaw_Iio_zero _) (fun j => isRegular_triLaw _) hpm hp hfeas hx
    (m := fun i => triQuantile (θ i)) (fun i => triQuantile_mem _) (fun i => triLaw_max _)
    (fun i => triLaw_strict _) hIC hIR
  simpa only [quantilePrice_triQuantile] using h

/-- The eager auction itself is in the class, so the guarantee compares it with any other eager
auction, e.g. the Vickrey auction without reserves. -/
example (θ : Fin 3 → TriParam) :
    eagerReserveRevenue (Measure.pi fun j => triLaw (θ j)) 0 ≤
      2 * eagerReserveRevenue (Measure.pi fun j => triLaw (θ j)) (fun i => (θ i).v) := by
  have h := integral_sum_payment_le_two_mul_eagerReserve (fun j => triLaw (θ j))
    (fun j => triLaw_Iio_zero _) (fun j => isRegular_triLaw _)
    (measurable_eagerReserve_alloc 0) eagerReserve_alloc_mem_Icc sum_eagerReserve_alloc_le_one
    (integrable_eagerReserve_pay_of_isRegular _ (fun j => triLaw_Iio_zero _)
      (fun j => isRegular_triLaw _) le_rfl)
    (m := fun i => triQuantile (θ i)) (fun i => triQuantile_mem _) (fun i => triLaw_max _)
    (fun i => triLaw_strict _)
    (fun i b => eagerReserve_isIncentiveCompatibleOn _ le_rfl i 0 b)
    (fun i => eagerReserve_truthfulUtility_nonneg _ le_rfl i 0)
  simp only [quantilePrice_triQuantile] at h
  exact h

/-- **Packaged bounded-support theorem.** Triangular laws have bounded support, so monopoly
reserves (genuine monopoly prices) with the factor-two guarantee exist without computing them. -/
example (θ : Fin 3 → TriParam) : ∃ r : Fin 3 → ℝ, 0 ≤ r ∧
    ∀ i p, p * acceptProb (triLaw (θ i)) p ≤ r i * acceptProb (triLaw (θ i)) (r i) := by
  obtain ⟨r, h1, h2, -⟩ := exists_monopolyReserve_two_mul_of_bounded (fun j => triLaw (θ j))
    (fun j => triLaw_Iio_zero _) (fun j => isRegular_triLaw _)
    (fun i => ⟨(θ i).v, fun p hp => by rw [acceptProb_triLaw, ite_eq_left hp]⟩)
  exact ⟨r, h1, h2⟩

/-! ### Economic and carrier readings -/

/-- **Economic reading.** For triangular bidders, a mechanism whose payment slices are integrable
at every legal report earns at most twice the monopoly-reserve eager auction. -/
example (θ : Fin 3 → TriParam) {p x : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hpm : ∀ i, Measurable fun t => p t i) (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1)
    (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi fun j => triLaw (θ j)))
    (hslices : HasIntegrableReportSlices (Measure.pi fun j => triLaw (θ j)) x (fun _ => Ici 0))
    (hIC : ∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi fun j => triLaw (θ j)) p i)
      (interimPayment (Measure.pi fun j => triLaw (θ j)) x i) 0 b)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi fun j => triLaw (θ j)) p i)
      (interimPayment (Measure.pi fun j => triLaw (θ j)) x i) 0) :
    ∫ t, ∑ i, x t i ∂(Measure.pi fun j => triLaw (θ j)) ≤
      2 * eagerReserveRevenue (Measure.pi fun j => triLaw (θ j)) (fun i => (θ i).v) := by
  have h := integral_sum_payment_le_two_mul_eagerReserve_of_slices (fun j => triLaw (θ j))
    (fun j => triLaw_Iio_zero _) (fun j => isRegular_triLaw _) hpm hp hfeas hx
    (m := fun i => triQuantile (θ i)) (fun i => triQuantile_mem _) (fun i => triLaw_max _)
    (fun i => triLaw_strict _) hslices hIC hIR
  simp only [quantilePrice_triQuantile] at h
  exact h

/-- The support `[0, v]` of a triangular law is a carrier. -/
theorem triLaw_compl_Icc (θ : TriParam) : triLaw θ (Icc 0 θ.v)ᶜ = 0 := by
  have hc : (Icc 0 θ.v)ᶜ = Iio 0 ∪ Ioi θ.v := by
    ext x; simp only [mem_compl_iff, mem_Icc, not_and_or, not_le, mem_union, mem_Iio, mem_Ioi]
  rw [hc]
  refine measure_union_null (triLaw_Iio_zero θ) ?_
  have h := acceptProb_triLaw θ (θ.v + 1)
  rw [ite_eq_left (by linarith [θ.v_pos])] at h
  have hle : triLaw θ (Ioi θ.v) ≤ triLaw θ (Ici θ.v) := measure_mono Ioi_subset_Ici_self
  have h2 : (triLaw θ).real (Ioi θ.v) = 0 := by
    have hlim : (triLaw θ).real (Ioi θ.v) = 0 := by
      by_contra hne
      have hpos : 0 < (triLaw θ).real (Ioi θ.v) := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
      have hU : Ioi θ.v = ⋃ k : ℕ, Ici (θ.v + 1 / ((k : ℝ) + 1)) := by
        ext z
        simp only [mem_Ioi, mem_iUnion, mem_Ici]
        constructor
        · intro hz
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
          exact ⟨k, by linarith⟩
        · rintro ⟨k, hk⟩
          have : 0 < 1 / ((k : ℝ) + 1) := by positivity
          linarith
      have hzero : ∀ k : ℕ, triLaw θ (Ici (θ.v + 1 / ((k : ℝ) + 1))) = 0 := by
        intro k
        have hk := acceptProb_triLaw θ (θ.v + 1 / ((k : ℝ) + 1))
        rw [ite_eq_left (by have : 0 < 1 / ((k : ℝ) + 1) := by positivity
                            linarith)] at hk
        unfold acceptProb at hk
        rw [measureReal_eq_zero_iff] at hk
        exact hk
      have : triLaw θ (Ioi θ.v) = 0 := by
        rw [hU]; exact measure_iUnion_null hzero
      rw [measureReal_def, this] at hpos
      simp at hpos
    exact hlim
  rw [measureReal_eq_zero_iff] at h2
  exact h2

/-- **Carrier reading.** Truthfulness and participation are required only on the supports
`[0, vᵢ]`, not on all of `[0, ∞)`. -/
example (θ : Fin 3 → TriParam) {p x : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hpm : ∀ i, Measurable fun t => p t i) (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1)
    (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi fun j => triLaw (θ j)))
    (hIC : ∀ i, ∀ s ∈ Icc 0 (θ i).v, ∀ t ∈ Icc 0 (θ i).v,
      t * interimAlloc (Measure.pi fun j => triLaw (θ j)) p i s -
        interimPayment (Measure.pi fun j => triLaw (θ j)) x i s ≤
      truthfulUtility (interimAlloc (Measure.pi fun j => triLaw (θ j)) p i)
        (interimPayment (Measure.pi fun j => triLaw (θ j)) x i) t)
    (hIR : ∀ i, ∀ t ∈ Icc 0 (θ i).v, 0 ≤ truthfulUtility
      (interimAlloc (Measure.pi fun j => triLaw (θ j)) p i)
      (interimPayment (Measure.pi fun j => triLaw (θ j)) x i) t) :
    ∫ t, ∑ i, x t i ∂(Measure.pi fun j => triLaw (θ j)) ≤
      2 * eagerReserveRevenue (Measure.pi fun j => triLaw (θ j)) (fun i => (θ i).v) := by
  have h := integral_sum_payment_le_two_mul_eagerReserve_carrier (fun j => triLaw (θ j))
    (fun j => triLaw_Iio_zero _) (fun j => isRegular_triLaw _) hpm hp hfeas hx
    (m := fun i => triQuantile (θ i)) (fun i => triQuantile_mem _) (fun i => triLaw_max _)
    (fun i => triLaw_strict _) (S := fun i => Icc 0 (θ i).v) (fun i => triLaw_compl_Icc _)
    hIC hIR
  simp only [quantilePrice_triQuantile] at h
  exact h

/-! ### Kink at the maximizer: the exclusion `u ≠ m` is needed -/

private def θ11 : TriParam := ⟨1, 1, one_pos, one_pos⟩

private theorem triQuantile_θ11 : triQuantile θ11 = 1 / 2 := by
  norm_num [triQuantile, θ11]

private theorem revenueCurve_θ11 {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    revenueCurve (triLaw θ11) q = min q (1 - q) := by
  rw [revenueCurve_triLaw θ11 hq0 hq1]; simp [θ11]

/-- At the maximizer `1/2` of `min(q, 1 - q)` the right slope is `-1`. -/
private theorem rightSlope_θ11_half : rightSlope (revenueCurve (triLaw θ11)) (1 / 2) = -1 := by
  unfold rightSlope
  have hderiv : HasDerivWithinAt (fun x : ℝ => 1 - x) (-1) (Ioi (1 / 2)) (1 / 2) := by
    simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_sub (1 : ℝ)).hasDerivWithinAt
  have heq : revenueCurve (triLaw θ11) =ᶠ[nhdsWithin (1 / 2) (Ioi (1 / 2))] fun x => 1 - x := by
    filter_upwards [Ioo_mem_nhdsGT (show (1 / 2 : ℝ) < 1 by norm_num)] with x hx
    rw [revenueCurve_θ11 (by linarith [hx.1]) hx.2.le, min_eq_right (by linarith [hx.1])]
  have hpt : revenueCurve (triLaw θ11) (1 / 2) = 1 - 1 / 2 := by
    rw [revenueCurve_θ11 (by norm_num) (by norm_num)]; norm_num
  exact (hderiv.congr_of_eventuallyEq heq hpt).derivWithin (uniqueDiffWithinAt_Ioi _)

/-- **Positive client.** For `TRI(1, 1)`, at every interior quantile other than the largest
maximizer `1/2` whose price reaches the reserve, the right slope is nonnegative. -/
example {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hum : u ≠ 1 / 2)
    (hr : quantilePrice (triLaw θ11) (1 / 2) ≤ quantilePrice (triLaw θ11) u) :
    0 ≤ rightSlope (revenueCurve (triLaw θ11)) u := by
  rw [← triQuantile_θ11] at hum hr
  exact rightSlope_nonneg_of_reserve_le (triLaw_Iio_zero _) (isRegular_triLaw _)
    (triQuantile_mem _) (triLaw_max _) (triLaw_strict _) hu hum hr

/-- **Boundary.** Without `u ≠ m` the sign condition is false: at `u = m = 1/2` the price equals
the reserve `1`, but the right slope is `-1`. -/
example : ¬ ∀ u ∈ Ioo (0 : ℝ) 1,
    quantilePrice (triLaw θ11) (1 / 2) ≤ quantilePrice (triLaw θ11) u →
      0 ≤ rightSlope (revenueCurve (triLaw θ11)) u := by
  intro h
  have := h (1 / 2) ⟨by norm_num, by norm_num⟩ le_rfl
  rw [rightSlope_θ11_half] at this
  norm_num at this

/-- The reserve at the maximizer is the top value `1`. -/
example : quantilePrice (triLaw θ11) (1 / 2) = 1 := by
  rw [← triQuantile_θ11, quantilePrice_triQuantile]; rfl

/-! ### Flat maximum: largest maximizing quantile versus largest monopoly price -/

/-- Acceptance probabilities of the capped equal-revenue law with cap `2`. -/
private theorem ceq_accept (p : ℝ) : acceptProb (cappedEqualRevenueLaw 2) p =
    if p ≤ 1 then 1 else if p ≤ 2 then 1 / p else 0 := by
  rw [acceptProb, ← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]
  split_ifs with h1 h2
  · rw [cappedEqualRevenueLaw_real_Iio_of_le_one (by norm_num) h1]; ring
  · rw [cappedEqualRevenueLaw_real_Iio_of_mem (le_of_lt (not_le.mp h1)) h2]; ring
  · rw [cappedEqualRevenueLaw_real_Iio_of_lt (not_le.mp h2)]; ring

private theorem ceq_Iio_zero : cappedEqualRevenueLaw 2 (Iio 0) = 0 := by
  have h := cappedEqualRevenueLaw_real_Iio_of_le_one (H := 2) (p := 0) (by norm_num) (by norm_num)
  rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)] at h

/-- Every posted price earns at most `1`: `p` for `p ≤ 1`, exactly `1` on `[1, 2]`, `0` above. -/
private theorem ceq_posted_le (p : ℝ) : p * acceptProb (cappedEqualRevenueLaw 2) p ≤ 1 := by
  rw [ceq_accept]
  split_ifs with h1 h2
  · linarith
  · exact (mul_one_div_cancel (by linarith [not_le.mp h1] : (0 : ℝ) < p).ne').le
  · simp

private theorem ceq_price_one : quantilePrice (cappedEqualRevenueLaw 2) 1 = 1 := by
  refine quantilePrice_eq_of_setOf_eq_Iic ?_
  ext p
  simp only [Set.mem_ofPred_eq, mem_Iic]
  change 1 ≤ acceptProb _ p ↔ p ≤ 1
  rw [ceq_accept]
  split_ifs with h1 h2
  · exact ⟨fun _ => h1, fun _ => le_rfl⟩
  · refine ⟨fun h => ?_, fun h => absurd h h1⟩
    rw [le_div_iff₀ (by linarith [not_le.mp h1])] at h
    linarith
  · exact ⟨fun h => by norm_num at h, fun h => absurd h h1⟩

private theorem ceq_price_half : quantilePrice (cappedEqualRevenueLaw 2) (1 / 2) = 2 := by
  refine quantilePrice_eq_of_setOf_eq_Iic ?_
  ext p
  simp only [Set.mem_ofPred_eq, mem_Iic]
  change 1 / 2 ≤ acceptProb _ p ↔ p ≤ 2
  rw [ceq_accept]
  split_ifs with h1 h2
  · exact ⟨fun _ => by linarith, fun _ => by norm_num⟩
  · exact ⟨fun _ => h2, fun _ => one_div_le_one_div_of_le (by linarith [not_le.mp h1]) h2⟩
  · exact ⟨fun h => by norm_num at h, fun h => absurd h h2⟩

private theorem ceq_curve_one : revenueCurve (cappedEqualRevenueLaw 2) 1 = 1 := by
  rw [revenueCurve, ceq_price_one, one_mul]

private theorem ceq_max : ∀ q ∈ Ioc (0 : ℝ) 1,
    revenueCurve (cappedEqualRevenueLaw 2) q ≤ revenueCurve (cappedEqualRevenueLaw 2) 1 := by
  intro q hq
  rw [ceq_curve_one, revenueCurve]
  have h0 := quantilePrice_nonneg ceq_Iio_zero hq.1 hq.2
  have hle := le_acceptProb_quantilePrice ceq_Iio_zero hq.2
  calc q * quantilePrice (cappedEqualRevenueLaw 2) q
      ≤ acceptProb (cappedEqualRevenueLaw 2) (quantilePrice (cappedEqualRevenueLaw 2) q) *
          quantilePrice (cappedEqualRevenueLaw 2) q := mul_le_mul_of_nonneg_right hle h0
    _ = quantilePrice (cappedEqualRevenueLaw 2) q *
          acceptProb (cappedEqualRevenueLaw 2) (quantilePrice (cappedEqualRevenueLaw 2) q) :=
        mul_comm _ _
    _ ≤ 1 := ceq_posted_le _

/-- **The largest maximizing quantile is `1`, and its price is `1`.** The quantile `1` maximizes
the revenue curve on `(0, 1]`, no larger quantile exists in `(0, 1]`, the maximum is flat (the
quantile `1/2` earns the same `1`), and the price at the quantile `1` is `1`. -/
example : 1 ∈ Ioc (0 : ℝ) 1 ∧
    (∀ q ∈ Ioc (0 : ℝ) 1,
      revenueCurve (cappedEqualRevenueLaw 2) q ≤ revenueCurve (cappedEqualRevenueLaw 2) 1) ∧
    (∀ q ∈ Ioc (0 : ℝ) 1, 1 < q →
      revenueCurve (cappedEqualRevenueLaw 2) q < revenueCurve (cappedEqualRevenueLaw 2) 1) ∧
    revenueCurve (cappedEqualRevenueLaw 2) (1 / 2) = revenueCurve (cappedEqualRevenueLaw 2) 1 ∧
    quantilePrice (cappedEqualRevenueLaw 2) 1 = 1 := by
  refine ⟨⟨one_pos, le_rfl⟩, ceq_max, fun q hq h => absurd hq.2 (not_le.mpr h), ?_, ceq_price_one⟩
  rw [ceq_curve_one, revenueCurve, ceq_price_half]; norm_num

/-- **`2` is a higher monopoly price earning the same `1`.** Price `1` sells with probability `1`;
price `2`, the atom, sells with probability `1/2`, the atom's mass; each earns `1`, which bounds
every posted price, and every price above `2` earns `0`. So `2` is the largest monopoly price,
while the price at the largest maximizing quantile is `1`. -/
example : 1 * acceptProb (cappedEqualRevenueLaw 2) 1 = 1 ∧
    2 * acceptProb (cappedEqualRevenueLaw 2) 2 = 1 ∧
    acceptProb (cappedEqualRevenueLaw 2) 2 = (cappedEqualRevenueLaw 2).real {2} ∧
    (∀ p, p * acceptProb (cappedEqualRevenueLaw 2) p ≤ 1) ∧
    (∀ p, 2 < p → p * acceptProb (cappedEqualRevenueLaw 2) p = 0) ∧
    quantilePrice (cappedEqualRevenueLaw 2) 1 < 2 := by
  refine ⟨by rw [ceq_accept]; norm_num, by rw [ceq_accept]; norm_num, ?_, ceq_posted_le,
    fun p hp => by simp [ceq_accept, show ¬ p ≤ 1 by linarith, show ¬ p ≤ 2 by linarith], ?_⟩
  · rw [ceq_accept, cappedEqualRevenueLaw_real_singleton (by norm_num)]; norm_num
  · rw [ceq_price_one]; norm_num

/-- The library's monopoly-price bound at the largest maximizing quantile gives the same bound
`1` on every posted price. -/
example (p : ℝ) : p * acceptProb (cappedEqualRevenueLaw 2) p ≤ 1 := by
  have h := mul_acceptProb_le_quantilePrice_max ceq_Iio_zero ⟨one_pos, le_rfl⟩ ceq_max p
  have h1 : acceptProb (cappedEqualRevenueLaw 2) 1 = 1 := by rw [ceq_accept]; norm_num
  rwa [ceq_price_one, h1, mul_one] at h

/-- **The factor-two theorem uses the price at the largest maximizing quantile.** For one bidder
with this law, every mechanism of the standard reading earns at most twice the eager auction
with reserve `1`, not the largest monopoly price `2`. -/
example {p x : (Fin 1 → ℝ) → Fin 1 → ℝ}
    (hpm : ∀ i, Measurable fun t => p t i) (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1)
    (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi fun _ : Fin 1 => cappedEqualRevenueLaw 2))
    (hIC : ∀ i b, IsIncentiveCompatibleOn
      (interimAlloc (Measure.pi fun _ : Fin 1 => cappedEqualRevenueLaw 2) p i)
      (interimPayment (Measure.pi fun _ : Fin 1 => cappedEqualRevenueLaw 2) x i) 0 b)
    (hIR : ∀ i, 0 ≤ truthfulUtility
      (interimAlloc (Measure.pi fun _ : Fin 1 => cappedEqualRevenueLaw 2) p i)
      (interimPayment (Measure.pi fun _ : Fin 1 => cappedEqualRevenueLaw 2) x i) 0) :
    ∫ t, ∑ i, x t i ∂(Measure.pi fun _ : Fin 1 => cappedEqualRevenueLaw 2) ≤
      2 * eagerReserveRevenue (Measure.pi fun _ : Fin 1 => cappedEqualRevenueLaw 2)
        (fun _ => 1) := by
  have h := integral_sum_payment_le_two_mul_eagerReserve
    (fun _ : Fin 1 => cappedEqualRevenueLaw 2) (fun _ => ceq_Iio_zero)
    (fun _ => isRegular_cappedEqualRevenueLaw (by norm_num)) hpm hp hfeas hx
    (m := fun _ => 1) (fun _ => ⟨one_pos, le_rfl⟩) (fun _ => ceq_max)
    (fun _ q hq h => absurd hq.2 (not_le.mpr h)) hIC hIR
  simpa only [ceq_price_one] using h

/-- **The cap-2 reserves, separately.** The factor-two reserve vector at the largest maximizing
quantile `1` is `fun _ => 1`; it is not the vector `fun _ => 2` of the largest monopoly price,
which is the price at the smaller maximizing quantile `1/2`. -/
example : (fun _ : Fin 1 => quantilePrice (cappedEqualRevenueLaw 2) 1) = (fun _ => 1) ∧
    (fun _ : Fin 1 => quantilePrice (cappedEqualRevenueLaw 2) 1) ≠ (fun _ => 2) ∧
    quantilePrice (cappedEqualRevenueLaw 2) (1 / 2) = 2 := by
  refine ⟨funext fun _ => ceq_price_one, fun h => ?_, ceq_price_half⟩
  have := congrFun h 0
  rw [ceq_price_one] at this
  norm_num at this

/-! ### Quantile domain -/

/-- `quantileLaw` is, by definition, Lebesgue measure restricted to `(0, 1]`. -/
example : RevenueCurveLaw.quantileLaw = volume.restrict (Ioc (0 : ℝ) 1) := rfl

/-- `quantileLaw` equals `unitUniform`, Lebesgue measure on `[0, 1)`, as a measure: the sets
differ only by the null endpoints. -/
example : RevenueCurveLaw.quantileLaw = unitUniform :=
  Measure.restrict_congr_set Ico_ae_eq_Ioc.symm

/-- The two domains are different sets, so that equality is one of measures, not of sets. -/
example : Ioc (0 : ℝ) 1 ≠ Ico 0 1 := fun h => by
  have : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  rw [← h] at this
  exact lt_irrefl _ this.1

/-- The probability instance is the existing one of `quantileLaw`. -/
example : IsProbabilityMeasure RevenueCurveLaw.quantileLaw := inferInstance

/-- No global instance on the bare restriction is introduced. -/
example : True := by
  fail_if_success have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := inferInstance
  trivial

/-- No public `unitLaw` declaration or its instance remains. -/
example : True := by
  fail_if_success have := @PersonalizedReserve.unitLaw
  fail_if_success have := @PersonalizedReserve.instIsProbabilityMeasureRealUnitLaw
  trivial

/-! ### Axiom guards -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.integral_sum_payment_le_two_mul_eagerReserve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.integral_sum_payment_le_two_mul_eagerReserve

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.integral_sum_payment_le_two_mul_eagerReserve_of_slices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.integral_sum_payment_le_two_mul_eagerReserve_of_slices

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.integral_sum_payment_le_two_mul_eagerReserve_carrier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.integral_sum_payment_le_two_mul_eagerReserve_carrier

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.integral_sum_payment_le_two_mul_eagerReserve_carrier_of_slices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.integral_sum_payment_le_two_mul_eagerReserve_carrier_of_slices

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.exists_monopolyReserve_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.exists_monopolyReserve_two_mul

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.exists_monopolyReserve_two_mul_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.exists_monopolyReserve_two_mul_of_bounded

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.exists_largest_maximizer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.exists_largest_maximizer

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.rightSlope_nonneg_of_reserve_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.rightSlope_nonneg_of_reserve_le

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.integral_payment_le_virtualRevenue_carrier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.integral_payment_le_virtualRevenue_carrier

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.reserve_le_of_rightSlope_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.reserve_le_of_rightSlope_pos

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.integral_weight_mul_interim_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.integral_weight_mul_interim_eq

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.exists_reserve_two_mul_add_carrier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.exists_reserve_two_mul_add_carrier

end MathlibExtTest.GameTheory.MechanismDesign.PersonalizedReserveFactorTwo
