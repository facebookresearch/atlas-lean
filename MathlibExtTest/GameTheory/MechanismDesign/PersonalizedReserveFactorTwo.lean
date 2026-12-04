/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PersonalizedReserveFactorTwo
import MathlibExt.GameTheory.MechanismDesign.TriangularValueLaw
import Mathlib.Tactic.FinCases

/-! # Clients for the factor-two monopoly-reserve guarantee

* **Triangular laws** `TRI(v, r)` have an atom of mass `r / (v + r)` at the top value `v`. The
  raw revenue curve `min (v q) (r (1 - q))` is maximized exactly at the atom's quantile
  `m = r / (v + r)`, its largest maximizer, and the monopoly reserve is the top value `v`: the
  atom straddles the monopoly quantile. For any independent triangular bidders, the eager auction
  with reserves equal to the top values earns at least half of every mechanism in the class.
* **Bounded supports**: the packaged theorem `exists_monopolyReserve_two_mul_of_bounded` applies
  to triangular laws, whose supports are bounded by their top values.
-/

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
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

end MathlibExtTest.GameTheory.MechanismDesign.PersonalizedReserveFactorTwo
