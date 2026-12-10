/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundSupport
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Measure.Support
import MathlibExtTest.GameTheory.MechanismDesign.ThresholdChordPricing

/-! # A support-only mechanism under the `4 · AP` bound

Both bidders have the point mass at `3`, a regular law. Bidder `0` is offered the item when its
report is at least `3`, at price `2`; bidder `1` gets nothing. Among the support reports and
types `{3}` this is incentive compatible and individually rational, but it is not incentive
compatible on `[0, 3]`: type `5 / 2` gains `1 / 2` by reporting `3`. So the global theorem
`integral_sum_payment_le_four_mul_of_anonymous_le_of_isRegular` does not apply, while the support
version does. Payment slices are integrable at the support reports, so the interim rules used are
genuine expectations. The mechanism earns `2`; every common price `r ≥ 0` earns at most `3`.

Zero benchmark: for one bidder with the point mass at `0` and `S = {0}`, every common price
`r ≥ 0` earns `0`, so the benchmark is `0` and the theorem bounds the revenue of every admissible
mechanism by `0`. Negative control: the mechanism that allocates nothing and charges `1` at every
report is incentive compatible on `S` but not individually rational there (utility `-1`), and
earns `1 > 4 · 0`, so individual rationality on the carrier cannot be dropped.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundSupport

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

private theorem acceptProb_dirac (a p : ℝ) :
    acceptProb (Measure.dirac a) p = if p ≤ a then 1 else 0 := by
  unfold acceptProb
  rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
  by_cases h : p ≤ a <;> simp [Set.indicator, h]

private theorem quantilePrice_dirac (a : ℝ) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    quantilePrice (Measure.dirac a) q = a := by
  have hset : {v | q ≤ acceptProb (Measure.dirac a) v} = Iic a := by
    ext v
    simp only [mem_ofPred_eq, mem_Iic, acceptProb_dirac]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => hq.2⟩
    · exact ⟨fun h' => absurd h' (not_le.2 hq.1), fun h' => absurd h' h⟩
  rw [quantilePrice, hset, csSup_Iic]

private theorem isRegular_dirac (a : ℝ) : IsRegular (Measure.dirac a) := by
  refine ⟨convex_Ioc 0 1, fun x hx y hy u w hu hw huw => ?_⟩
  have hm : u * x + w * y ∈ Ioc (0 : ℝ) 1 := by
    simpa only [smul_eq_mul] using (convex_Ioc (0 : ℝ) 1) hx hy hu hw huw
  simp only [revenueCurve, smul_eq_mul, quantilePrice_dirac a hx, quantilePrice_dirac a hy,
    quantilePrice_dirac a hm]
  apply le_of_eq
  ring

private noncomputable abbrev ν : Fin 2 → Measure ℝ := fun _ => Measure.dirac 3

private noncomputable abbrev μ : Measure (Fin 2 → ℝ) := Measure.pi ν

private noncomputable def alloc (t : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then (if 3 ≤ t 0 then 1 else 0) else 0

private noncomputable def pay (t : Fin 2 → ℝ) (i : Fin 2) : ℝ := 2 * alloc t i

private abbrev S : Fin 2 → Set ℝ := fun _ => {3}

private theorem hpm : ∀ i, Measurable fun t => alloc t i := fun i => by
  unfold alloc
  split_ifs
  · exact Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply 0))
      measurable_const measurable_const
  · exact measurable_const

private theorem hp : ∀ t i, alloc t i ∈ Icc (0 : ℝ) 1 := fun t i => by
  unfold alloc; split_ifs <;> norm_num

private theorem hfeas : ∀ t, ∑ i, alloc t i ≤ 1 := fun t => by
  simp only [Fin.sum_univ_two, alloc]
  split_ifs <;> simp_all

private theorem hpay_bound : ∀ t i, |pay t i| ≤ 2 := fun t i => by
  unfold pay alloc; split_ifs <;> norm_num

private theorem hpay_meas : ∀ i, Measurable fun t => pay t i := fun i => (hpm i).const_mul 2

private theorem hx : ∀ i, Integrable (fun t => pay t i) μ := fun i =>
  Integrable.of_bound (hpay_meas i).aestronglyMeasurable 2
    (ae_of_all _ fun t => (Real.norm_eq_abs _).trans_le (hpay_bound t i))

private theorem interimAlloc_eq (i : Fin 2) (s : ℝ) :
    interimAlloc μ alloc i s = if i = 0 then (if 3 ≤ s then 1 else 0) else 0 := by
  unfold interimAlloc alloc
  by_cases hi : i = 0
  · subst hi; simp
  · simp [hi]

private theorem interimPayment_eq (i : Fin 2) (s : ℝ) :
    interimPayment μ pay i s = 2 * interimAlloc μ alloc i s := by
  unfold interimPayment interimAlloc pay
  exact integral_const_mul _ _

-- Not incentive compatible on `[0, 3]`: type `5 / 2` gains by reporting `3`.
example : ¬ IsIncentiveCompatibleOn (interimAlloc μ alloc 0) (interimPayment μ pay 0) 0 3 := by
  intro h
  have := h 3 ⟨by norm_num, le_rfl⟩ (5 / 2) ⟨by norm_num, by norm_num⟩
  simp only [truthfulUtility, interimPayment_eq, interimAlloc_eq] at this
  norm_num at this

-- So the hypothesis of the global theorem fails.
example : ¬ ∀ i b, IsIncentiveCompatibleOn (interimAlloc μ alloc i) (interimPayment μ pay i) 0 b :=
  fun h => by
    have := h 0 3 3 ⟨by norm_num, le_rfl⟩ (5 / 2) ⟨by norm_num, by norm_num⟩
    simp only [truthfulUtility, interimPayment_eq, interimAlloc_eq] at this
    norm_num at this

private theorem hIC : ∀ i, ∀ s ∈ S i, ∀ t ∈ S i, t * interimAlloc μ alloc i s -
    interimPayment μ pay i s ≤ truthfulUtility (interimAlloc μ alloc i) (interimPayment μ pay i) t := by
  rintro i s rfl t rfl
  exact le_rfl

private theorem hIR : ∀ i, ∀ t ∈ S i,
    0 ≤ truthfulUtility (interimAlloc μ alloc i) (interimPayment μ pay i) t := by
  rintro i t rfl
  simp only [truthfulUtility, interimPayment_eq, interimAlloc_eq]
  split_ifs <;> norm_num

private theorem hS : ∀ i, ν i (S i)ᶜ = 0 := fun _ => by simp

private theorem h0 : ∀ i, ν i (Iio 0) = 0 := fun _ => by
  rw [Measure.dirac_apply' _ measurableSet_Iio]
  simp

private theorem hslice : HasIntegrableReportSlices μ pay S :=
  hasIntegrableReportSlices_of_bounded hpay_meas hpay_bound S

private theorem hA : ∀ r, 0 ≤ r → ∫ v, anonymousReceipt r v ∂μ ≤ 3 := fun r hr => by
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_two]
  simp only [ν, measureReal_def, Measure.dirac_apply' _ measurableSet_Iio, Set.indicator,
    mem_Iio]
  split_ifs with h <;> norm_num
  linarith

-- The support-only `4 · AP` bound, with genuine expectations at the support reports.
example : ∫ t, ∑ i, pay t i ∂μ ≤ 4 * 3 :=
  integral_sum_payment_le_four_mul_of_anonymous_le_of_isRegular_support_of_slices ν h0
    (fun _ => isRegular_dirac 3) hS hpm hp hfeas hx hslice hIC hIR hA

example : ∫ t, ∑ i, pay t i ∂μ ≤
    4 * sSup ((fun r => ∫ v, anonymousReceipt r v ∂μ) '' Ici 0) :=
  integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_law_support ν h0
    (fun _ => isRegular_dirac 3) hS hpm hp hfeas hx hIC hIR

-- Only the support report enters the revenue: bidder `0` pays its interim payment at `3`.
example : ∫ t, pay t 0 ∂μ = ∫ s in S 0, interimPayment μ pay 0 s ∂(ν 0) :=
  integral_payment_eq_setIntegral_interimPayment ν 0 (hS 0) (hx 0)

example : ∫ t, pay t 0 ∂μ = 2 := by
  rw [integral_payment_eq_setIntegral_interimPayment ν 0 (hS 0) (hx 0)]
  simp [interimPayment_eq, interimAlloc_eq]

/-! ### Zero benchmark: one bidder with the point mass at `0` -/

private noncomputable abbrev ν₀ : Fin 1 → Measure ℝ := fun _ => Measure.dirac 0

private theorem h0₀ : ∀ i, ν₀ i (Iio 0) = 0 := fun _ => by
  rw [Measure.dirac_apply' _ measurableSet_Iio]
  simp

private theorem hS₀ : ∀ i, ν₀ i ({0} : Set ℝ)ᶜ = 0 := fun _ => by simp

private theorem receipt₀ (r : ℝ) (hr : 0 ≤ r) :
    ∫ v, anonymousReceipt r v ∂Measure.pi ν₀ = 0 := by
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_one]
  simp only [ν₀, measureReal_def, Measure.dirac_apply' _ measurableSet_Iio, Set.indicator,
    mem_Iio]
  rcases hr.lt_or_eq with h | h
  · simp [h]
  · simp [← h]

-- Every common price `r ≥ 0` earns `0`: the anonymous-pricing benchmark is `0`.
example : sSup ((fun r => ∫ v, anonymousReceipt r v ∂Measure.pi ν₀) '' Ici 0) = 0 := by
  have : (fun r => ∫ v, anonymousReceipt r v ∂Measure.pi ν₀) '' Ici 0 = {0} := by
    ext y
    simp only [mem_image, mem_Ici, mem_singleton_iff]
    exact ⟨fun ⟨r, hr, hy⟩ => hy ▸ receipt₀ r hr, fun hy => ⟨0, le_rfl, hy ▸ receipt₀ 0 le_rfl⟩⟩
  rw [this, csSup_singleton]

-- Positive: every admissible mechanism earns at most `0`.
example {p x : (Fin 1 → ℝ) → Fin 1 → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν₀))
    (hIC : ∀ i, ∀ s ∈ ({0} : Set ℝ), ∀ t ∈ ({0} : Set ℝ),
      t * interimAlloc (Measure.pi ν₀) p i s - interimPayment (Measure.pi ν₀) x i s ≤
        truthfulUtility (interimAlloc (Measure.pi ν₀) p i) (interimPayment (Measure.pi ν₀) x i) t)
    (hIR : ∀ i, ∀ t ∈ ({0} : Set ℝ), 0 ≤
      truthfulUtility (interimAlloc (Measure.pi ν₀) p i) (interimPayment (Measure.pi ν₀) x i) t) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν₀) ≤ 0 := by
  have := integral_sum_payment_le_four_mul_of_anonymous_le_of_isRegular_support ν₀ h0₀
    (fun _ => isRegular_dirac 0) (S := fun _ => {0}) hS₀ hpm hp hfeas hx hIC hIR
    (A := 0) (fun r hr => (receipt₀ r hr).le)
  simpa using this

-- Negative control: allocating nothing and charging `1` at every report is incentive compatible
-- on `{0}` but not individually rational there, and earns `1 > 4 · 0`.
example :
    (∀ s ∈ ({0} : Set ℝ), ∀ t ∈ ({0} : Set ℝ),
      t * interimAlloc (Measure.pi ν₀) (fun _ _ => (0 : ℝ)) 0 s -
          interimPayment (Measure.pi ν₀) (fun _ _ => (1 : ℝ)) 0 s ≤
        truthfulUtility (interimAlloc (Measure.pi ν₀) (fun _ _ => (0 : ℝ)) 0)
          (interimPayment (Measure.pi ν₀) (fun _ _ => (1 : ℝ)) 0) t) ∧
    truthfulUtility (interimAlloc (Measure.pi ν₀) (fun _ _ => (0 : ℝ)) 0)
      (interimPayment (Measure.pi ν₀) (fun _ _ => (1 : ℝ)) 0) 0 = -1 ∧
    (4 : ℝ) * 0 < ∫ t, ∑ i, (fun (_ : Fin 1 → ℝ) (_ : Fin 1) => (1 : ℝ)) t i ∂(Measure.pi ν₀) := by
  refine ⟨fun s _ t _ => by simp [interimAlloc, interimPayment, truthfulUtility], ?_, ?_⟩
  · simp [interimAlloc, interimPayment, truthfulUtility]
  · simp

/-! ### A full-measure carrier that omits an interior type

The bidder's value is uniform on `[0, 1]`, a raw-regular law with revenue curve `q (1 - q)`
(`ThresholdChordPricing.isRegular_unif`). The carrier `[0, 1] \ {1/2}` has full measure, while
the omitted type `1/2` is null but lies in the support. The mechanism allocates nothing and
charges `1` only at the report `1/2`. Every type of the carrier is truthful and individually
rational among the reports of the carrier, so the support version applies (the mechanism
earns `0`), but the omitted type `1/2` gains `1` by reporting `0`. -/

private noncomputable abbrev νU : Fin 1 → Measure ℝ := fun _ => ThresholdChordPricing.unif

private noncomputable abbrev SU : Fin 1 → Set ℝ := fun _ => Icc 0 1 \ {1 / 2}

private noncomputable def allocU (_ : Fin 1 → ℝ) (_ : Fin 1) : ℝ := 0

private noncomputable def payU (t : Fin 1 → ℝ) (_ : Fin 1) : ℝ := if t 0 = 1 / 2 then 1 else 0

private theorem interimAllocU (i : Fin 1) (s : ℝ) :
    interimAlloc (Measure.pi νU) allocU i s = 0 := by
  simp [interimAlloc, allocU]

private theorem interimPaymentU (s : ℝ) :
    interimPayment (Measure.pi νU) payU 0 s = if s = 1 / 2 then 1 else 0 := by
  unfold interimPayment payU
  simp

private theorem interimPaymentU' (i : Fin 1) (s : ℝ) :
    interimPayment (Measure.pi νU) payU i s = if s = 1 / 2 then 1 else 0 := by
  rw [Subsingleton.elim i 0]; exact interimPaymentU s

-- The omitted type is null but in the support of the uniform law.
example : ThresholdChordPricing.unif {1 / 2} = 0 ∧
    (1 / 2 : ℝ) ∈ ThresholdChordPricing.unif.support := by
  refine ⟨?_, ?_⟩
  · rw [Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null inter_subset_left Real.volume_singleton
  · rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
    set δ := min ε (1 / 2)
    have hδ : 0 < δ := lt_min hε (by norm_num)
    have hsub : Ioo (1 / 2 - δ) (1 / 2 + δ) ⊆ U := fun x hx => hball (by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [hx.1, min_le_left ε (1 / 2)], by linarith [hx.2, min_le_left ε (1 / 2)]⟩)
    have hI : Ioo (1 / 2 - δ) (1 / 2 + δ) ⊆ Icc (0 : ℝ) 1 := fun x hx =>
      ⟨by linarith [hx.1, min_le_right ε (1 / 2)], by linarith [hx.2, min_le_right ε (1 / 2)]⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 hI, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.2 (by linarith)

private theorem hSU : ∀ i, νU i (SU i)ᶜ = 0 := fun _ => by
  rw [Measure.restrict_apply (measurableSet_Icc.diff (measurableSet_singleton _)).compl]
  refine measure_mono_null (t := ({1 / 2} : Set ℝ)) (fun x hx => ?_) Real.volume_singleton
  by_contra hne
  exact hx.1 ⟨hx.2, hne⟩

private theorem hICU : ∀ i, ∀ s ∈ SU i, ∀ t ∈ SU i,
    t * interimAlloc (Measure.pi νU) allocU i s - interimPayment (Measure.pi νU) payU i s ≤
      truthfulUtility (interimAlloc (Measure.pi νU) allocU i)
        (interimPayment (Measure.pi νU) payU i) t := by
  intro i s hs t ht
  have hs' : ¬ s = 1 / 2 := hs.2
  have ht' : ¬ t = 1 / 2 := ht.2
  simp only [truthfulUtility, interimAllocU, interimPaymentU', hs', ht', ↓reduceIte]
  norm_num

private theorem hIRU : ∀ i, ∀ t ∈ SU i, 0 ≤
    truthfulUtility (interimAlloc (Measure.pi νU) allocU i)
      (interimPayment (Measure.pi νU) payU i) t := by
  intro i t ht
  have ht' : ¬ t = 1 / 2 := ht.2
  simp only [truthfulUtility, interimAllocU, interimPaymentU', ht', ↓reduceIte]
  norm_num

private theorem measurable_payU : ∀ i, Measurable fun t => payU t i := fun _ =>
  Measurable.ite ((measurableSet_singleton _).preimage (measurable_pi_apply 0))
    measurable_const measurable_const

private theorem hxU : ∀ i, Integrable (fun t => payU t i) (Measure.pi νU) := fun i =>
  Integrable.of_bound (measurable_payU i).aestronglyMeasurable 1
    (ae_of_all _ fun t => by unfold payU; split_ifs <;> norm_num)

-- The omitted interior type gains `1` by reporting `0`: the rules are not incentive compatible
-- on `[0, 1]`, so the global theorem does not apply.
example : (1 / 2 : ℝ) * interimAlloc (Measure.pi νU) allocU 0 0 -
      interimPayment (Measure.pi νU) payU 0 0 -
      truthfulUtility (interimAlloc (Measure.pi νU) allocU 0)
        (interimPayment (Measure.pi νU) payU 0) (1 / 2) = 1 ∧
    ¬ IsIncentiveCompatibleOn (interimAlloc (Measure.pi νU) allocU 0)
      (interimPayment (Measure.pi νU) payU 0) 0 1 := by
  have hgain : (1 / 2 : ℝ) * interimAlloc (Measure.pi νU) allocU 0 0 -
      interimPayment (Measure.pi νU) payU 0 0 -
      truthfulUtility (interimAlloc (Measure.pi νU) allocU 0)
        (interimPayment (Measure.pi νU) payU 0) (1 / 2) = 1 := by
    simp only [truthfulUtility, interimAllocU, interimPaymentU]
    norm_num
  refine ⟨hgain, fun h => ?_⟩
  have := h 0 ⟨le_rfl, zero_le_one⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [truthfulUtility] at hgain this
  linarith

-- False control: the omitted type does not merely break even.
example : truthfulUtility (interimAlloc (Measure.pi νU) allocU 0)
    (interimPayment (Measure.pi νU) payU 0) (1 / 2) ≠ 0 := by
  simp only [truthfulUtility, interimAllocU, interimPaymentU]
  norm_num

-- The support version applies; the mechanism earns `0`, since only the null report pays.
example : ∫ t, ∑ i, payU t i ∂Measure.pi νU ≤
    4 * sSup ((fun r => ∫ v, anonymousReceipt r v ∂Measure.pi νU) '' Ici 0) :=
  integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_law_support νU
    (fun _ => ThresholdChordPricing.unif_Iio_zero) (fun _ => ThresholdChordPricing.isRegular_unif)
    hSU (fun _ => measurable_const)
    (fun _ _ => show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
    (fun _ => show ∑ _i : Fin 1, (0 : ℝ) ≤ 1 by simp) hxU hICU hIRU

example : ∫ t, payU t 0 ∂Measure.pi νU = 0 := by
  rw [integral_payment_eq_setIntegral_interimPayment νU 0 (hSU 0) (hxU 0)]
  refine (setIntegral_congr_fun ((measurableSet_Icc.diff (measurableSet_singleton _)))
    fun s hs => ?_).trans (integral_zero _ _)
  have hs' : ¬ s = 1 / 2 := hs.2
  simp only [interimPaymentU, hs', ↓reduceIte]

/-! ### The carrier identity needs the product law

Two comonotone fair bits: the joint law puts mass `1/2` on `(0, 0)` and on `(1, 1)`, and each
marginal is the fair bit. The payment `1` when the bits agree has expectation `1`. The interim
payment overwrites the first coordinate and averages over the joint law; averaged again over
the same marginal it gives `1/2`. Under the product of the marginals, the carrier identity
`integral_payment_eq_setIntegral_interimPayment` holds, and both sides are `1/2`. -/

private noncomputable abbrev bit : Measure ℝ :=
  (2⁻¹ : ENNReal) • Measure.dirac 0 + (2⁻¹ : ENNReal) • Measure.dirac 1

private noncomputable abbrev comono : Measure (Fin 2 → ℝ) :=
  (2⁻¹ : ENNReal) • Measure.dirac ![0, 0] + (2⁻¹ : ENNReal) • Measure.dirac ![1, 1]

private noncomputable def payEq (t : Fin 2 → ℝ) (_ : Fin 2) : ℝ := if t 0 = t 1 then 1 else 0

private instance : IsProbabilityMeasure bit := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩

private theorem integral_half {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a b : α) (f : α → ℝ) :
    ∫ x, f x ∂((2⁻¹ : ENNReal) • Measure.dirac a + (2⁻¹ : ENNReal) • Measure.dirac b) =
      (f a + f b) / 2 := by
  have hint (c : α) : Integrable f ((2⁻¹ : ENNReal) • Measure.dirac c) :=
    ((integrable_const (f c)).congr (by
      rw [Filter.EventuallyEq, ae_dirac_eq]; exact Filter.eventually_pure.2 rfl)).smul_measure
      (by norm_num)
  rw [integral_add_measure (hint a) (hint b), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

-- Both marginals of the comonotone law are the fair bit.
example (i : Fin 2) : comono.map (fun t => t i) = bit := by
  rw [Measure.map_add _ _ (measurable_pi_apply i),
    Measure.map_smul _ (measurable_pi_apply i).aemeasurable,
    Measure.map_smul _ (measurable_pi_apply i).aemeasurable, Measure.map_dirac, Measure.map_dirac]
  fin_cases i <;> simp

-- Actual expected payment under the joint law: `1`.
private theorem comono_payment : ∫ t, payEq t 0 ∂comono = 1 := by
  rw [integral_half]
  simp [payEq]

-- The interim payment under the joint law is `1/2` at both reports, so its average over the
-- marginal is `1/2`.
private theorem comono_interim (s : ℝ) (hs : s = 0 ∨ s = 1) :
    interimPayment comono payEq 0 s = 1 / 2 := by
  unfold interimPayment
  rw [integral_half]
  rcases hs with rfl | rfl <;> simp [payEq]

private theorem comono_average : ∫ s, interimPayment comono payEq 0 s ∂bit = 1 / 2 := by
  rw [integral_half, comono_interim 0 (Or.inl rfl), comono_interim 1 (Or.inr rfl)]
  norm_num

example : ∫ t, payEq t 0 ∂comono ≠ ∫ s, interimPayment comono payEq 0 s ∂bit := by
  rw [comono_payment, comono_average]; norm_num

-- False control: the joint expectation is not the averaged interim value `1/2`.
example : ∫ t, payEq t 0 ∂comono ≠ 1 / 2 := by rw [comono_payment]; norm_num

-- Under the product of the same marginals the carrier identity holds and both sides are `1/2`.
example : ∫ t, payEq t 0 ∂Measure.pi (fun _ : Fin 2 => bit) =
      ∫ s in univ, interimPayment (Measure.pi fun _ : Fin 2 => bit) payEq 0 s ∂bit ∧
    ∫ s in univ, interimPayment (Measure.pi fun _ : Fin 2 => bit) payEq 0 s ∂bit = 1 / 2 := by
  have hmeas : Measurable fun t : Fin 2 → ℝ => payEq t 0 :=
    Measurable.ite (measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1))
      measurable_const measurable_const
  have hx : Integrable (fun t => payEq t 0) (Measure.pi fun _ : Fin 2 => bit) :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1
      (ae_of_all _ fun t => by unfold payEq; split_ifs <;> norm_num)
  have hS : (fun _ : Fin 2 => bit) 0 (univ : Set ℝ)ᶜ = 0 := by simp
  refine ⟨integral_payment_eq_setIntegral_interimPayment (fun _ : Fin 2 => bit) (S := fun _ => univ)
    0 hS hx, ?_⟩
  have hmp := measurePreserving_eval (fun _ : Fin 2 => bit) 1
  have hI (s : ℝ) : interimPayment (Measure.pi fun _ : Fin 2 => bit) payEq 0 s =
      ∫ y, (if s = y then (1 : ℝ) else 0) ∂bit := by
    have hf : Measurable fun y : ℝ => if s = y then (1 : ℝ) else 0 :=
      Measurable.ite (measurableSet_eq_fun measurable_const measurable_id) measurable_const
        measurable_const
    have h := integral_map (μ := Measure.pi fun _ : Fin 2 => bit) hmp.measurable.aemeasurable
      hf.aestronglyMeasurable
    rw [hmp.map_eq] at h
    rw [h]
    unfold interimPayment
    simp [payEq]
  rw [Measure.restrict_univ, integral_half, hI, hI, integral_half, integral_half]
  norm_num

end MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundSupport
