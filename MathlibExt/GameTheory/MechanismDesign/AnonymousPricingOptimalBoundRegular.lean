/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingOptimalBound

/-! # OPT ≤ 4 AP with the revenue curve built from the law (compact density case)

`integral_sum_payment_le_four_mul_anonymousPricing` takes a curve `R i` with the defining
identity of a density revenue curve. Here no curve is supplied. For a value law
`valueLaw f a b i` with continuous positive density on `[a i, b i]`, `0 ≤ a i`, the two
regularity notions agree (`isRegular_valueLaw_iff`):

* `IsRegular (valueLaw f a b i)`: the law's own price-posting curve
  `q ↦ q * quantilePrice (valueLaw f a b i) q` is concave on `(0, 1]`;
* `ExAnteRelaxation.IsRegularDensity (f i) (a i) (b i)`: some density revenue curve, for
  instance the generalized-inverse curve `densityRevenueCurve`, is concave on `[0, 1]`.

The law's own curve is itself a density revenue curve, equal to `densityRevenueCurve` on
`[0, 1]`. The corollaries are then quantified over laws and mechanisms only. Atoms and
unbounded support are covered by `AnonymousPricingOptimalBoundGeneral` instead.

Integrability conventions are those of `AnonymousPricingOptimalBound`: joint integrability of
payments (`hx`) for the main statements, and in addition integrability of every payment slice
at every legal report `s ∈ [a i, b i]` for the `…_of_slices` corollaries, under which the
interim rules in `hIC` and `hIR` are genuine expectations.
-/

@[expose] public section

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation (IsDensityRevenueCurve
  IsRegularDensity densityRevenueCurve isDensityRevenueCurve_densityRevenueCurve survival_mem
  exists_acceptProb_eq_of_isDensityRevenueCurve valueLaw_Iio_zero)

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

variable {ι : Type*}

section Regularity

variable (f : ι → ℝ → ℝ) (a b : ι → ℝ) (i : ι)

/-- The law's own revenue curve agrees on `(0, 1]` with every density revenue curve. -/
theorem revenueCurve_valueLaw_eq (hab : a i < b i) (hfc : ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∫ t in a i..b i, f i t = 1)
    {R : ℝ → ℝ} (hR : IsDensityRevenueCurve (f i) (a i) (b i) R) {q : ℝ}
    (hq : q ∈ Ioc (0 : ℝ) 1) : revenueCurve (valueLaw f a b i) q = R q := by
  have := isProbabilityMeasure_valueLaw hab hfc hfpos hf1 (f := f)
  obtain ⟨v, hv, hlt, hRv⟩ :=
    exists_acceptProb_eq_of_isDensityRevenueCurve f a b i hab hfc hfpos hf1 hR hq
  exact revenueCurve_eq_of_acceptProb_eq hv hlt hRv

/-- The law's own revenue curve is a density revenue curve. -/
theorem isDensityRevenueCurve_revenueCurve_valueLaw (hab : a i < b i)
    (hfc : ContinuousOn (f i) (Icc (a i) (b i))) (hfpos : ∀ t ∈ Icc (a i) (b i), 0 < f i t)
    (hf1 : ∫ t in a i..b i, f i t = 1) :
    IsDensityRevenueCurve (f i) (a i) (b i) (revenueCurve (valueLaw f a b i)) := by
  intro v hv
  have hR := isDensityRevenueCurve_densityRevenueCurve hfc hfpos (a := a i) (b := b i)
  have hmem := survival_mem hfc hfpos hf1 hab hv
  rcases eq_or_lt_of_le hmem.1 with h0 | h0
  · rw [← h0, revenueCurve, zero_mul, mul_zero]
  · rw [revenueCurve_valueLaw_eq f a b i hab hfc hfpos hf1 hR ⟨h0, hmem.2⟩]
    exact hR v hv

/-- **The two regularity notions agree** for a continuous positive density on `[a i, b i]`
with `0 ≤ a i`: concavity of the law's own price-posting curve on `(0, 1]`, and concavity on
`[0, 1]` of a density revenue curve. -/
theorem isRegular_valueLaw_iff (ha : 0 ≤ a i) (hab : a i < b i)
    (hfc : ContinuousOn (f i) (Icc (a i) (b i))) (hfpos : ∀ t ∈ Icc (a i) (b i), 0 < f i t)
    (hf1 : ∫ t in a i..b i, f i t = 1) :
    IsRegular (valueLaw f a b i) ↔ IsRegularDensity (f i) (a i) (b i) := by
  have := isProbabilityMeasure_valueLaw hab hfc hfpos hf1 (f := f)
  constructor
  · intro h
    refine ⟨revenueCurve (valueLaw f a b i),
      isDensityRevenueCurve_revenueCurve_valueLaw f a b i hab hfc hfpos hf1,
      concaveOn_Icc_of_concaveOn_Ioc h (by simp [revenueCurve]) (fun q hq => ?_)⟩
    exact mul_nonneg hq.1.le (quantilePrice_nonneg (valueLaw_Iio_zero f a b i ha) hq.1 hq.2)
  · rintro ⟨R, hR, hconc⟩
    exact (hconc.subset Ioc_subset_Icc_self (convex_Ioc 0 1)).congr
      (fun q hq => (revenueCurve_valueLaw_eq f a b i hab hfc hfpos hf1 hR hq).symm)

end Regularity

variable [Fintype ι] [DecidableEq ι]

/-- **OPT ≤ 4 AP for regular compact-density laws, no curve supplied.** For independent
values with continuous positive densities on `[a i, b i]`, `0 ≤ a i`, whose own
price-posting revenue curves are concave (`IsRegular`), every ex post feasible, BIC, interim
IR mechanism has expected revenue at most four times the anonymous-pricing benchmark. -/
theorem integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular (f : ι → ℝ → ℝ)
    (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    (hreg : ∀ i, IsRegular (valueLaw f a b i))
    {p x : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi (valueLaw f a b)))
    (hIC : ∀ i, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i) (b i))
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i)) :
    ∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw f a b)) ≤
      4 * sSup ((fun r => ∫ v, anonymousReceipt r v ∂Measure.pi (valueLaw f a b)) '' Ici 0) := by
  have hd : ∀ i, IsRegularDensity (f i) (a i) (b i) := fun i =>
    (isRegular_valueLaw_iff f a b i (ha i) (hab i) (hfc i) (hfpos i) (hf1 i)).1 (hreg i)
  choose R hRc hR using hd
  exact integral_sum_payment_le_four_mul_anonymousPricing f a b ha hab hfc hfpos hf1 hpm hp
    hfeas hx hIC hIR hRc hR

/-- The same with the density regularity notion, `IsRegularDensity`. -/
theorem integral_sum_payment_le_four_mul_anonymousPricing_of_isRegularDensity (f : ι → ℝ → ℝ)
    (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    (hreg : ∀ i, IsRegularDensity (f i) (a i) (b i))
    {p x : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi (valueLaw f a b)))
    (hIC : ∀ i, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i) (b i))
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i)) :
    ∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw f a b)) ≤
      4 * sSup ((fun r => ∫ v, anonymousReceipt r v ∂Measure.pi (valueLaw f a b)) '' Ici 0) := by
  choose R hRc hR using hreg
  exact integral_sum_payment_le_four_mul_anonymousPricing f a b ha hab hfc hfpos hf1 hpm hp
    hfeas hx hIC hIR hRc hR

/-- **Faithful reading, no curve supplied.** The curve-free bound when every payment slice at
every legal report `s ∈ [a i, b i]` is integrable, so that the interim rules in `hIC` and `hIR`
are genuine expectations. -/
theorem integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_of_slices
    (f : ι → ℝ → ℝ) (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    (hreg : ∀ i, IsRegular (valueLaw f a b i))
    {p x : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi (valueLaw f a b)))
    (_hslice : HasIntegrableReportSlices (Measure.pi (valueLaw f a b)) x
      (fun i => Icc (a i) (b i)))
    (hIC : ∀ i, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i) (b i))
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi (valueLaw f a b)) p i)
      (interimPayment (Measure.pi (valueLaw f a b)) x i) (a i)) :
    ∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw f a b)) ≤
      4 * sSup ((fun r => ∫ v, anonymousReceipt r v ∂Measure.pi (valueLaw f a b)) '' Ici 0) :=
  integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular f a b ha hab hfc hfpos hf1 hreg
    hpm hp hfeas hx hIC hIR

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
