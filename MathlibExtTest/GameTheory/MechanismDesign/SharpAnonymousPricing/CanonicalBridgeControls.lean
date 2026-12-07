/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Laws
import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Mechanism
import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.StatementMeasurable
import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.CanonicalBridge
import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.PaymentCurve
import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Constraint
import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Lower
import MathlibExt.GameTheory.MechanismDesign.TriangularFrontierSubset

/-! # Controls for `CanonicalBridge`: deterministic, atom, unbounded and zero-benchmark laws,
and the all-report versus nonnegative-report incentive classes. -/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal

namespace SharpOptCrosswalk

open MathlibExt.GameTheory.MechanismDesign
open SharpAnonymousPricing (leftCDF IsValueLaw apRevenueAt Mechanism)
open SingleItemPricing (anonymousReceipt anonymousPricingBenchmark acceptProb)

/-- The private hypothesis forces `0 ≤ A` (the price `0` earns `0`). -/
theorem nonneg_of_forall_apRevenueAt_le {n : ℕ} (μ : Fin n → Measure ℝ) {A : ℝ}
    (h : ∀ p, 0 ≤ p → apRevenueAt μ p ≤ A) : 0 ≤ A := by
  simpa [apRevenueAt] using h 0 le_rfl

/-! ## Observation (not used by `SharpRatio`): both real readings of the benchmark -/

/-- The real supremum of the support bound and the `toReal` of the `ℝ≥0∞` benchmark agree for every
family, including when receipts are unbounded: both are then `0`. -/
theorem toReal_benchmark_eq_sSup {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    (anonymousPricingBenchmark μ).toReal =
      sSup ((fun r => ∫ v, anonymousReceipt r v ∂Measure.pi μ) '' Ici 0) := by
  rw [SingleItemPricing.anonymousPricingBenchmark_eq]
  split_ifs with h
  · refine ENNReal.toReal_ofReal (le_csSup_of_le h ⟨0, mem_Ici.2 le_rfl, rfl⟩ ?_)
    show 0 ≤ ∫ v, anonymousReceipt 0 v ∂Measure.pi μ
    rw [SingleItemPricing.expectedAnonymousRevenue_eq, zero_mul]
  · rw [ENNReal.toReal_top, Real.sSup_of_not_bddAbove h]

/-! ## Controls -/

/-- A point mass at `c`. -/
private theorem dirac_leftCDF (c p : ℝ) :
    leftCDF (Measure.dirac c) p = if c < p then 1 else 0 := by
  unfold leftCDF
  rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]
  by_cases h : c < p <;> simp [Set.indicator, h]

/-- Deterministic value `3`: the price `3` earns `3` and lies in the canonical optimum set. -/
example : apRevenueAt (fun _ : Fin 1 => Measure.dirac (3 : ℝ)) 3 = 3 ∧
    (3 : ℝ) ∈
      TriangularFrontier.optimalSupportRevenueSet (fun _ : Fin 1 => Measure.dirac (3 : ℝ)) := by
  have h : apRevenueAt (fun _ : Fin 1 => Measure.dirac (3 : ℝ)) 3 = 3 := by
    simp [apRevenueAt, dirac_leftCDF]
  refine ⟨h, ?_⟩
  have hm := TriangularFrontier.expectedAnonymousRevenue_mem_optimalSupportRevenueSet
    (fun _ : Fin 1 => Measure.dirac (3 : ℝ))
    (fun _ => by rw [Measure.dirac_apply' _ measurableSet_Iio]; simp) (p := 3) (by norm_num)
  rwa [← apRevenueAt_eq_integral, h] at hm

/-- Row 3 needs `0 ≤ A`: for the point mass at `0`, `A = -1` bounds the benchmark in `ℝ≥0∞`
(`ofReal (-1) = 0`), but the private hypothesis fails at the price `0`. -/
example : anonymousPricingBenchmark (fun _ : Fin 1 => Measure.dirac (0 : ℝ)) ≤
      ENNReal.ofReal (-1) ∧
    ¬ ∀ p, 0 ≤ p → apRevenueAt (fun _ : Fin 1 => Measure.dirac (0 : ℝ)) p ≤ -1 := by
  refine ⟨?_, fun h => by linarith [nonneg_of_forall_apRevenueAt_le _ h]⟩
  rw [SingleItemPricing.anonymousPricingBenchmark_le_iff]
  intro p hp
  rw [← apRevenueAt_eq_integral]
  rcases hp.lt_or_eq with h | h
  · simp [apRevenueAt, dirac_leftCDF, h]
  · simp [apRevenueAt, ← h]

/-- Atom: `Tri(2, 1/2)` has an atom of mass `1/2` at `2`; the price `2` earns `1`. -/
example : apRevenueAt (fun _ : Fin 1 => SharpAnonymousPricing.triLaw 2 (1 / 2)) 2 = 1 := by
  simp only [apRevenueAt, Finset.univ_unique, Finset.prod_singleton]
  rw [SharpAnonymousPricing.triLaw_leftCDF_self (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Unbounded support, `q = 0`: `Tri(∞)` is regular in both senses, its extended curve is `1`
at `q = 0` while the raw curve is `0`; every price earns less than `1`, so the benchmark is at
most `1`. -/
example : SharpAnonymousPricing.revenueCurve SharpAnonymousPricing.triInf 0 = 1 ∧
    SingleItemPricing.revenueCurve SharpAnonymousPricing.triInf 0 = 0 ∧
    SingleItemPricing.IsRegular SharpAnonymousPricing.triInf ∧
    anonymousPricingBenchmark (fun _ : Fin 1 => SharpAnonymousPricing.triInf) ≤ 1 := by
  refine ⟨?_, by simp [SingleItemPricing.revenueCurve],
    SharpAnonymousPricing.raw_regular_of_extended SharpAnonymousPricing.isRegular_triInf, ?_⟩
  · rw [SharpAnonymousPricing.triInf_revenueCurve ⟨le_rfl, zero_le_one⟩]; norm_num
  · have := (forall_apRevenueAt_le_iff (fun _ : Fin 1 => SharpAnonymousPricing.triInf)
      zero_le_one).1 fun p hp => by
        simp only [apRevenueAt, Finset.univ_unique, Finset.prod_singleton]
        rw [SharpAnonymousPricing.triInf_leftCDF hp]
        have : 0 < p + 1 := by linarith
        rw [show p * (1 - p / (p + 1)) = p / (p + 1) by field_simp; ring, div_le_one this]
        linarith
    simpa using this

/-- Non-real benchmark: the law of `1 / (1 - U)^2` for `U` uniform on `[0, 1)` has
`Pr[x ≥ k^2] = 1 / k` for `k ≥ 1`, so the price `k^2` earns `k`. No real `A` bounds anonymous pricing,
the `ℝ≥0∞` benchmark is `⊤`, and both real readings (`toReal` and the real `sSup`) are `0`. -/
private noncomputable def heavy : Measure ℝ :=
  SharpAnonymousPricing.unitUniform.map fun u => 1 / (1 - u) ^ 2

private instance : IsProbabilityMeasure heavy := by
  unfold heavy
  infer_instance

private theorem heavy_leftCDF {k : ℝ} (hk : 1 ≤ k) : leftCDF heavy (k ^ 2) = 1 - 1 / k := by
  have hk0 : 0 < k := by linarith
  unfold leftCDF heavy
  refine SharpAnonymousPricing.map_unitUniform_real_Iio (by fun_prop)
    (by rw [sub_nonneg, div_le_one hk0]; exact hk) (by
      have : 0 < 1 / k := by positivity
      linarith) (fun u hu => ?_)
  have hw : 0 < 1 - u := by linarith [hu.2]
  rw [div_lt_iff₀ (by positivity),
    show u < 1 - 1 / k ↔ 1 / k < 1 - u from ⟨fun h => by linarith, fun h => by linarith⟩,
    div_lt_iff₀ hk0]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    have : 0 ≤ (1 - u) * k := by positivity
    nlinarith
  · intro h
    nlinarith

private theorem heavy_apRevenueAt {k : ℝ} (hk : 1 ≤ k) :
    apRevenueAt (fun _ : Fin 1 => heavy) (k ^ 2) = k := by
  have hk0 : k ≠ 0 := by positivity
  simp only [apRevenueAt, Finset.univ_unique, Finset.prod_singleton]
  rw [heavy_leftCDF hk]
  field_simp
  ring

example : (¬ ∃ A : ℝ, ∀ p, 0 ≤ p → apRevenueAt (fun _ : Fin 1 => heavy) p ≤ A) ∧
    anonymousPricingBenchmark (fun _ : Fin 1 => heavy) = ⊤ ∧
    (anonymousPricingBenchmark (fun _ : Fin 1 => heavy)).toReal = 0 ∧
    sSup ((fun r => ∫ v, anonymousReceipt r v ∂Measure.pi fun _ : Fin 1 => heavy) '' Ici 0) =
      0 := by
  have hnb : ¬ ∃ A : ℝ, ∀ p, 0 ≤ p → apRevenueAt (fun _ : Fin 1 => heavy) p ≤ A := by
    rintro ⟨A, hA⟩
    have := hA ((max A 1 + 1) ^ 2) (by positivity)
    rw [heavy_apRevenueAt (by linarith [le_max_right A 1])] at this
    linarith [le_max_left A 1]
  have hnbdd : ¬ BddAbove
      ((fun r => ∫ v, anonymousReceipt r v ∂Measure.pi fun _ : Fin 1 => heavy) '' Ici 0) := by
    rintro ⟨A, hA⟩
    exact hnb ⟨A, fun p hp => by rw [apRevenueAt_eq_integral]; exact hA ⟨p, hp, rfl⟩⟩
  have htop : anonymousPricingBenchmark (fun _ : Fin 1 => heavy) = ⊤ := by
    by_contra h
    exact hnbdd ((SingleItemPricing.anonymousPricingBenchmark_lt_top_iff _).1
      (lt_top_iff_ne_top.2 h))
  refine ⟨hnb, htop, by rw [htop, ENNReal.toReal_top], Real.sSup_of_not_bddAbove hnbdd⟩

/-- All-report versus nonnegative-report incentives: for one buyer with value `1`, the item free
at negative reports is in the canonical Bayesian class (which compares only reports `s ≥ 0`)
but violates the private all-real-report `IsBIC`. -/
private noncomputable def freeNeg : Mechanism 1 :=
  ⟨fun b _ => if b 0 < 0 then 1 else 0, fun _ _ => 0⟩

private theorem freeNeg_interimAlloc (t : ℝ) :
    freeNeg.interimAlloc (fun _ => Measure.dirac (1 : ℝ)) 0 t = if t < 0 then 1 else 0 := by
  simp [Mechanism.interimAlloc, SingleParameter.interimAlloc, freeNeg]

private theorem freeNeg_interimPay (t : ℝ) :
    freeNeg.interimPay (fun _ => Measure.dirac (1 : ℝ)) 0 t = 0 := by
  simp [Mechanism.interimPay, SingleParameter.interimPayment, freeNeg]

example : ¬ freeNeg.IsBIC (fun _ => Measure.dirac (1 : ℝ)) ∧
    SingleItemPricing.IsBayesianAdmissible (fun _ : Fin 1 => Measure.dirac (1 : ℝ))
      freeNeg.alloc freeNeg.pay := by
  constructor
  · intro h
    have h1 := h 0
    rw [ae_dirac_eq, Filter.eventually_pure] at h1
    have := h1 (-1)
    rw [freeNeg_interimAlloc, freeNeg_interimAlloc, freeNeg_interimPay, freeNeg_interimPay] at this
    norm_num at this
  · have hQ (s : ℝ) : SingleParameter.interimAlloc
        (Measure.pi fun _ : Fin 1 => Measure.dirac (1 : ℝ)) freeNeg.alloc 0 s =
        if s < 0 then 1 else 0 := freeNeg_interimAlloc s
    have hP (s : ℝ) : SingleParameter.interimPayment
        (Measure.pi fun _ : Fin 1 => Measure.dirac (1 : ℝ)) freeNeg.pay 0 s = 0 :=
      freeNeg_interimPay s
    refine ⟨fun i => ?_, fun t i => ?_, fun t => ?_, fun i => integrable_const _,
      fun i s _ => integrable_const _, fun i => ?_, fun i => ?_⟩
    · exact Measurable.ite (measurableSet_lt (measurable_pi_apply 0) measurable_const)
        measurable_const measurable_const
    · simp only [freeNeg]; split_ifs <;> norm_num
    · simp only [freeNeg, Finset.univ_unique, Finset.sum_singleton]; split_ifs <;> norm_num
    · rw [Subsingleton.elim i 0, ae_dirac_eq, Filter.eventually_pure]
      intro s hs
      rw [SingleParameter.truthfulUtility, hQ, hQ, hP, hP]
      simp only [not_lt.2 hs, ↓reduceIte]
      norm_num
    · rw [Subsingleton.elim i 0, ae_dirac_eq, Filter.eventually_pure,
        SingleParameter.truthfulUtility, hQ, hP]
      norm_num

end SharpOptCrosswalk

#print axioms MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.isValueLaw_triInf
#print axioms MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.isValueLaw_triLaw
#print axioms MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.spm_integrable_pay
