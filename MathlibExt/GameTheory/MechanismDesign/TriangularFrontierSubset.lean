/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundSupport
public import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.ReserveTail
public import MathlibExt.GameTheory.MechanismDesign.TriangularOptimalAuction
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Finite-market OPT/AR frontier and triangular subset inclusion

Partial formal results around the open research question in Jin, Lu, Tang and Xiao (*SIAM J.
Comput.* 49(5) (2020), 927–958; arXiv:1804.00480v2, §5 Remark 4 and Table 2): among all finite
independent (not necessarily identical) regular single-item environments with positive
anonymous-reserve benchmark `AR`, does restricting to finite product triangular laws preserve
`sup (OPT / AR)`?

## Dated literature status

As of the November 2024 literature (Jin–Lu–Tang–Xiao 2020; Jin–Lu–Qi–Tang–Xiao STOC 2019 and
SIGecom Exchanges Oct. 2019 §4; Feng–Jin arXiv:2411.03583v1 §1.1), the tight asymmetric regular
`OPT / AR` ratio and the triangular extremality conjecture remain open in the surveyed sources
(with known bounds in `[2.1596, C*]`). This records dated status only and makes no claim of
absence of later work. The conjecture is stated as a `Prop` (`TriangularARExtremalityConjecture`)
and is never assumed.

## Triangular class scope and canonical reuse

This module reuses the canonical public declarations without duplicating them:
* `SingleItemPricing.IsFiniteTriangularLaw` (`FiniteTriangularLaw`): the union of nondegenerate
  `triLaw θ` (`TriParam`, `v > 0`, `0 < q < 1`) and deterministic point masses `Measure.dirac v`
  (`v ≥ 0`, `q = 1`).
* `SingleItemPricing.IsSupportAdmissible` and `sequentialPostedPrice_isSupportAdmissible`
  (`TriangularOptimalAuction`): jointly measurable, ex-post single-item feasible lotteries with
  jointly integrable payments, `HasIntegrableReportSlices`, and support-restricted BIC/IR.
* `SingleItemPricing.anonymousPricingBenchmark_le_anonymousReserveBenchmark`
  (`SingleItemLowerBounds.ReserveTail`): `AP ≤ AR` for arbitrary marginal measures.

**Regular class vs. finite triangular subclass and source wording:** the ambient
`regularOptToARRatios` class permits unbounded regular laws on `[0, ∞)`, including equal-revenue
laws (`TRI(∞)`). Only the finite triangular subclass `finiteTriangularOptToARRatios` omits
`TRI(∞)` as an individual member. Jin et al.'s Remark 4 states informally that "the worst case
... is reached by a triangular instance" (and their Theorem 3 uses `TRI(∞)` directly, approximated
as a limiting family by finite `TRI(N, 1/N)`). Our `TriangularARExtremalityConjecture` is the
narrower, precise formulation: equality of suprema
`sSup finiteTriangularOptToARRatios = sSup regularOptToARRatios` over finite markets with
`0 < AR`, without asserting attainment by a single finite instance or including `TRI(∞)` as a
member of the finite triangular subclass. Note also that a degenerate market of only `δ_0` buyers
has `AR = 0` and is excluded by the `0 < AR` denominator condition, whereas a mixed market or
`δ_3` has `0 < AR < ⊤`.

## Main results

* **Benchmark finiteness and bounds:** for any finite product of nonnegative regular laws
  (`SingleItemPricing.IsRegular`), both `AP` and `AR` are finite, `AP ≤ OPT` (implemented by
  `sequentialPostedPrice 1 (fun _ => p)`), and `OPT ≤ 4 * AR`
  (`optimalSupportRevenue_le_four_mul_ar`).
* **Direct bridge to J Lemma 1 (`optimalSupportRevenue_finiteTriangular_eq`):** on any finite
  product of finite triangular laws, `optimalSupportRevenue` equals the descending-top sequential
  posted-price revenue (`isGreatest_finiteTriangular_supportOptimalRevenue`).
* **Subset chain:** `nondegenerateTriangularOptToARRatios ⊆ finiteTriangularOptToARRatios ⊆
  regularOptToARRatios`, with nonemptiness, positive finite denominators, and universal upper
  bound `≤ 4` (`sSup_nondegenerateTriangular_le_finite`,
  `sSup_finiteTriangularOptToARRatios_le_regular`, `sSup_regularOptToARRatios_le_four`).
-/

@[expose] public section

open MeasureTheory Set Finset
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.TriangularFrontier

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-! ### Support-admissible optimal revenue and benchmark bounds -/

/-- Set of expected revenues achievable by `SingleItemPricing.IsSupportAdmissible` mechanisms
under `Measure.pi ν`. -/
def optimalSupportRevenueSet {n : ℕ} (ν : Fin n → Measure ℝ) : Set ℝ :=
  {R | ∃ S p x, IsSupportAdmissible ν S p x ∧ ∫ t, ∑ i, x t i ∂Measure.pi ν = R}

/-- Optimal expected revenue over `SingleItemPricing.IsSupportAdmissible` mechanisms. -/
noncomputable def optimalSupportRevenue {n : ℕ} (ν : Fin n → Measure ℝ) : ℝ :=
  sSup (optimalSupportRevenueSet ν)

/-- On any finite product of finite triangular laws, `optimalSupportRevenue` equals the
descending-top sequential posted-price revenue (direct corollary of J Lemma 1). -/
theorem optimalSupportRevenue_finiteTriangular_eq {n : ℕ} (ν : Fin n → Measure ℝ)
    {v q : Fin n → ℝ} (h : ∀ i, IsFiniteTriangularLawWith (ν i) (v i) (q i))
    {σ : Equiv.Perm (Fin n)} (hdesc : Antitone (v ∘ σ)) :
    optimalSupportRevenue ν = sequentialPostedPriceRevenue ν σ v :=
  (isGreatest_finiteTriangular_supportOptimalRevenue ν h hdesc).csSup_eq

/-- Every nonnegative anonymous posted-price revenue is realized by a support-admissible
mechanism (`sequentialPostedPrice 1 (fun _ => p)`). -/
theorem expectedAnonymousRevenue_mem_optimalSupportRevenueSet {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0) {p : ℝ} (hp : 0 ≤ p) :
    (∫ v, anonymousReceipt p v ∂Measure.pi ν) ∈ optimalSupportRevenueSet ν :=
  ⟨fun _ => Ici 0, (sequentialPostedPrice 1 (fun _ => p)).alloc,
    (sequentialPostedPrice 1 (fun _ => p)).pay,
    sequentialPostedPrice_isSupportAdmissible ν h0 1 (fun _ => hp),
    sequentialPostedPriceRevenue_const ν 1 p⟩

/-- For regular nonnegative laws, `anonymousPricingBenchmark` is finite. -/
theorem anonymousPricingBenchmark_ne_top_of_isRegular {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (ν i)) :
    anonymousPricingBenchmark ν ≠ ⊤ :=
  ((anonymousPricingBenchmark_lt_top_iff ν).2
    (bddAbove_expectedAnonymousRevenue_of_isRegular ν h0 hreg)).ne

/-- For regular nonnegative laws, `anonymousReserveBenchmark` is finite. -/
theorem anonymousReserveBenchmark_ne_top_of_isRegular {n : ℕ} [Nonempty (Fin n)]
    (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (ν i)) :
    anonymousReserveBenchmark ν ≠ ⊤ :=
  (lt_of_le_of_lt (anonymousReserveBenchmark_le ν)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (anonymousPricingBenchmark_ne_top_of_isRegular ν h0 hreg).lt_top)).ne

/-- **`OPT ≤ 4 · AR`** for any finite product of nonnegative regular laws. -/
theorem optimalSupportRevenue_le_four_mul_ar {n : ℕ} [Nonempty (Fin n)] (ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (ν i)) :
    optimalSupportRevenue ν ≤ 4 * (anonymousReserveBenchmark ν).toReal := by
  have hAR_ne := anonymousReserveBenchmark_ne_top_of_isRegular ν h0 hreg
  have hbound : ∀ R ∈ optimalSupportRevenueSet ν, R ≤ 4 * (anonymousReserveBenchmark ν).toReal := by
    rintro R ⟨S, p, x, hM, rfl⟩
    refine integral_sum_payment_le_four_mul_of_anonymous_le_of_isRegular_support_of_slices
      ν h0 hreg hM.carrier hM.measurable_alloc hM.alloc_mem_Icc hM.alloc_sum_le_one
      hM.integrable_pay hM.integrable_pay_slices hM.bic_support hM.ir_support
      (A := (anonymousReserveBenchmark ν).toReal) ?_
    intro r hr
    have h1 := (ofReal_integral_anonymousReceipt_le_benchmark ν hr).trans
      (anonymousPricingBenchmark_le_anonymousReserveBenchmark ν)
    exact (ENNReal.ofReal_le_iff_le_toReal hAR_ne).1 h1
  have hne : (optimalSupportRevenueSet ν).Nonempty :=
    ⟨_, expectedAnonymousRevenue_mem_optimalSupportRevenueSet ν h0 le_rfl⟩
  exact csSup_le hne hbound

/-- **`AP ≤ OPT` in `ℝ≥0∞`** for regular nonnegative laws: every common price is implemented by
`sequentialPostedPrice 1 (fun _ => p)`. -/
theorem anonymousPricingBenchmark_le_ofReal_optimalSupportRevenue {n : ℕ} [Nonempty (Fin n)]
    (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (ν i)) :
    anonymousPricingBenchmark ν ≤ ENNReal.ofReal (optimalSupportRevenue ν) := by
  have hAR_ne := anonymousReserveBenchmark_ne_top_of_isRegular ν h0 hreg
  have hbdd : BddAbove (optimalSupportRevenueSet ν) := by
    refine ⟨4 * (anonymousReserveBenchmark ν).toReal, ?_⟩
    rintro R ⟨S, p, x, hM, rfl⟩
    refine integral_sum_payment_le_four_mul_of_anonymous_le_of_isRegular_support_of_slices
      ν h0 hreg hM.carrier hM.measurable_alloc hM.alloc_mem_Icc hM.alloc_sum_le_one
      hM.integrable_pay hM.integrable_pay_slices hM.bic_support hM.ir_support
      (A := (anonymousReserveBenchmark ν).toReal) ?_
    intro r hr
    exact (ENNReal.ofReal_le_iff_le_toReal hAR_ne).1
      ((ofReal_integral_anonymousReceipt_le_benchmark ν hr).trans
        (anonymousPricingBenchmark_le_anonymousReserveBenchmark ν))
  refine iSup₂_le fun p hp => ENNReal.ofReal_le_ofReal ?_
  exact le_csSup hbdd (expectedAnonymousRevenue_mem_optimalSupportRevenueSet ν h0 (mem_Ici.1 hp))

/-! ### Ratio classes and subset inclusions -/

/-- Finite-market `OPT / AR` ratios over all finite independent (not necessarily identical)
regular nonnegative environments with positive (and finite) anonymous-reserve benchmark. -/
def regularOptToARRatios : Set ℝ :=
  {r | ∃ (n : ℕ) (_ : Nonempty (Fin n)) (ν : Fin n → ProbabilityMeasure ℝ),
    (∀ i, (ν i : Measure ℝ) (Iio 0) = 0) ∧
    (∀ i, IsRegular (ν i : Measure ℝ)) ∧
    0 < anonymousReserveBenchmark (fun i => (ν i : Measure ℝ)) ∧
    r = optimalSupportRevenue (fun i => (ν i : Measure ℝ)) /
      (anonymousReserveBenchmark (fun i => (ν i : Measure ℝ))).toReal}

/-- Finite-market `OPT / AR` ratios restricted to finite product triangular laws
(`SingleItemPricing.IsFiniteTriangularLaw`: nondegenerate `triLaw θ` plus deterministic point
masses `Measure.dirac v`, `v ≥ 0`). -/
def finiteTriangularOptToARRatios : Set ℝ :=
  {r | ∃ (n : ℕ) (_ : Nonempty (Fin n)) (ν : Fin n → ProbabilityMeasure ℝ),
    (∀ i, IsFiniteTriangularLaw (ν i : Measure ℝ)) ∧
    0 < anonymousReserveBenchmark (fun i => (ν i : Measure ℝ)) ∧
    r = optimalSupportRevenue (fun i => (ν i : Measure ℝ)) /
      (anonymousReserveBenchmark (fun i => (ν i : Measure ℝ))).toReal}

/-- Finite-market `OPT / AR` ratios restricted strictly to nondegenerate product triangular laws
(`TriParam`, `v > 0` and `0 < q < 1`). -/
def nondegenerateTriangularOptToARRatios : Set ℝ :=
  {r | ∃ (n : ℕ) (_ : Nonempty (Fin n)) (θ : Fin n → TriParam),
    0 < anonymousReserveBenchmark (fun i => triLaw (θ i)) ∧
    r = optimalSupportRevenue (fun i => triLaw (θ i)) /
      (anonymousReserveBenchmark (fun i => triLaw (θ i))).toReal}

theorem nondegenerateTriangular_subset_finite :
    nondegenerateTriangularOptToARRatios ⊆ finiteTriangularOptToARRatios := by
  rintro r ⟨n, hne, θ, hpos, rfl⟩
  exact ⟨n, hne, fun i => ⟨triLaw (θ i), inferInstance⟩,
    fun i => (IsFiniteTriangularLawWith.tri (θ i)).isFiniteTriangularLaw, hpos, rfl⟩

theorem finiteTriangular_subset_regular :
    finiteTriangularOptToARRatios ⊆ regularOptToARRatios := by
  rintro r ⟨n, hne, ν, htri, hpos, rfl⟩
  exact ⟨n, hne, ν, fun i => (htri i).measure_Iio_zero, fun i => (htri i).isRegular, hpos, rfl⟩

/-- Every ratio in `regularOptToARRatios` is at most `4`. -/
theorem bddAbove_regularOptToARRatios : BddAbove regularOptToARRatios := by
  refine ⟨4, ?_⟩
  rintro r ⟨n, hne, ν, h0, hreg, hpos, rfl⟩
  have hfin := anonymousReserveBenchmark_ne_top_of_isRegular (fun i => (ν i : Measure ℝ)) h0 hreg
  have hARpos : 0 < (anonymousReserveBenchmark (fun i => (ν i : Measure ℝ))).toReal :=
    ENNReal.toReal_pos hpos.ne' hfin
  rw [div_le_iff₀ hARpos]
  exact optimalSupportRevenue_le_four_mul_ar (fun i => (ν i : Measure ℝ)) h0 hreg

/-- Any finite product of nondegenerate triangular laws has strictly positive `AR`. -/
theorem anonymousReserveBenchmark_triLaw_pos {n : ℕ} [Nonempty (Fin n)] (θ : Fin n → TriParam) :
    0 < anonymousReserveBenchmark (fun i => triLaw (θ i)) := by
  let i₀ : Fin n := Classical.arbitrary (Fin n)
  have hv : 0 < (θ i₀).v := (θ i₀).v_pos
  have hr : 0 < (θ i₀).r := (θ i₀).r_pos
  have hacc : 0 < acceptProb (triLaw (θ i₀)) (θ i₀).v := by
    rw [acceptProb_triLaw, ite_eq_right (lt_irrefl _), max_eq_left hv.le]
    positivity
  have hrev_pos : 0 < ∫ v, anonymousReceipt (θ i₀).v v ∂Measure.pi (fun i => triLaw (θ i)) := by
    rw [expectedAnonymousRevenue_eq]
    have hprod_lt : ∏ i, (triLaw (θ i)).real (Iio (θ i₀).v) < 1 := by
      have hi0 : (triLaw (θ i₀)).real (Iio (θ i₀).v) < 1 := by
        rw [real_Iio_eq_one_sub_acceptProb]; linarith
      rw [← Finset.mul_prod_erase univ _ (mem_univ i₀)]
      have hrest : ∏ j ∈ univ.erase i₀, (triLaw (θ j)).real (Iio (θ i₀).v) ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_le_one)
      have hrest0 : 0 ≤ ∏ j ∈ univ.erase i₀, (triLaw (θ j)).real (Iio (θ i₀).v) :=
        Finset.prod_nonneg fun _ _ => measureReal_nonneg
      have hi00 : 0 ≤ (triLaw (θ i₀)).real (Iio (θ i₀).v) := measureReal_nonneg
      nlinarith
    exact mul_pos hv (sub_pos.2 hprod_lt)
  exact (ENNReal.ofReal_pos.2 hrev_pos).trans_le
    ((ofReal_integral_anonymousReceipt_le_benchmark _ hv.le).trans
      (anonymousPricingBenchmark_le_anonymousReserveBenchmark _))

theorem nondegenerateTriangularOptToARRatios_nonempty :
    nondegenerateTriangularOptToARRatios.Nonempty := by
  let θ : Fin 1 → TriParam := fun _ => ⟨1, 1, one_pos, one_pos⟩
  exact ⟨_, 1, inferInstance, θ, anonymousReserveBenchmark_triLaw_pos θ, rfl⟩

theorem finiteTriangularOptToARRatios_nonempty : finiteTriangularOptToARRatios.Nonempty :=
  nondegenerateTriangularOptToARRatios_nonempty.mono nondegenerateTriangular_subset_finite

/-- **Subset inclusion chain:** `sup (nondegenerate) ≤ sup (finite triangular) ≤ sup (regular)`. -/
theorem sSup_nondegenerateTriangular_le_finite :
    sSup nondegenerateTriangularOptToARRatios ≤ sSup finiteTriangularOptToARRatios :=
  csSup_le_csSup (bddAbove_regularOptToARRatios.mono finiteTriangular_subset_regular)
    nondegenerateTriangularOptToARRatios_nonempty nondegenerateTriangular_subset_finite

theorem sSup_finiteTriangularOptToARRatios_le_regular :
    sSup finiteTriangularOptToARRatios ≤ sSup regularOptToARRatios :=
  csSup_le_csSup bddAbove_regularOptToARRatios finiteTriangularOptToARRatios_nonempty
    finiteTriangular_subset_regular

/-- **Universal upper bound `sup (OPT / AR) ≤ 4`** on the regular finite-market frontier. -/
theorem sSup_regularOptToARRatios_le_four : sSup regularOptToARRatios ≤ 4 := by
  refine csSup_le (finiteTriangularOptToARRatios_nonempty.mono finiteTriangular_subset_regular) ?_
  rintro r ⟨n, hne, ν, h0, hreg, hpos, rfl⟩
  have hfin := anonymousReserveBenchmark_ne_top_of_isRegular
    (fun i => (ν i : Measure ℝ)) h0 hreg
  have hARpos : 0 < (anonymousReserveBenchmark (fun i => (ν i : Measure ℝ))).toReal :=
    ENNReal.toReal_pos hpos.ne' hfin
  rw [div_le_iff₀ hARpos]
  exact optimalSupportRevenue_le_four_mul_ar (fun i => (ν i : Measure ℝ)) h0 hreg

/-- **Narrower precise formulation of the open frontier question (motivated by Jin–Lu–Tang–Xiao
2020, §5 Remark 4 & Table 2):** while Remark 4 speaks of the worst case being "reached by a
triangular instance" (and Theorem 3 uses `TRI(∞)` directly, approximated as a limiting family by
finite `TRI(N, 1/N)`), this `Prop` states equality of suprema
`sSup finiteTriangularOptToARRatios = sSup regularOptToARRatios` over finite markets with
`0 < AR`, where the regular class allows unbounded regular laws (including `TRI(∞)`) and the
finite triangular subclass comprises `triLaw θ` and `Measure.dirac v` (`v ≥ 0`) without `TRI(∞)`
as an individual member. Stated as a `Prop`, never assumed. -/
def TriangularARExtremalityConjecture : Prop :=
  sSup finiteTriangularOptToARRatios = sSup regularOptToARRatios

end MathlibExt.GameTheory.MechanismDesign.TriangularFrontier
