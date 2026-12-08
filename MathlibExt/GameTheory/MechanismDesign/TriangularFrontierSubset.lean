/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundSupport
public import MathlibExt.GameTheory.MechanismDesign.PersonalizedReserveRegular
public import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.ReserveTail
public import MathlibExt.GameTheory.MechanismDesign.TriangularOptimalAuction
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Finite-market OPT/AR ratio classes and the triangular subclasses

Jin, Lu, Tang and Xiao (*SIAM J. Comput.* 49(5) (2020); arXiv:1804.00480v2, §5, Remark 4) ask
whether, among finite markets of independent (not necessarily identical) regular buyers, the worst
ratio of the optimal revenue `OPT` to the anonymous-reserve revenue `AR` is already reached by
triangular buyers. This file defines the ratio classes, proves inclusions between them and a
nonsharp upper bound `4`, and states the question as a `Prop`
(`TriangularARExtremalityConjecture`). Nothing here proves or assumes it.

## Dated literature status

Jin, Lu, Tang and Xiao's Table 2 lists the asymmetric regular `OPT` vs `AR` ratio as
`[2.1596, C*]`. The lower entry is a numerical value printed to four decimal places for the
four-buyer instance of their Theorem 3, not an exact bound. The upper entry `C*` is the constant of
Jin, Lu, Qi, Tang and Xiao (arXiv:1811.00763), defined in this library as
`AnonymousPricingConstant.cStar` and enclosed by `2.620155 ≤ C* < 2.620165`
(`AnonymousPricingConstantCertificate`). The ratio bound `≤ C*` itself is not proved in this
module. In that paper (§1), in Jin, Lu, Qi, Tang and Xiao (*ACM SIGecom Exchanges* 17(2),
Oct. 2019, §4) and in Feng and Jin (arXiv:2411.03583v1, Nov. 2024, §1.1), the tight value is
reported as open. This is the status in those sources only; no later literature is claimed to have
been checked.

## Definitions

* `optimalSupportRevenueSet ν` is the set of signed total-payment integrals
  `∫ t, ∑ i, x t i ∂(Measure.pi ν)` of the mechanisms `(p, x)` that are
  `SingleItemPricing.IsSupportAdmissible ν S p x` for some carriers `S`. It is defined for
  arbitrary measures `ν i`. These integrals are expected revenues only when every `ν i` is a
  probability measure. `IsSupportAdmissible` (in `TriangularOptimalAuction`) asks for:
  - carriers of full measure, `ν i (S i)ᶜ = 0`;
  - measurable allocations with `0 ≤ p t i` and `∑ i, p t i ≤ 1` at every profile;
  - jointly integrable payments, whose slices at every report `s ∈ S i` are integrable
    (`HasIntegrableReportSlices`);
  - incentive constraints for true types `t ∈ S i` against reports `s ∈ S i`;
  - interim individual rationality on `S i`.
* `optimalSupportRevenue ν` is the real `sSup` of that set. By the convention of `Real.sSup`, it is
  `0` when the set is empty or unbounded above. The definition does not assert that any mechanism
  attains it. For finitely many regular probability laws on `[0, ∞)` the set is nonempty and
  bounded above (see `optimalSupportRevenue_le_four_mul_ar`), so the `sSup` is a least upper bound.
* The ratio classes `regularOptToARRatios`, `finiteTriangularOptToARRatios` and
  `nondegenerateTriangularOptToARRatios` collect `optimalSupportRevenue ν / AR.toReal` over a
  number `n ≥ 1` of buyers (`Nonempty (Fin n)`) with independent laws, and require `0 < AR` in
  `ℝ≥0∞`:
  - **regular class:** probability laws `ν i` on `[0, ∞)` with `IsRegular (ν i)`. Unbounded laws
    are admitted, for instance `triangularInfLaw` (`TRI(∞)`, CDF `t / (t + 1)`), which is regular
    (`isRegular_triangularInfLaw`);
  - **finite triangular class:** every `ν i` satisfies `IsFiniteTriangularLaw` (in
    `FiniteTriangularLaw`), meaning it is a nondegenerate `triLaw θ` (top `v > 0`, top mass in
    `(0, 1)`) or a point mass `Measure.dirac v` with `v ≥ 0`. `TRI(∞)` is not such a law;
  - **nondegenerate class:** every `ν i` is a `triLaw (θ i)`.

  For regular laws `AR < ⊤` (`SingleItemPricing.anonymousReserveBenchmark_lt_top_of_isRegular`), so
  the denominator `AR.toReal` is positive and finite.

## Results

* `anonymousPricingBenchmark_ne_top_of_isRegular`: `AP` is finite for regular probability laws on
  `[0, ∞)`. For `AR`, with at least one buyer, this module uses `main`'s
  `SingleItemPricing.anonymousReserveBenchmark_lt_top_of_isRegular`.
* `anonymousPricingBenchmark_le_ofReal_optimalSupportRevenue`: `AP ≤ OPT` in `ℝ≥0∞`, because each
  common price `p ≥ 0` is the mechanism `sequentialPostedPrice 1 (fun _ => p)`.
* `optimalSupportRevenue_le_four_mul_ar`: `OPT ≤ 4 · AR`. This uses
  `integral_sum_payment_le_four_mul_of_anonymous_le_of_isRegular_support_of_slices`
  (`AnonymousPricingOptimalBoundSupport`) and
  `SingleItemPricing.anonymousPricingBenchmark_le_anonymousReserveBenchmark`
  (`SingleItemLowerBounds.ReserveTail`; `AP ≤ AR` for all marginal measures and at least one
  buyer, with no probability or integrability hypothesis). The factor `4` is a proved but nonsharp
  bound, weaker than the literature value `C*` above.
* `optimalSupportRevenue_finiteTriangular_eq`: on any finite product of finite triangular laws,
  `optimalSupportRevenue` equals the revenue of posting the tops in nonincreasing order. This is
  Jin, Lu, Tang and Xiao's Lemma 1 as formalized in `TriangularOptimalAuction`.
* `nondegenerateTriangular_subset_finite` and `finiteTriangular_subset_regular`: the class
  inclusions. They follow from the definitions, because finite triangular laws are regular laws on
  `[0, ∞)`; they are not quoted from the sources.
* Nonemptiness, and the bound `≤ 4` on every ratio (`bddAbove_regularOptToARRatios`). From these:
  `sSup_nondegenerateTriangular_le_finite`, `sSup_finiteTriangularOptToARRatios_le_regular` and
  `sSup_regularOptToARRatios_le_four`.

`TriangularARExtremalityConjecture` asks for equality of the suprema of the finite triangular and
the regular classes. This is equality of suprema only: it asks for no single attaining market.
Jin, Lu, Tang and Xiao's Theorem 3 instance includes `TRI(∞)`, the limit of `TRI(N, 1/N)`, which
lies in the regular class but not in the finite triangular class.

`TriangularARExtremalityConjecture` is therefore a variant of the question of Jin, Lu, Tang and
Xiao (*SIAM J. Comput.* 49(5) (2020); arXiv:1804.00480v2, §5, Remark 4), not that question itself:
their triangular instances include `TRI(∞)`, while the finite triangular class excludes it. The
`Prop` is neither proved nor assumed in this library.
-/

@[expose] public section

open MeasureTheory Set Finset
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.TriangularFrontier

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-! ### Support-admissible optimal revenue and benchmark bounds -/

/-- The set of total-payment integrals `∫ t, ∑ i, x t i ∂(Measure.pi ν)` of the mechanisms
`(p, x)` that are `SingleItemPricing.IsSupportAdmissible ν S p x` for some carriers `S`. -/
def optimalSupportRevenueSet {n : ℕ} (ν : Fin n → Measure ℝ) : Set ℝ :=
  {R | ∃ S p x, IsSupportAdmissible ν S p x ∧ ∫ t, ∑ i, x t i ∂Measure.pi ν = R}

/-- The real `sSup` of `optimalSupportRevenueSet ν`. -/
noncomputable def optimalSupportRevenue {n : ℕ} (ν : Fin n → Measure ℝ) : ℝ :=
  sSup (optimalSupportRevenueSet ν)

/-- On any finite product of finite triangular laws, `optimalSupportRevenue` equals the revenue of
posting the tops in nonincreasing order, from `isGreatest_finiteTriangular_supportOptimalRevenue`
(Jin, Lu, Tang and Xiao, *SIAM J. Comput.* 49(5) (2020), 927–958; arXiv:1804.00480v2, Lemma 1). -/
theorem optimalSupportRevenue_finiteTriangular_eq {n : ℕ} (ν : Fin n → Measure ℝ)
    {v q : Fin n → ℝ} (h : ∀ i, IsFiniteTriangularLawWith (ν i) (v i) (q i))
    {σ : Equiv.Perm (Fin n)} (hdesc : Antitone (v ∘ σ)) :
    optimalSupportRevenue ν = sequentialPostedPriceRevenue ν σ v :=
  (isGreatest_finiteTriangular_supportOptimalRevenue ν h hdesc).csSup_eq

/-- For probability laws on `[0, ∞)`, the expected receipt of every common price `p ≥ 0` is the
revenue of a support-admissible mechanism (`sequentialPostedPrice 1 (fun _ => p)` on the carriers
`[0, ∞)`). -/
theorem expectedAnonymousRevenue_mem_optimalSupportRevenueSet {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0) {p : ℝ} (hp : 0 ≤ p) :
    (∫ v, anonymousReceipt p v ∂Measure.pi ν) ∈ optimalSupportRevenueSet ν :=
  ⟨fun _ => Ici 0, (sequentialPostedPrice 1 (fun _ => p)).alloc,
    (sequentialPostedPrice 1 (fun _ => p)).pay,
    sequentialPostedPrice_isSupportAdmissible ν h0 1 (fun _ => hp),
    sequentialPostedPriceRevenue_const ν 1 p⟩

/-- For regular probability laws on `[0, ∞)`, `anonymousPricingBenchmark` is finite. -/
theorem anonymousPricingBenchmark_ne_top_of_isRegular {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (ν i)) :
    anonymousPricingBenchmark ν ≠ ⊤ :=
  ((anonymousPricingBenchmark_lt_top_iff ν).2
    (bddAbove_expectedAnonymousRevenue_of_isRegular ν h0 hreg)).ne

/-- **`OPT ≤ 4 · AR`** for at least one buyer and regular probability laws on `[0, ∞)`. The set of
revenues is nonempty and bounded above by `4 · AR`, so the `sSup` is a least upper bound. -/
theorem optimalSupportRevenue_le_four_mul_ar {n : ℕ} [Nonempty (Fin n)] (ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (ν i)) :
    optimalSupportRevenue ν ≤ 4 * (anonymousReserveBenchmark ν).toReal := by
  have hAR_ne := (SingleItemPricing.anonymousReserveBenchmark_lt_top_of_isRegular ν h0 hreg).ne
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

/-- **`AP ≤ OPT` in `ℝ≥0∞`** for at least one buyer and regular probability laws on `[0, ∞)`:
every common price `p ≥ 0` is implemented by `sequentialPostedPrice 1 (fun _ => p)`. -/
theorem anonymousPricingBenchmark_le_ofReal_optimalSupportRevenue {n : ℕ} [Nonempty (Fin n)]
    (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (ν i)) :
    anonymousPricingBenchmark ν ≤ ENNReal.ofReal (optimalSupportRevenue ν) := by
  have hAR_ne := (SingleItemPricing.anonymousReserveBenchmark_lt_top_of_isRegular ν h0 hreg).ne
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

/-- The set of ratios `optimalSupportRevenue ν / (anonymousReserveBenchmark ν).toReal` over
`n ≥ 1` buyers whose laws `ν i` are regular probability laws on `[0, ∞)`, not necessarily
identical, with `0 < anonymousReserveBenchmark ν`. -/
def regularOptToARRatios : Set ℝ :=
  {r | ∃ (n : ℕ) (_ : Nonempty (Fin n)) (ν : Fin n → ProbabilityMeasure ℝ),
    (∀ i, (ν i : Measure ℝ) (Iio 0) = 0) ∧
    (∀ i, IsRegular (ν i : Measure ℝ)) ∧
    0 < anonymousReserveBenchmark (fun i => (ν i : Measure ℝ)) ∧
    r = optimalSupportRevenue (fun i => (ν i : Measure ℝ)) /
      (anonymousReserveBenchmark (fun i => (ν i : Measure ℝ))).toReal}

/-- `OPT / AR` ratios over `n ≥ 1` independent buyers whose laws are finite triangular
(`SingleItemPricing.IsFiniteTriangularLaw`: a nondegenerate `triLaw θ` or a point mass
`Measure.dirac v`, `v ≥ 0`), with `0 < AR`. -/
def finiteTriangularOptToARRatios : Set ℝ :=
  {r | ∃ (n : ℕ) (_ : Nonempty (Fin n)) (ν : Fin n → ProbabilityMeasure ℝ),
    (∀ i, IsFiniteTriangularLaw (ν i : Measure ℝ)) ∧
    0 < anonymousReserveBenchmark (fun i => (ν i : Measure ℝ)) ∧
    r = optimalSupportRevenue (fun i => (ν i : Measure ℝ)) /
      (anonymousReserveBenchmark (fun i => (ν i : Measure ℝ))).toReal}

/-- `OPT / AR` ratios over `n ≥ 1` independent buyers with nondegenerate triangular laws
`triLaw (θ i)` (top `v > 0`, top mass in `(0, 1)`), with `0 < AR`. -/
def nondegenerateTriangularOptToARRatios : Set ℝ :=
  {r | ∃ (n : ℕ) (_ : Nonempty (Fin n)) (θ : Fin n → TriParam),
    0 < anonymousReserveBenchmark (fun i => triLaw (θ i)) ∧
    r = optimalSupportRevenue (fun i => triLaw (θ i)) /
      (anonymousReserveBenchmark (fun i => triLaw (θ i))).toReal}

/-- Every ratio of the nondegenerate triangular class lies in the finite triangular class. -/
theorem nondegenerateTriangular_subset_finite :
    nondegenerateTriangularOptToARRatios ⊆ finiteTriangularOptToARRatios := by
  rintro r ⟨n, hne, θ, hpos, rfl⟩
  exact ⟨n, hne, fun i => ⟨triLaw (θ i), inferInstance⟩,
    fun i => (IsFiniteTriangularLawWith.tri (θ i)).isFiniteTriangularLaw, hpos, rfl⟩

/-- Every ratio of the finite triangular class lies in the regular class. -/
theorem finiteTriangular_subset_regular :
    finiteTriangularOptToARRatios ⊆ regularOptToARRatios := by
  rintro r ⟨n, hne, ν, htri, hpos, rfl⟩
  exact ⟨n, hne, ν, fun i => (htri i).measure_Iio_zero, fun i => (htri i).isRegular, hpos, rfl⟩

/-- Every ratio in `regularOptToARRatios` is at most `4`
(`optimalSupportRevenue_le_four_mul_ar`). -/
theorem bddAbove_regularOptToARRatios : BddAbove regularOptToARRatios := by
  refine ⟨4, ?_⟩
  rintro r ⟨n, hne, ν, h0, hreg, hpos, rfl⟩
  have hfin :=
    (SingleItemPricing.anonymousReserveBenchmark_lt_top_of_isRegular (fun i => (ν i : Measure ℝ))
      h0 hreg).ne
  have hARpos : 0 < (anonymousReserveBenchmark (fun i => (ν i : Measure ℝ))).toReal :=
    ENNReal.toReal_pos hpos.ne' hfin
  rw [div_le_iff₀ hARpos]
  exact optimalSupportRevenue_le_four_mul_ar (fun i => (ν i : Measure ℝ)) h0 hreg

/-- For at least one buyer, a product of nondegenerate triangular laws has positive `AR`. -/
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

/-- The nondegenerate triangular class is nonempty. -/
theorem nondegenerateTriangularOptToARRatios_nonempty :
    nondegenerateTriangularOptToARRatios.Nonempty := by
  let θ : Fin 1 → TriParam := fun _ => ⟨1, 1, one_pos, one_pos⟩
  exact ⟨_, 1, inferInstance, θ, anonymousReserveBenchmark_triLaw_pos θ, rfl⟩

/-- The finite triangular class is nonempty. -/
theorem finiteTriangularOptToARRatios_nonempty : finiteTriangularOptToARRatios.Nonempty :=
  nondegenerateTriangularOptToARRatios_nonempty.mono nondegenerateTriangular_subset_finite

/-- `sSup` of the nondegenerate class is at most that of the finite triangular class. -/
theorem sSup_nondegenerateTriangular_le_finite :
    sSup nondegenerateTriangularOptToARRatios ≤ sSup finiteTriangularOptToARRatios :=
  csSup_le_csSup (bddAbove_regularOptToARRatios.mono finiteTriangular_subset_regular)
    nondegenerateTriangularOptToARRatios_nonempty nondegenerateTriangular_subset_finite

/-- `sSup` of the finite triangular class is at most that of the regular class. -/
theorem sSup_finiteTriangularOptToARRatios_le_regular :
    sSup finiteTriangularOptToARRatios ≤ sSup regularOptToARRatios :=
  csSup_le_csSup bddAbove_regularOptToARRatios finiteTriangularOptToARRatios_nonempty
    finiteTriangular_subset_regular

/-- **`sSup (OPT / AR) ≤ 4`** over the regular class `regularOptToARRatios` (ratios `OPT / AR` over
`n ≥ 1` independent buyers with regular probability laws on `[0, ∞)` and `0 < AR`). -/
theorem sSup_regularOptToARRatios_le_four : sSup regularOptToARRatios ≤ 4 := by
  refine csSup_le (finiteTriangularOptToARRatios_nonempty.mono finiteTriangular_subset_regular) ?_
  rintro r ⟨n, hne, ν, h0, hreg, hpos, rfl⟩
  have hfin := (SingleItemPricing.anonymousReserveBenchmark_lt_top_of_isRegular
    (fun i => (ν i : Measure ℝ)) h0 hreg).ne
  have hARpos : 0 < (anonymousReserveBenchmark (fun i => (ν i : Measure ℝ))).toReal :=
    ENNReal.toReal_pos hpos.ne' hfin
  rw [div_le_iff₀ hARpos]
  exact optimalSupportRevenue_le_four_mul_ar (fun i => (ν i : Measure ℝ)) h0 hreg

/-- **The statement that the finite triangular and regular OPT/AR suprema are equal.**
The supremum of `OPT / AR` over the finite triangular class `finiteTriangularOptToARRatios`
equals that over the regular class `regularOptToARRatios`.

This is equality of suprema and asks for no single attaining market; the finite triangular class
excludes `TRI(∞)`. Jin, Lu, Tang and Xiao (arXiv:1804.00480v2, §5, Remark 4) conjecture "that the
worst case of the Myerson Auction vs. Anonymous Reserve problem is reached by a triangular
instance", and their triangular instances include `TRI(∞)`. Jin, Lu, Qi, Tang and Xiao
(arXiv:1811.00763v1, 2 November 2018, §1) write of the ratio of Myerson Auction to the
second-price auction with anonymous reserve: "Whether our upper bound of
$\mathcal{C}^{*}\approx 2.62$ is tight or not remains unknown." The source is an unrefereed
preprint.

Sources: Yaonan Jin, Pinyan Lu, Zhihao Gavin Tang and Tao Xiao, "Tight Revenue Gaps among Simple
Mechanisms", SIAM J. Comput. 49(5) (2020), arXiv:1804.00480v2, §5, Remark 4; Yaonan Jin, Pinyan
Lu, Qi Qi, Zhihao Gavin Tang and Tao Xiao, "Tight Approximation Ratio of Anonymous Pricing",
arXiv:1811.00763v1, §1. -/
def TriangularARExtremalityConjecture : Prop :=
  sSup finiteTriangularOptToARRatios = sSup regularOptToARRatios

end MathlibExt.GameTheory.MechanismDesign.TriangularFrontier
