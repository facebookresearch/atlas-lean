/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.FiniteTriangularLaw
public import MathlibExt.GameTheory.MechanismDesign.SequentialPostedPriceRevenue
public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Optimal auctions on independent finite triangular laws equal sequential posted prices

Jin, Lu, Tang and Xiao ("Tight revenue gaps among simple mechanisms", *SIAM J. Comput.* 49(5)
(2020), 927–958; arXiv:1804.00480v2, §2.1 (triangular laws and `TRI(∞)`), §2.2 Lemma 1, proved
in Appendix B) show that for independent buyers with finite-parameter triangular value laws
`TRI(vᵢ, qᵢ)` (parameterized here for `qᵢ ∈ (0, 1]` via `triLaw θ` and point masses
`Measure.dirac vᵢ` with `vᵢ ≥ 0`; the source's range `qᵢ ∈ [0, 1]` includes `qᵢ = 0`, where its
formula for `vᵢ > 0` is `1` on `(0, vᵢ)` and `0 / 0` at `0`. Right continuity gives a point mass
at `0`, modeled as `Measure.dirac 0` rather than a literal `qᵢ = 0` parameter) ordered by
descending top value `v₁ ≥ v₂ ≥ ⋯ ≥ vₙ`, the optimal expected revenue equals the expected
revenue of posting `vᵢ` to each buyer `i` in descending order:

  `OPT = SPM = ∑ k, v (σ k) * q (σ k) * ∏_{j < k} (1 - q (σ j))`.

The source states the identity for buyers already indexed in descending order and proves it in
Appendix B for finite tops. Here the revenue of posting the tops is computed for every order
(`sequentialPostedPriceRevenue_finiteTriangular`), the upper bounds and the attained maxima are
stated for every order `σ` with `v ∘ σ` nonincreasing, including orders that break ties among equal
tops differently, and the mechanism classes below make the source's notion of an optimal mechanism
precise.

## Mechanism classes

We prove the upper bound directly for the support-admissible class `IsSupportAdmissible ν S p x`
(jointly measurable ex-post feasible allocations `0 ≤ p t i`, `∑ i, p t i ≤ 1`, jointly
integrable payments with `HasIntegrableReportSlices` on a carrier `S i` of `ν i`, and BIC and
interim IR on `S i`; signed payments allowed), and deduce the result for the almost-everywhere
nonnegative-report class `IsBayesianAdmissible ν p x` via
`IsBayesianAdmissible.exists_isSupportAdmissible`.

Because `sequentialPostedPrice σ v` belongs to both classes, descending-top sequential posted
prices attain the exact maximum (`isGreatest_finiteTriangular_supportOptimalRevenue`,
`isGreatest_finiteTriangular_optimalRevenue`) and the sequential posted-price benchmark
(`sequentialPostedPriceBenchmark_finiteTriangular`), independent of how ties among equal top
values are broken (`sequentialPostedPriceRevenue_descending_eq`).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.GameTheory.MechanismDesign.SingleParameter

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-! ### Mechanism admissibility classes -/

/-- **Support-admissible single-item direct mechanism** on carriers `S i` of independent
marginal laws `ν i`. Jointly measurable ex-post feasible allocations (`0 ≤ p t i`,
`∑ i, p t i ≤ 1`), jointly integrable payments with `HasIntegrableReportSlices` on `S`, and
BIC and interim IR on `S i`. Signed payments are allowed. -/
structure IsSupportAdmissible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : ι → Measure ℝ) (S : ι → Set ℝ) (p x : (ι → ℝ) → ι → ℝ) : Prop where
  carrier : ∀ i, ν i (S i)ᶜ = 0
  measurable_alloc : ∀ i, Measurable fun t => p t i
  alloc_nonneg : ∀ t i, 0 ≤ p t i
  alloc_sum_le_one : ∀ t, ∑ i, p t i ≤ 1
  integrable_pay : ∀ i, Integrable (fun t => x t i) (Measure.pi ν)
  integrable_pay_slices : HasIntegrableReportSlices (Measure.pi ν) x S
  bic_support : ∀ i, ∀ s ∈ S i, ∀ t ∈ S i,
    t * interimAlloc (Measure.pi ν) p i s - interimPayment (Measure.pi ν) x i s ≤
      truthfulUtility (interimAlloc (Measure.pi ν) p i) (interimPayment (Measure.pi ν) x i) t
  ir_support : ∀ i, ∀ t ∈ S i,
    0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i) (interimPayment (Measure.pi ν) x i) t

theorem IsSupportAdmissible.alloc_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : ι → Measure ℝ} {S : ι → Set ℝ} {p x : (ι → ℝ) → ι → ℝ}
    (hM : IsSupportAdmissible ν S p x) (t : ι → ℝ) (i : ι) : p t i ∈ Icc (0 : ℝ) 1 :=
  ⟨hM.alloc_nonneg t i,
    (Finset.single_le_sum (fun j _ => hM.alloc_nonneg t j) (Finset.mem_univ i)).trans
      (hM.alloc_sum_le_one t)⟩

/-- **Bayesian admissible single-item direct mechanism** under independent marginal laws `ν`.
Ex-post feasible jointly measurable allocations, jointly integrable payments with integrable
report slices on `[0, ∞)`, Bayesian incentive compatibility at `ν i`-almost every type against
every nonnegative report, and interim individual rationality at `ν i`-almost every type.
Signed payments are allowed. -/
structure IsBayesianAdmissible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : ι → Measure ℝ) (p x : (ι → ℝ) → ι → ℝ) : Prop where
  measurable_alloc : ∀ i, Measurable fun t => p t i
  alloc_nonneg : ∀ t i, 0 ≤ p t i
  alloc_sum_le_one : ∀ t, ∑ i, p t i ≤ 1
  integrable_pay : ∀ i, Integrable (fun t => x t i) (Measure.pi ν)
  integrable_pay_slices : HasIntegrableReportSlices (Measure.pi ν) x (fun _ => Ici 0)
  bic : ∀ i, ∀ᵐ t ∂(ν i), ∀ s, 0 ≤ s →
    t * interimAlloc (Measure.pi ν) p i s - interimPayment (Measure.pi ν) x i s ≤
      truthfulUtility (interimAlloc (Measure.pi ν) p i) (interimPayment (Measure.pi ν) x i) t
  interim_ir : ∀ i, ∀ᵐ t ∂(ν i),
    0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i) (interimPayment (Measure.pi ν) x i) t

theorem IsBayesianAdmissible.alloc_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : ι → Measure ℝ} {p x : (ι → ℝ) → ι → ℝ} (hM : IsBayesianAdmissible ν p x)
    (t : ι → ℝ) (i : ι) : p t i ∈ Icc (0 : ℝ) 1 :=
  ⟨hM.alloc_nonneg t i,
    (Finset.single_le_sum (fun j _ => hM.alloc_nonneg t j) (Finset.mem_univ i)).trans
      (hM.alloc_sum_le_one t)⟩

/-- **A Bayesian-admissible mechanism is support-admissible on some carrier.** For marginal laws
`ν i` with `ν i (Iio 0) = 0` and a mechanism with `IsBayesianAdmissible ν p x`, there is a carrier
family `S` with `IsSupportAdmissible ν S p x`. The proof takes `S i` to be the nonnegative types at
which the incentive and participation conditions of `IsBayesianAdmissible` hold; the statement does
not say which carrier. -/
theorem IsBayesianAdmissible.exists_isSupportAdmissible {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : ι → Measure ℝ} (h0 : ∀ i, ν i (Iio 0) = 0) {p x : (ι → ℝ) → ι → ℝ}
    (hM : IsBayesianAdmissible ν p x) :
    ∃ S : ι → Set ℝ, IsSupportAdmissible ν S p x := by
  let S : ι → Set ℝ := fun i =>
    {t | 0 ≤ t ∧
      (∀ s, 0 ≤ s →
        t * interimAlloc (Measure.pi ν) p i s - interimPayment (Measure.pi ν) x i s ≤
          truthfulUtility (interimAlloc (Measure.pi ν) p i)
            (interimPayment (Measure.pi ν) x i) t) ∧
      0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
            (interimPayment (Measure.pi ν) x i) t}
  refine ⟨S, ⟨fun i => ?_, hM.measurable_alloc, hM.alloc_nonneg, hM.alloc_sum_le_one,
    hM.integrable_pay, fun i s hs => hM.integrable_pay_slices i s hs.1,
    fun i s hs t ht => ht.2.1 s hs.1, fun i t ht => ht.2.2⟩⟩
  have hpos : ∀ᵐ t ∂(ν i), 0 ≤ t := by
    rw [ae_iff]
    have : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext; simp
    rw [this]; exact h0 i
  have hmem : ∀ᵐ t ∂(ν i), t ∈ S i := by
    filter_upwards [hpos, hM.bic i, hM.interim_ir i] with t h1 h2 h3
    exact ⟨h1, h2, h3⟩
  exact ae_iff.1 hmem

/-- Every sequential posted-price mechanism with nonnegative prices is `IsSupportAdmissible` on
`[0, ∞)` under any finite family of independent nonnegative probability laws. -/
theorem sequentialPostedPrice_isSupportAdmissible {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0)
    (σ : Equiv.Perm (Fin n)) {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) :
    IsSupportAdmissible ν (fun _ => Ici 0)
      (sequentialPostedPrice σ r).alloc (sequentialPostedPrice σ r).pay := by
  have halloc_meas : ∀ i, Measurable fun t => (sequentialPostedPrice σ r).alloc t i := fun i => by
    have heq : (fun t => (sequentialPostedPrice σ r).alloc t i) =
        {t | IsFirstAcceptor σ r t i}.indicator fun _ => (1 : ℝ) := by
      classical
      funext t
      rw [sequentialPostedPrice_alloc]
      by_cases h : IsFirstAcceptor σ r t i
      · rw [ite_eq_left h, Set.indicator_of_mem (show t ∈ {t | IsFirstAcceptor σ r t i} from h)]
      · rw [ite_eq_right h,
          Set.indicator_of_notMem (show t ∉ {t | IsFirstAcceptor σ r t i} from h)]
    rw [heq]
    exact measurable_const.indicator (measurableSet_setOf_isFirstAcceptor σ r i)
  have hpay_meas : ∀ i, Measurable fun t => (sequentialPostedPrice σ r).pay t i :=
    measurable_sequentialPostedPrice_pay σ r
  have hpay_bdd : ∀ t i, |(sequentialPostedPrice σ r).pay t i| ≤ ∑ j, r j := fun t i => by
    classical
    rw [sequentialPostedPrice_pay]
    split_ifs
    · rw [abs_of_nonneg (hr i)]
      exact Finset.single_le_sum (fun j _ => hr j) (Finset.mem_univ i)
    · simpa using Finset.sum_nonneg fun j _ => hr j
  have hslices : HasIntegrableReportSlices (Measure.pi ν) (sequentialPostedPrice σ r).pay
      (fun _ => Ici 0) :=
    hasIntegrableReportSlices_of_bounded hpay_meas hpay_bdd _
  have halloc_mem : ∀ t i, (sequentialPostedPrice σ r).alloc t i ∈ Icc (0 : ℝ) 1 := fun t i => by
    have hmem := sequentialPostedPrice_alloc_mem σ r t
    exact ⟨hmem.1 i,
      (Finset.single_le_sum (fun j _ => hmem.1 j) (Finset.mem_univ i)).trans hmem.2⟩
  have hae_coord : ∀ i, ∀ᵐ s ∂(ν i), 0 ≤ s := fun i => by
    rw [ae_iff]
    have : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext; simp
    rw [this]; exact h0 i
  have hae_pi : ∀ᵐ b ∂(Measure.pi ν), ∀ j, 0 ≤ b j := by
    rw [ae_all_iff]
    intro j
    have hmp := measurePreserving_eval ν j
    have hν := hae_coord j
    rw [← hmp.map_eq] at hν
    exact (ae_map_iff hmp.measurable.aemeasurable measurableSet_Ici).mp hν
  refine ⟨fun i => by simpa [compl_Ici] using h0 i, halloc_meas,
    fun t i => (sequentialPostedPrice_alloc_mem σ r t).1 i,
    fun t => (sequentialPostedPrice_alloc_mem σ r t).2,
    integrable_sequentialPostedPrice_pay ν σ r, hslices, ?_, ?_⟩
  · intro i s hs t ht
    have hia_s := integrable_allocSlice (μ := Measure.pi ν) halloc_meas halloc_mem i s
    have hia_t := integrable_allocSlice (μ := Measure.pi ν) halloc_meas halloc_mem i t
    have hip_s := hslices i s hs
    have hip_t := hslices i t ht
    have hutil_s : t * interimAlloc (Measure.pi ν) (sequentialPostedPrice σ r).alloc i s -
        interimPayment (Measure.pi ν) (sequentialPostedPrice σ r).pay i s =
        ∫ b, (sequentialPostedPrice σ r).utility i t (Function.update b i s) ∂(Measure.pi ν) := by
      unfold interimAlloc interimPayment QuasilinearMechanism.utility
      rw [integral_sub (hia_s.const_mul t) hip_s, integral_const_mul]
    have hutil_t : truthfulUtility (interimAlloc (Measure.pi ν) (sequentialPostedPrice σ r).alloc i)
        (interimPayment (Measure.pi ν) (sequentialPostedPrice σ r).pay i) t =
        ∫ b, (sequentialPostedPrice σ r).utility i t (Function.update b i t) ∂(Measure.pi ν) := by
      unfold truthfulUtility interimAlloc interimPayment QuasilinearMechanism.utility
      rw [integral_sub (hia_t.const_mul t) hip_t, integral_const_mul]
    rw [hutil_s, hutil_t]
    refine integral_mono_ae ((hia_s.const_mul t).sub hip_s) ((hia_t.const_mul t).sub hip_t) ?_
    filter_upwards [hae_pi] with b hb
    exact sequentialPostedPrice_isDSIC σ r i t s b ht hs hb
  · intro i t ht
    have hia_t := integrable_allocSlice (μ := Measure.pi ν) halloc_meas halloc_mem i t
    have hip_t := hslices i t ht
    have hutil_t : truthfulUtility (interimAlloc (Measure.pi ν) (sequentialPostedPrice σ r).alloc i)
        (interimPayment (Measure.pi ν) (sequentialPostedPrice σ r).pay i) t =
        ∫ b, (sequentialPostedPrice σ r).utility i t (Function.update b i t) ∂(Measure.pi ν) := by
      unfold truthfulUtility interimAlloc interimPayment QuasilinearMechanism.utility
      rw [integral_sub (hia_t.const_mul t) hip_t, integral_const_mul]
    rw [hutil_t]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hae_pi] with b hb
    exact sequentialPostedPrice_isIndividuallyRational σ r i t b ht hb

/-- Every sequential posted-price mechanism with nonnegative prices is `IsBayesianAdmissible`
under any finite family of independent nonnegative probability laws. -/
theorem sequentialPostedPrice_isBayesianAdmissible {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0)
    (σ : Equiv.Perm (Fin n)) {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) :
    IsBayesianAdmissible ν (sequentialPostedPrice σ r).alloc (sequentialPostedPrice σ r).pay := by
  have hS := sequentialPostedPrice_isSupportAdmissible ν h0 σ hr
  have hae : ∀ i, ∀ᵐ t ∂(ν i), 0 ≤ t := fun i => by
    rw [ae_iff]
    have : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext; simp
    rw [this]; exact h0 i
  refine ⟨hS.measurable_alloc, hS.alloc_nonneg, hS.alloc_sum_le_one, hS.integrable_pay,
    hS.integrable_pay_slices, fun i => ?_, fun i => ?_⟩
  · filter_upwards [hae i] with t ht s hs
    exact hS.bic_support i s hs t ht
  · filter_upwards [hae i] with t ht
    exact hS.ir_support i t ht

/-! ### Descending order, pointwise dominance, tie invariance, and closed-form SPM -/

/-- **The stable descending order of `v`.** `descendingOrder v` is `Tuple.sort (fun i => -v i)`:
`v ∘ descendingOrder v` is nonincreasing (`antitone_comp_descendingOrder`), and buyers with equal
values keep their index order, since `Tuple.sort` is stable (`Tuple.isStable_sort`). Other orders
`σ` with `v ∘ σ` nonincreasing differ from it only among equal values; the results below hold for
each of them. -/
noncomputable def descendingOrder {n : ℕ} (v : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  Tuple.sort fun i => -v i

/-- **The stable descending order is descending.** For every `v : Fin n → ℝ`,
`v ∘ descendingOrder v` is nonincreasing. -/
theorem antitone_comp_descendingOrder {n : ℕ} (v : Fin n → ℝ) :
    Antitone (v ∘ descendingOrder v) := by
  intro j k hjk
  have h := Tuple.monotone_sort (fun i => -v i) hjk
  simp only [Function.comp_apply, descendingOrder] at h ⊢
  linarith

/-- **Top-indicator welfare is at most the descending posted-price payment.** For a nonnegative
price vector `v`, an order `σ` with `v ∘ σ` nonincreasing, a bid profile `t` and a feasible
allocation `q` (`0 ≤ q i`, `∑ i, q i ≤ 1`),
`∑ i, (if v i ≤ t i then v i else 0) * q i ≤ ∑ i, (sequentialPostedPrice σ v).pay t i`, also when
several buyers share a price. The left side counts `v i` only for a buyer whose bid reaches `v i`;
it is not the welfare `∑ i, t i * q i`. -/
theorem sum_topIndicator_mul_le_descendingSPM {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i)
    {σ : Equiv.Perm (Fin n)} (hdesc : Antitone (v ∘ σ)) {t q : Fin n → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i ≤ 1) :
    ∑ i, (if v i ≤ t i then v i else 0) * q i ≤
      ∑ i, (sequentialPostedPrice σ v).pay t i := by
  by_cases hex : ∃ i, v i ≤ t i
  · obtain ⟨w, hw⟩ := (exists_isFirstAcceptor_iff σ v t).mpr hex
    rw [sum_pay_sequentialPostedPrice_of_isFirstAcceptor σ hw]
    have hle : ∀ i, (if v i ≤ t i then v i else 0) ≤ v w := by
      intro i
      split_ifs with hi
      · have hpos : σ.symm w ≤ σ.symm i := by
          by_contra hlt
          push Not at hlt
          exact absurd hi (not_le_of_gt (hw.2 i hlt))
        have hcomp := hdesc hpos
        simpa [Function.comp_apply] using hcomp
      · exact hv w
    calc ∑ i, (if v i ≤ t i then v i else 0) * q i
        ≤ ∑ i, v w * q i := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hle i) (hq0 i)
      _ = v w * ∑ i, q i := (Finset.mul_sum _ _ _).symm
      _ ≤ v w * 1 := mul_le_mul_of_nonneg_left hq1 (hv w)
      _ = v w := mul_one _
  · rw [sum_pay_sequentialPostedPrice_of_forall_lt σ fun i => not_le.mp (not_exists.mp hex i)]
    have hzero : ∀ i, (if v i ≤ t i then v i else 0) * q i = 0 := fun i => by
      rw [ite_eq_right (not_exists.mp hex i), zero_mul]
    simp [hzero]

/-- **Descending orders collect the same payment at every bid profile.** For a nonnegative price
vector `v` and two orders `σ` and `τ` with `v ∘ σ` and `v ∘ τ` nonincreasing, the total payments of
`sequentialPostedPrice σ v` and `sequentialPostedPrice τ v` agree at every bid profile `t`, also
when several buyers share a price. -/
theorem sum_pay_descending_eq {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i)
    {σ τ : Equiv.Perm (Fin n)} (hσ : Antitone (v ∘ σ)) (hτ : Antitone (v ∘ τ))
    (t : Fin n → ℝ) :
    ∑ i, (sequentialPostedPrice σ v).pay t i = ∑ i, (sequentialPostedPrice τ v).pay t i := by
  have hle : ∀ {σ₁ σ₂ : Equiv.Perm (Fin n)}, Antitone (v ∘ σ₁) → Antitone (v ∘ σ₂) →
      ∑ i, (sequentialPostedPrice σ₁ v).pay t i ≤ ∑ i, (sequentialPostedPrice σ₂ v).pay t i := by
    intro σ₁ σ₂ _ h₂
    have heq : ∑ i, (sequentialPostedPrice σ₁ v).pay t i =
        ∑ i, (if v i ≤ t i then v i else 0) * (sequentialPostedPrice σ₁ v).alloc t i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      classical
      rw [sequentialPostedPrice_pay, sequentialPostedPrice_alloc]
      split_ifs with h1 h2 h2
      · ring
      · exact absurd h1.1 h2
      · ring
      · ring
    rw [heq]
    have hmem := sequentialPostedPrice_alloc_mem σ₁ v t
    exact sum_topIndicator_mul_le_descendingSPM hv h₂ hmem.1 hmem.2
  exact le_antisymm (hle hσ hτ) (hle hτ hσ)

/-- **Descending orders have the same revenue integral.** For any measures `ν i`, a nonnegative
price vector `v` and two orders `σ` and `τ` with `v ∘ σ` and `v ∘ τ` nonincreasing,
`sequentialPostedPriceRevenue ν σ v = sequentialPostedPriceRevenue ν τ v`. This equates the revenue
integrals; they are expected revenues when every `ν i` is a probability law. -/
theorem sequentialPostedPriceRevenue_descending_eq {n : ℕ} (ν : Fin n → Measure ℝ)
    {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i)
    {σ τ : Equiv.Perm (Fin n)} (hσ : Antitone (v ∘ σ)) (hτ : Antitone (v ∘ τ)) :
    sequentialPostedPriceRevenue ν σ v = sequentialPostedPriceRevenue ν τ v := by
  unfold sequentialPostedPriceRevenue
  congr 1
  funext t
  exact sum_pay_descending_eq hv hσ hτ t

/-- **Revenue of posting the tops in any order.** For independent buyers with
`IsFiniteTriangularLawWith (ν i) (v i) (q i)` (a triangular law `triLaw θ` or a point mass at
`v i ≥ 0`, with top value `v i` and top mass `q i`) and any order `σ`, posting `v` in the order `σ`
earns `∑ k, v (σ k) * q (σ k) * ∏_{j < k} (1 - q (σ j))`. No descending hypothesis is needed: the
`k`-th buyer is reached when all earlier buyers refuse, with probability `∏_{j < k} (1 - q (σ j))`,
and accepts with probability `q (σ k)`.

Jin, Lu, Tang and Xiao compute this sum for independent triangular buyers with positive finite
tops in descending order and top masses `0 < qᵢ ≤ 1`. The formula here also applies to unsorted
orders and to a point mass at zero.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, “Tight revenue gaps among simple mechanisms”,
arXiv:1804.00480v2 (2020), §2.2, the proof of Lemma 1 in Appendix B; *SIAM J. Comput.* 49(5) (2020).
-/
theorem sequentialPostedPriceRevenue_finiteTriangular {n : ℕ} (ν : Fin n → Measure ℝ)
    {v q : Fin n → ℝ} (h : ∀ i, IsFiniteTriangularLawWith (ν i) (v i) (q i))
    (σ : Equiv.Perm (Fin n)) :
    sequentialPostedPriceRevenue ν σ v =
      ∑ k : Fin n, v (σ k) * q (σ k) * ∏ j ∈ Finset.univ.filter (· < k), (1 - q (σ j)) := by
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i => (h i).isProbabilityMeasure
  rw [sequentialPostedPriceRevenue_eq]
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(h (σ k)).real_Ici_top, ← mul_assoc]
  congr 1
  have hprod : ∏ j ∈ Finset.univ.filter (fun j => σ.symm j < σ.symm (σ k)), (ν j).real (Iio (v j)) =
      ∏ j ∈ Finset.univ.filter (· < k), (1 - q (σ j)) := by
    refine Finset.prod_bij (fun j _ => σ.symm j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hj ⊢
      exact hj
    · intro j₁ _ j₂ _ heq
      exact σ.symm.injective heq
    · intro m hm
      refine ⟨σ m, ?_, Equiv.symm_apply_apply σ m⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hm ⊢
      exact hm
    · intro j _
      rw [(h j).real_Iio_top, Equiv.apply_symm_apply]
  rw [hprod]

/-- **Revenue of posting the tops in index order.** For independent buyers with
`IsFiniteTriangularLawWith (ν i) (v i) (q i)`, posting `v i` to the buyers in index order (the
identity permutation `1`) earns `∑ i, v i * q i * ∏_{j < i} (1 - q j)`, with no ordering assumption
on `v`. Jin, Lu, Tang and Xiao compute this sum for independent triangular buyers with positive
finite tops in descending order and top masses `0 < qᵢ ≤ 1`. Here the tops need not be sorted, and
a point mass at zero is allowed; its top mass is one.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, arXiv:1804.00480v2, §2.2, Lemma 1, proved in
Appendix B. -/
theorem sequentialPostedPriceRevenue_finiteTriangular_one {n : ℕ} (ν : Fin n → Measure ℝ)
    {v q : Fin n → ℝ} (h : ∀ i, IsFiniteTriangularLawWith (ν i) (v i) (q i)) :
    sequentialPostedPriceRevenue ν 1 v =
      ∑ i : Fin n, v i * q i * ∏ j ∈ Finset.univ.filter (· < i), (1 - q j) := by
  simpa using sequentialPostedPriceRevenue_finiteTriangular ν h 1

/-! ### Optimal revenue from posting finite tops in descending order -/

/-- **One bidder’s top value times its interim allocation, weighted by the top mass.**
Let every `ν j` be a probability law, and let
bidder `i` have `IsFiniteTriangularLawWith (ν i) vi qi`; the other marginals are arbitrary. For an
allocation whose `i`-th coordinate `t ↦ p t i` is measurable with values in `[0, 1]` at every
profile, `vi * qi * interimAlloc (Measure.pi ν) p i vi` equals
`∫ t, (if vi ≤ t i then vi else 0) * p t i ∂(Measure.pi ν)`. Bidder `i` has value above `vi` with
probability zero and value `vi` with probability `qi`; with the product structure this turns the
integral into the product on the left. -/
theorem top_mul_interimAlloc_eq_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)] {i : ι} {vi qi : ℝ}
    (hi : IsFiniteTriangularLawWith (ν i) vi qi)
    {p : (ι → ℝ) → ι → ℝ} (hpm : Measurable fun t => p t i)
    (hp : ∀ t, p t i ∈ Icc (0 : ℝ) 1) :
    vi * qi * interimAlloc (Measure.pi ν) p i vi =
      ∫ t, (if vi ≤ t i then vi else 0) * p t i ∂(Measure.pi ν) := by
  have hmeas : Measurable fun t : ι → ℝ => (if vi ≤ t i then vi else 0) * p t i :=
    (Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i))
      measurable_const measurable_const).mul hpm
  have hint : Integrable (fun t : ι → ℝ => (if vi ≤ t i then vi else 0) * p t i)
      (Measure.pi ν) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable vi (ae_of_all _ fun t => ?_)
    have hvi := hi.v_nonneg
    have hpi := hp t
    split_ifs
    · rw [Real.norm_of_nonneg (mul_nonneg hvi hpi.1)]
      exact mul_le_of_le_one_right hvi hpi.2
    · simpa using hvi
  rw [SingleParameter.integral_eq_integral_integral_update ν i hint]
  have hinner : ∀ s : ℝ,
      ∫ t, (if vi ≤ Function.update t i s i then vi else 0) * p (Function.update t i s) i
          ∂(Measure.pi ν) =
        (if vi ≤ s then vi else 0) * interimAlloc (Measure.pi ν) p i s := by
    intro s
    simp only [Function.update_self, integral_const_mul, interimAlloc]
  simp_rw [hinner]
  have hsingleton : ∀ᵐ s ∂(ν i),
      (if vi ≤ s then vi else 0) * interimAlloc (Measure.pi ν) p i s =
        ({vi} : Set ℝ).indicator (fun _ => vi * interimAlloc (Measure.pi ν) p i vi) s := by
    have hnotgt : ∀ᵐ s ∂(ν i), ¬ vi < s := by
      rw [ae_iff]
      have : {s : ℝ | ¬ ¬ vi < s} = Ioi vi := by ext; simp
      rw [this]
      exact hi.measure_Ioi_top
    filter_upwards [hnotgt] with s hs
    rcases lt_or_eq_of_le (not_lt.mp hs) with hlt | rfl
    · simp [not_le.mpr hlt, Set.indicator, ne_of_lt hlt]
    · simp [Set.indicator]
  rw [integral_congr_ae hsingleton, integral_indicator_const _ (measurableSet_singleton _),
    smul_eq_mul, hi.real_singleton_top]
  ring

/-- **Upper bound for support-admissible mechanisms.** For independent buyers with
`IsFiniteTriangularLawWith (ν i) (v i) (q i)` (a triangular law `triLaw θ` or a point mass at
`v i ≥ 0`, with top value `v i` and top mass `q i`) and an order `σ` with `v ∘ σ` nonincreasing
(ties allowed), every mechanism with `IsSupportAdmissible ν S p x` for some carrier family `S` has
expected total payment `∫ t, ∑ i, x t i ∂(Measure.pi ν)` at most
`sequentialPostedPriceRevenue ν σ v`, the revenue of posting the tops in the order `σ`. Payments may
be negative; the class asks for jointly integrable payments, integrable report slices on `S`, and
incentive compatibility and interim individual rationality on `S`.

For independent triangular buyers with positive finite tops in descending order and top masses
`0 < qᵢ ≤ 1`, Jin, Lu, Tang and Xiao show that posting each top attains Myerson's revenue
`∑ᵢ vᵢ qᵢ ∏_{j<i} (1 - qⱼ)`. The mechanism class, signed payments and integrability conditions
are specified here. The formal result also covers a point mass at zero, but not `TRI(∞)`.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, “Tight revenue gaps among simple mechanisms”,
arXiv:1804.00480v2 (2020), §2.2, Lemma 1, proved in Appendix B; *SIAM J. Comput.* 49(5) (2020). -/
theorem integral_sum_payment_le_descendingSPM_support {n : ℕ} (ν : Fin n → Measure ℝ)
    {v q : Fin n → ℝ} (h : ∀ i, IsFiniteTriangularLawWith (ν i) (v i) (q i))
    {σ : Equiv.Perm (Fin n)} (hdesc : Antitone (v ∘ σ))
    {S : Fin n → Set ℝ} {p x : (Fin n → ℝ) → Fin n → ℝ}
    (hM : IsSupportAdmissible ν S p x) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤ sequentialPostedPriceRevenue ν σ v := by
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i => (h i).isProbabilityMeasure
  have hper : ∀ i, ∫ t, x t i ∂(Measure.pi ν) ≤
      ∫ t, (if v i ≤ t i then v i else 0) * p t i ∂(Measure.pi ν) := by
    intro i
    rw [← top_mul_interimAlloc_eq_integral ν (h i) (hM.measurable_alloc i)
      (fun t => hM.alloc_mem_Icc t i)]
    rw [SingleParameter.integral_eq_integral_integral_update ν i (hM.integrable_pay i)]
    exact integral_payment_le_top_of_isFiniteTriangularLawWith_support (h i) (hM.carrier i)
      (hM.bic_support i)
      (fun s _ => ExAnteRelaxation.interimAlloc_mem_Icc ν hM.measurable_alloc
        hM.alloc_mem_Icc i s)
      (hM.ir_support i)
      (ExAnteRelaxation.integrable_integral_update ν i (hM.integrable_pay i))
  have htop_int : ∀ i, Integrable (fun t : Fin n → ℝ => (if v i ≤ t i then v i else 0) * p t i)
      (Measure.pi ν) := fun i => by
    have hmeas : Measurable fun t : Fin n → ℝ => (if v i ≤ t i then v i else 0) * p t i :=
      (Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i))
        measurable_const measurable_const).mul (hM.measurable_alloc i)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (v i) (ae_of_all _ fun t => ?_)
    have hvi := (h i).v_nonneg
    have hpi := hM.alloc_mem_Icc t i
    split_ifs
    · rw [Real.norm_of_nonneg (mul_nonneg hvi hpi.1)]
      exact mul_le_of_le_one_right hvi hpi.2
    · simpa using hvi
  calc ∫ t, ∑ i, x t i ∂(Measure.pi ν)
      = ∑ i, ∫ t, x t i ∂(Measure.pi ν) := integral_finsetSum _ fun i _ => hM.integrable_pay i
    _ ≤ ∑ i, ∫ t, (if v i ≤ t i then v i else 0) * p t i ∂(Measure.pi ν) :=
        Finset.sum_le_sum fun i _ => hper i
    _ = ∫ t, ∑ i, (if v i ≤ t i then v i else 0) * p t i ∂(Measure.pi ν) :=
        (integral_finsetSum _ fun i _ => htop_int i).symm
    _ ≤ ∫ t, ∑ i, (sequentialPostedPrice σ v).pay t i ∂(Measure.pi ν) :=
        integral_mono (integrable_finsetSum _ fun i _ => htop_int i)
          (integrable_sum_pay_sequentialPostedPrice ν σ v)
          (fun t => sum_topIndicator_mul_le_descendingSPM (fun i => (h i).v_nonneg) hdesc
            (hM.alloc_nonneg t) (hM.alloc_sum_le_one t))
    _ = sequentialPostedPriceRevenue ν σ v := rfl

/-- **The upper bound as a sum, support-admissible mechanisms.** For independent buyers
with `IsFiniteTriangularLawWith (ν i) (v i) (q i)` (a triangular law `triLaw θ` or a point mass at
`v i ≥ 0`, with top value `v i` and top mass `q i`) and an order `σ` with `v ∘ σ` nonincreasing
(ties allowed), every mechanism with `IsSupportAdmissible ν S p x` for some carrier family `S` has
expected total payment `∫ t, ∑ i, x t i ∂(Measure.pi ν)` at most
`∑ k, v (σ k) * q (σ k) * ∏_{j < k} (1 - q (σ j))`.

For independent triangular buyers with positive finite tops in descending order and top masses
`0 < qᵢ ≤ 1`, Jin, Lu, Tang and Xiao show that posting each top attains Myerson's revenue
`∑ᵢ vᵢ qᵢ ∏_{j<i} (1 - qⱼ)`. The mechanism class, signed payments and integrability conditions
are specified here. The formal result also covers a point mass at zero, but not `TRI(∞)`.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, “Tight revenue gaps among simple mechanisms”,
arXiv:1804.00480v2 (2020), §2.2, Lemma 1, proved in Appendix B; *SIAM J. Comput.* 49(5) (2020). -/
theorem integral_sum_payment_le_finiteTriangular_sum_support {n : ℕ} (ν : Fin n → Measure ℝ)
    {v q : Fin n → ℝ} (h : ∀ i, IsFiniteTriangularLawWith (ν i) (v i) (q i))
    {σ : Equiv.Perm (Fin n)} (hdesc : Antitone (v ∘ σ))
    {S : Fin n → Set ℝ} {p x : (Fin n → ℝ) → Fin n → ℝ}
    (hM : IsSupportAdmissible ν S p x) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤
      ∑ k : Fin n, v (σ k) * q (σ k) * ∏ j ∈ Finset.univ.filter (· < k), (1 - q (σ j)) := by
  rw [← sequentialPostedPriceRevenue_finiteTriangular ν h σ]
  exact integral_sum_payment_le_descendingSPM_support ν h hdesc hM

/-- **Upper bound for Bayesian-admissible mechanisms.** For independent buyers with
`IsFiniteTriangularLawWith (ν i) (v i) (q i)` (a triangular law `triLaw θ` or a point mass at
`v i ≥ 0`, with top value `v i` and top mass `q i`) and an order `σ` with `v ∘ σ` nonincreasing
(ties allowed), every mechanism with `IsBayesianAdmissible ν p x` (incentive compatibility at almost
every type against every nonnegative report, interim individual rationality at almost every type,
jointly integrable payments with integrable report slices on `[0, ∞)`) has expected total payment
`∫ t, ∑ i, x t i ∂(Measure.pi ν)` at most `sequentialPostedPriceRevenue ν σ v`. Payments may be
negative.

For independent triangular buyers with positive finite tops in descending order and top masses
`0 < qᵢ ≤ 1`, Jin, Lu, Tang and Xiao show that posting each top attains Myerson's revenue
`∑ᵢ vᵢ qᵢ ∏_{j<i} (1 - qⱼ)`. The mechanism class, signed payments and integrability conditions
are specified here. The formal result also covers a point mass at zero, but not `TRI(∞)`.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, “Tight revenue gaps among simple mechanisms”,
arXiv:1804.00480v2 (2020), §2.2, Lemma 1, proved in Appendix B; *SIAM J. Comput.* 49(5) (2020). -/
theorem integral_sum_payment_le_descendingSPM {n : ℕ} (ν : Fin n → Measure ℝ)
    {v q : Fin n → ℝ} (h : ∀ i, IsFiniteTriangularLawWith (ν i) (v i) (q i))
    {σ : Equiv.Perm (Fin n)} (hdesc : Antitone (v ∘ σ))
    {p x : (Fin n → ℝ) → Fin n → ℝ} (hM : IsBayesianAdmissible ν p x) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤ sequentialPostedPriceRevenue ν σ v := by
  obtain ⟨S, hS⟩ := hM.exists_isSupportAdmissible fun i => (h i).measure_Iio_zero
  exact integral_sum_payment_le_descendingSPM_support ν h hdesc hS

/-- **The upper bound as a sum, Bayesian-admissible mechanisms.** For independent buyers
with `IsFiniteTriangularLawWith (ν i) (v i) (q i)` (a triangular law `triLaw θ` or a point mass at
`v i ≥ 0`, with top value `v i` and top mass `q i`) and an order `σ` with `v ∘ σ` nonincreasing
(ties allowed), every mechanism with `IsBayesianAdmissible ν p x` has expected total payment
`∫ t, ∑ i, x t i ∂(Measure.pi ν)` at most `∑ k, v (σ k) * q (σ k) * ∏_{j < k} (1 - q (σ j))`.

For independent triangular buyers with positive finite tops in descending order and top masses
`0 < qᵢ ≤ 1`, Jin, Lu, Tang and Xiao show that posting each top attains Myerson's revenue
`∑ᵢ vᵢ qᵢ ∏_{j<i} (1 - qⱼ)`. The mechanism class, signed payments and integrability conditions
are specified here. The formal result also covers a point mass at zero, but not `TRI(∞)`.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, “Tight revenue gaps among simple mechanisms”,
arXiv:1804.00480v2 (2020), §2.2, Lemma 1, proved in Appendix B; *SIAM J. Comput.* 49(5) (2020). -/
theorem integral_sum_payment_le_finiteTriangular_sum {n : ℕ} (ν : Fin n → Measure ℝ)
    {v q : Fin n → ℝ} (h : ∀ i, IsFiniteTriangularLawWith (ν i) (v i) (q i))
    {σ : Equiv.Perm (Fin n)} (hdesc : Antitone (v ∘ σ))
    {p x : (Fin n → ℝ) → Fin n → ℝ} (hM : IsBayesianAdmissible ν p x) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤
      ∑ k : Fin n, v (σ k) * q (σ k) * ∏ j ∈ Finset.univ.filter (· < k), (1 - q (σ j)) := by
  rw [← sequentialPostedPriceRevenue_finiteTriangular ν h σ]
  exact integral_sum_payment_le_descendingSPM ν h hdesc hM

/-- **The support-admissible optimum is posting the tops in descending order.** For
independent buyers with `IsFiniteTriangularLawWith (ν i) (v i) (q i)` (a triangular law `triLaw θ`
or a point mass at `v i ≥ 0`, with top value `v i` and top mass `q i`) and an order `σ` with `v ∘ σ`
nonincreasing (ties allowed), the set of expected total payments `∫ t, ∑ i, x t i ∂(Measure.pi ν)`
of mechanisms with `IsSupportAdmissible ν S p x` for some `S` has greatest element
`sequentialPostedPriceRevenue ν σ v`. Its sum formula follows from
`sequentialPostedPriceRevenue_finiteTriangular`. The posted-top mechanism is a witness on the
carrier `[0, ∞)` by `sequentialPostedPrice_isSupportAdmissible`.

For independent triangular buyers with positive finite tops in descending order and top masses
`0 < qᵢ ≤ 1`, Jin, Lu, Tang and Xiao show that posting each top attains Myerson's revenue
`∑ᵢ vᵢ qᵢ ∏_{j<i} (1 - qⱼ)`. The mechanism class, signed payments and integrability conditions
are specified here. The formal result also covers a point mass at zero, but not `TRI(∞)`.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, “Tight revenue gaps among simple mechanisms”,
arXiv:1804.00480v2 (2020), §2.2, Lemma 1, proved in Appendix B; *SIAM J. Comput.* 49(5) (2020). -/
theorem isGreatest_finiteTriangular_supportOptimalRevenue {n : ℕ} (ν : Fin n → Measure ℝ)
    {v q : Fin n → ℝ} (h : ∀ i, IsFiniteTriangularLawWith (ν i) (v i) (q i))
    {σ : Equiv.Perm (Fin n)} (hdesc : Antitone (v ∘ σ)) :
    IsGreatest
      {R | ∃ S p x, IsSupportAdmissible ν S p x ∧ ∫ t, ∑ i, x t i ∂(Measure.pi ν) = R}
      (sequentialPostedPriceRevenue ν σ v) := by
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i => (h i).isProbabilityMeasure
  refine ⟨⟨fun _ => Ici 0, (sequentialPostedPrice σ v).alloc, (sequentialPostedPrice σ v).pay,
    sequentialPostedPrice_isSupportAdmissible ν (fun i => (h i).measure_Iio_zero) σ
      (fun i => (h i).v_nonneg), rfl⟩, ?_⟩
  rintro _ ⟨S, p, x, hM, rfl⟩
  exact integral_sum_payment_le_descendingSPM_support ν h hdesc hM

/-- **The Bayesian-admissible optimum is posting the tops in descending order.** For
independent buyers with `IsFiniteTriangularLawWith (ν i) (v i) (q i)` (a triangular law `triLaw θ`
or a point mass at `v i ≥ 0`, with top value `v i` and top mass `q i`) and an order `σ` with `v ∘ σ`
nonincreasing (ties allowed), the set of expected total payments `∫ t, ∑ i, x t i ∂(Measure.pi ν)`
of mechanisms with `IsBayesianAdmissible ν p x` has greatest element
`sequentialPostedPriceRevenue ν σ v`. Its sum formula follows from
`sequentialPostedPriceRevenue_finiteTriangular`. The posted-top mechanism is an admissible
witness by `sequentialPostedPrice_isBayesianAdmissible`.

For independent triangular buyers with positive finite tops in descending order and top masses
`0 < qᵢ ≤ 1`, Jin, Lu, Tang and Xiao show that posting each top attains Myerson's revenue
`∑ᵢ vᵢ qᵢ ∏_{j<i} (1 - qⱼ)`. The mechanism class, signed payments and integrability conditions
are specified here. The formal result also covers a point mass at zero, but not `TRI(∞)`.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, “Tight revenue gaps among simple mechanisms”,
arXiv:1804.00480v2 (2020), §2.2, Lemma 1, proved in Appendix B; *SIAM J. Comput.* 49(5) (2020). -/
theorem isGreatest_finiteTriangular_optimalRevenue {n : ℕ} (ν : Fin n → Measure ℝ)
    {v q : Fin n → ℝ} (h : ∀ i, IsFiniteTriangularLawWith (ν i) (v i) (q i))
    {σ : Equiv.Perm (Fin n)} (hdesc : Antitone (v ∘ σ)) :
    IsGreatest
      {R | ∃ p x, IsBayesianAdmissible ν p x ∧ ∫ t, ∑ i, x t i ∂(Measure.pi ν) = R}
      (sequentialPostedPriceRevenue ν σ v) := by
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i => (h i).isProbabilityMeasure
  refine ⟨⟨(sequentialPostedPrice σ v).alloc, (sequentialPostedPrice σ v).pay,
    sequentialPostedPrice_isBayesianAdmissible ν (fun i => (h i).measure_Iio_zero) σ
      (fun i => (h i).v_nonneg), rfl⟩, ?_⟩
  rintro _ ⟨p, x, hM, rfl⟩
  exact integral_sum_payment_le_descendingSPM ν h hdesc hM

/-- **The sequential posted-price benchmark is posting the tops in descending order.** For
independent buyers with `IsFiniteTriangularLawWith (ν i) (v i) (q i)` (a triangular law `triLaw θ`
or a point mass at `v i ≥ 0`, with top value `v i` and top mass `q i`) and an order `σ` with `v ∘ σ`
nonincreasing (ties allowed), the supremum in `ℝ≥0∞` of `sequentialPostedPriceRevenue ν τ r` over
all orders `τ` and nonnegative price vectors `r` equals
`ENNReal.ofReal (sequentialPostedPriceRevenue ν σ v)`. The hypothesis on the laws matters: for one
buyer with value `1` with probability `3/4` and `2` otherwise, posting the top `2` earns `1/2`,
while posting `1` earns `1`.

For independent triangular buyers with positive finite tops in descending order and top masses
`0 < qᵢ ≤ 1`, Jin, Lu, Tang and Xiao show that posting each top attains Myerson's revenue
`∑ᵢ vᵢ qᵢ ∏_{j<i} (1 - qⱼ)`. The mechanism class, signed payments and integrability conditions
are specified here. The formal result also covers a point mass at zero, but not `TRI(∞)`.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, “Tight revenue gaps among simple mechanisms”,
arXiv:1804.00480v2 (2020), §2.2, Lemma 1, proved in Appendix B; *SIAM J. Comput.* 49(5) (2020). -/
theorem sequentialPostedPriceBenchmark_finiteTriangular {n : ℕ} (ν : Fin n → Measure ℝ)
    {v q : Fin n → ℝ} (h : ∀ i, IsFiniteTriangularLawWith (ν i) (v i) (q i))
    {σ : Equiv.Perm (Fin n)} (hdesc : Antitone (v ∘ σ)) :
    sequentialPostedPriceBenchmark ν = ENNReal.ofReal (sequentialPostedPriceRevenue ν σ v) := by
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i => (h i).isProbabilityMeasure
  refine le_antisymm ?_ ?_
  · unfold sequentialPostedPriceBenchmark
    refine iSup₂_le fun ⟨τ, r⟩ ⟨_, hr⟩ => ENNReal.ofReal_le_ofReal ?_
    exact integral_sum_payment_le_descendingSPM ν h hdesc
      (sequentialPostedPrice_isBayesianAdmissible ν (fun i => (h i).measure_Iio_zero) τ hr)
  · exact (ofReal_sequentialPostedPriceRevenue_le_benchmarkAt ν σ
      (fun i => (h i).v_nonneg)).trans (sequentialPostedPriceBenchmarkAt_le ν σ)

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
