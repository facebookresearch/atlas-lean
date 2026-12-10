/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SequentialPostedPriceProphet
public import MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing

import Mathlib.Tactic.Linarith

/-! # Sequential posted prices earn half of the optimal revenue on supports `[aᵢ, bᵢ]`

There are `n` bidders with independent private values; bidder `i`'s value has a continuous
positive density `f i` on `[a i, b i]`, `0 ≤ a i < b i`, normalized to mass one, with
nondecreasing virtual value `φᵢ` on the support. Values and payments are in their original
units. The benchmark `OPT` is the optimal expected revenue over the class
`SingleItemOptimalAuction.IsFeasibleBICIRIcc` of feasible Bayesian incentive-compatible, interim
individually rational mechanisms with integrable payments, attained by the virtual-score auction
`optimalPayIcc`.

Fix any order `σ`. Bidder `i` is offered the reserve price `rᵢ(τ) = φᵢ⁻¹(τ)` of
`UnitDemandPricing.RegularValues.reservePrice` at the cutoff `τ = OPT / 2`; these are the
prices `prophetPriceIcc`, the same for every order. The expected actual payments of this
sequential posted-price mechanism are at least `OPT / 2`
(`half_integral_sum_pay_le_sequentialPostedPriceRevenue_Icc`). This extends
`half_integral_sum_pay_le_sequentialPostedPriceRevenue` (supports `[0, h i]`) to positive lower
endpoints by the same proof. The references below give the argument for regular distributions;
neither they nor the `[0, h i]` Lean statement state this extension. The proof:

* Every reserve price is at least `aᵢ`, so the lowest type either does not buy or buys at
  `aᵢ`, and its interim utility is `0` (`sequentialPostedPrice_truthfulUtility_left`). The
  mechanism is admissible (`isFeasibleBICIRIcc_sequentialPostedPrice`), and by Myerson's
  identity its expected actual payments equal its expected virtual surplus, with no
  lower-endpoint rent (`sequentialPostedPriceRevenue_eq_integral_virtualValue_Icc`).
* On the interior of the support, bidder `i` accepts `rᵢ(τ)` exactly when `φᵢ(vᵢ) ≥ τ`
  (`RegularValues.reservePrice_le_iff_of_continuousOn`); the endpoints are null and are not
  covered by that statement. If no interior value reaches `τ`, the price is `max τ bᵢ ≥ bᵢ`, so a
  value in the support buys only if it is the endpoint `bᵢ` and `τ ≤ bᵢ`; that event is null.
  With ties accepted, the first acceptor is the first virtual prize `φᵢ(vᵢ)⁺` in `[τ, ∞)`
  (`singleThresholdReward_virtualPrizeIcc_eq`).
* With at least one bidder, `OPT = E[maxᵢ φᵢ(vᵢ)⁺]` (`integral_sum_optimalPayIcc_eq_integral_sup'`),
  and the single-threshold prophet inequality at half the expected maximum (Lucier, Theorem 3.1;
  Roughgarden's proof uses a median threshold instead) bounds the expected prize below by `τ`.
  With no bidders both sides are `0`.

## References

* T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford University, Fall 2013, Lecture 6,
  §§2–3 (Theorem 2.1).
* S. Chawla, J. D. Hartline, D. Malec and B. Sivan, "Multi-parameter mechanism design and
  sequential posted pricing", arXiv:0907.2435v2 (2010), §5.2, Theorem 10.
* B. Lucier, *An economic view of prophet inequalities*, Theorem 3.1: the threshold at half the
  expected maximum, as used by `ProbabilityTheory.single_threshold_prophet_inequality`.
-/

@[expose] public section

open MeasureTheory Set Function ProbabilityTheory
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction
open MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing

namespace MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing.RegularValues

variable {n : ℕ} {f : Fin n → ℝ → ℝ} {a b : Fin n → ℝ}

/-- Densities `f i` continuous and strictly positive on `[a i, b i]`, `a i < b i`, of mass one, with
nondecreasing virtual values on `[a i, b i]`, are regular marginal value laws in the sense of
`UnitDemandPricing.RegularValues`, which asks positivity and monotonicity only on the open
intervals. -/
theorem of_continuousOn (hab : ∀ i, a i < b i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    (hreg : ∀ i, MonotoneOn (virtualValue (f i) (a i) (b i) (hf1 i)) (Icc (a i) (b i))) :
    RegularValues f a b where
  lt := hab
  integrableOn i := (hfc i).integrableOn_Icc
  pos i t ht := hfpos i t (Ioo_subset_Icc_self ht)
  one := hf1
  regular i := (hreg i).mono Ioo_subset_Icc_self

/- With continuous positive densities, the virtual values are continuous on the supports. -/
private theorem continuousOn_virtual (hR : RegularValues f a b)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (i : Fin n) :
    ContinuousOn (hR.virtual i) (Icc (a i) (b i)) :=
  continuousOn_id.sub (((continuousOn_const.sub (hR.continuousOn_cdf i)).div (hfc i))
    fun s hs => ne_of_gt (hfpos i s hs))

/-- **The cutoff bridge on `[aᵢ, bᵢ]`.** For regular value laws `hR`
(`UnitDemandPricing.RegularValues`) whose densities are continuous and strictly positive on the
closed supports, a value `t` in the open interval `(a i, b i)` is at least bidder `i`'s reserve
price `rᵢ(τ)` exactly when `φᵢ(t) ≥ τ`, for every real `τ`. The endpoints, a null event, are not
covered. At the price itself this uses the continuity of `φᵢ`; at a flat part of `φᵢ` at level `τ`
the price is its left end. -/
theorem reservePrice_le_iff_of_continuousOn (hR : RegularValues f a b)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (i : Fin n) (τ : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (a i) (b i)) : hR.reservePrice i τ ≤ t ↔ τ ≤ hR.virtual i t := by
  refine ⟨fun hle => ?_, hR.reservePrice_le_of_mem i ht⟩
  rcases hle.lt_or_eq with hlt | heq
  · exact hR.le_virtual_of_reservePrice_lt i ht hlt
  by_cases hS : ∃ s ∈ Ioo (a i) (b i), τ ≤ hR.virtual i s
  · rw [hR.reservePrice_of_exists i hS] at heq
    have hne : ({s | s ∈ Ioo (a i) (b i) ∧ τ ≤ hR.virtual i s}).Nonempty := by
      obtain ⟨s, hs, hτ⟩ := hS
      exact ⟨s, hs, hτ⟩
    have hbdd : BddBelow {s | s ∈ Ioo (a i) (b i) ∧ τ ≤ hR.virtual i s} :=
      ⟨a i, fun s hs => hs.1.1.le⟩
    have hclosed : IsClosed (Icc (a i) (b i) ∩ hR.virtual i ⁻¹' Ici τ) :=
      (continuousOn_virtual hR hfc hfpos i).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Ici
    have hsub : {s | s ∈ Ioo (a i) (b i) ∧ τ ≤ hR.virtual i s} ⊆
        Icc (a i) (b i) ∩ hR.virtual i ⁻¹' Ici τ :=
      fun s hs => ⟨Ioo_subset_Icc_self hs.1, hs.2⟩
    have hmem := closure_minimal hsub hclosed (csInf_mem_closure hne hbdd)
    rw [heq] at hmem
    exact hmem.2
  · rw [hR.reservePrice_of_not_exists i hS] at heq
    exact absurd (heq ▸ le_max_right τ (b i)) (not_le.2 ht.2)

end MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing.RegularValues

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

section Interval

variable {n : ℕ} {f : Fin n → ℝ → ℝ} {a b : Fin n → ℝ}

/-- For densities continuous and strictly positive on `[a i, b i]`, `a i < b i`, of mass one, almost
every value profile under the product of the value laws lies in the open intervals `(a i, b i)`. -/
theorem ae_forall_mem_Ioo_valueLaw (hab : ∀ i, a i < b i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1) :
    ∀ᵐ t ∂(Measure.pi (valueLaw f a b)), ∀ i, t i ∈ Ioo (a i) (b i) := by
  have : ∀ j, IsProbabilityMeasure (valueLaw f a b j) := fun j =>
    isProbabilityMeasure_valueLaw (hab j) (hfc j) (hfpos j) (hf1 j)
  refine ae_all_iff.2 fun i => ?_
  have hmp := measurePreserving_eval (valueLaw f a b) i
  have hν := RegularValues.ae_valueLaw_mem_Ioo (f := f) (a := a) (b := b) i
  rw [← hmp.map_eq] at hν
  exact (ae_map_iff hmp.measurable.aemeasurable measurableSet_Ioo).mp hν

/-! ### Sequential posted prices under the product law on `[aᵢ, bᵢ]` -/

/-- For densities continuous and strictly positive on `[a i, b i]`, `a i < b i`, of mass one, each
allocation of a sequential posted-price mechanism, in any order and at any real prices, is
integrable under the product of the value laws in every own-report slice
`t ↦ alloc (update t i s) i`, for every real `s`. -/
theorem integrable_sequentialPostedPrice_alloc_update_Icc (hab : ∀ i, a i < b i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    Integrable (fun t => (sequentialPostedPrice σ p).alloc (update t i s) i)
      (Measure.pi (valueLaw f a b)) := by
  have : ∀ j, IsProbabilityMeasure (valueLaw f a b j) := fun j =>
    isProbabilityMeasure_valueLaw (hab j) (hfc j) (hfpos j) (hf1 j)
  have hu : Measurable fun t : Fin n → ℝ => update t i s := measurable_update_left
  refine Integrable.of_bound ((measurable_sequentialPostedPrice_alloc σ p i).comp
    hu).aestronglyMeasurable 1 (ae_of_all _ fun t => ?_)
  have hz := sequentialPostedPrice_alloc_mem_Icc σ p (update t i s) i
  rw [Real.norm_eq_abs]
  exact abs_le.2 ⟨by linarith [hz.1], hz.2⟩

/-- For densities continuous and strictly positive on `[a i, b i]`, `a i < b i`, of mass one, each
payment of a sequential posted-price mechanism, in any order and at any real prices, is integrable
under the product of the value laws in every own-report slice `t ↦ pay (update t i s) i`, for every
real `s`. -/
theorem integrable_sequentialPostedPrice_pay_update_Icc (hab : ∀ i, a i < b i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    Integrable (fun t => (sequentialPostedPrice σ p).pay (update t i s) i)
      (Measure.pi (valueLaw f a b)) := by
  have : ∀ j, IsProbabilityMeasure (valueLaw f a b j) := fun j =>
    isProbabilityMeasure_valueLaw (hab j) (hfc j) (hfpos j) (hf1 j)
  have hu : Measurable fun t : Fin n → ℝ => update t i s := measurable_update_left
  refine Integrable.of_bound ((measurable_sequentialPostedPrice_pay (σ := σ) (p := p)
    (i := i)).comp hu).aestronglyMeasurable |p i| (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs]
  exact abs_sequentialPostedPrice_pay_le σ p (update t i s) i

/-- **Bayesian incentive compatibility on `[aᵢ, bᵢ]`.** Under independent values with continuous,
strictly positive densities of mass one on `[a i, b i]`, `0 ≤ a i < b i`, every sequential
posted-price mechanism, in every order and at all real prices, is Bayesian incentive compatible on
`[a i, b i]`: its interim rules satisfy `IsIncentiveCompatibleOn` there. -/
theorem sequentialPostedPrice_bic_Icc (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) (i : Fin n) :
    IsIncentiveCompatibleOn
      (interimAlloc (Measure.pi (valueLaw f a b)) (sequentialPostedPrice σ p).alloc i)
      (interimPayment (Measure.pi (valueLaw f a b)) (sequentialPostedPrice σ p).pay i)
      (a i) (b i) := by
  intro s hs t ht
  unfold truthfulUtility interimAlloc interimPayment
  have hA := integrable_sequentialPostedPrice_alloc_update_Icc hab hfc hfpos hf1 σ p i
  have hP := integrable_sequentialPostedPrice_pay_update_Icc hab hfc hfpos hf1 σ p i
  have key : ∫ τ, (t * (sequentialPostedPrice σ p).alloc (update τ i s) i -
        (sequentialPostedPrice σ p).pay (update τ i s) i) ∂(Measure.pi (valueLaw f a b)) ≤
      ∫ τ, (t * (sequentialPostedPrice σ p).alloc (update τ i t) i -
        (sequentialPostedPrice σ p).pay (update τ i t) i) ∂(Measure.pi (valueLaw f a b)) := by
    refine integral_mono_ae (((hA s).const_mul t).sub (hP s)) (((hA t).const_mul t).sub (hP t)) ?_
    filter_upwards [ae_forall_mem_Ioo_valueLaw hab hfc hfpos hf1] with τ hτ
    exact sequentialPostedPrice_isDSIC (σ := σ) (p := p) i t s τ ((ha i).trans ht.1)
      ((ha i).trans hs.1) fun j => (ha j).trans (hτ j).1.le
  rw [integral_sub ((hA s).const_mul t) (hP s), integral_sub ((hA t).const_mul t) (hP t),
    integral_const_mul, integral_const_mul] at key
  exact key

/-- **Interim individual rationality on `[aᵢ, bᵢ]`.** Under independent values with continuous,
strictly positive densities of mass one on `[a i, b i]`, `0 ≤ a i < b i`, every sequential
posted-price mechanism, in every order and at all real prices, gives every type `s ∈ [a i, b i]`
nonnegative interim utility. -/
theorem sequentialPostedPrice_interimIR_Icc (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) (i : Fin n) {s : ℝ} (hs : s ∈ Icc (a i) (b i)) :
    0 ≤ truthfulUtility
      (interimAlloc (Measure.pi (valueLaw f a b)) (sequentialPostedPrice σ p).alloc i)
      (interimPayment (Measure.pi (valueLaw f a b)) (sequentialPostedPrice σ p).pay i) s := by
  unfold truthfulUtility interimAlloc interimPayment
  have hA := integrable_sequentialPostedPrice_alloc_update_Icc hab hfc hfpos hf1 σ p i s
  have hP := integrable_sequentialPostedPrice_pay_update_Icc hab hfc hfpos hf1 σ p i s
  have key : 0 ≤ ∫ τ, (s * (sequentialPostedPrice σ p).alloc (update τ i s) i -
      (sequentialPostedPrice σ p).pay (update τ i s) i) ∂(Measure.pi (valueLaw f a b)) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_forall_mem_Ioo_valueLaw hab hfc hfpos hf1] with τ hτ
    exact sequentialPostedPrice_isIndividuallyRational (σ := σ) (p := p) i s τ
      ((ha i).trans hs.1) fun j => (ha j).trans (hτ j).1.le
  rw [integral_sub (hA.const_mul s) hP, integral_const_mul] at key
  exact key

/-- **Admissibility on `[aᵢ, bᵢ]`.** Under independent values with continuous, strictly positive
densities of mass one on `[a i, b i]`, `0 ≤ a i < b i`, every sequential posted-price mechanism, in
every order and at all real prices, belongs to the benchmark class `IsFeasibleBICIRIcc f a b` of
feasible Bayesian incentive-compatible, interim individually rational mechanisms with integrable
payments. -/
theorem isFeasibleBICIRIcc_sequentialPostedPrice (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) :
    IsFeasibleBICIRIcc f a b (sequentialPostedPrice σ p).alloc (sequentialPostedPrice σ p).pay
    where
  measurable_alloc := measurable_sequentialPostedPrice_alloc σ p
  alloc_mem t := solidSimplex_eq_feasibleSet ▸
    sequentialPostedPrice_alloc_mem (σ := σ) (p := p) (b := t)
  integrable_pay := by
    have : ∀ j, IsProbabilityMeasure (valueLaw f a b j) := fun j =>
      isProbabilityMeasure_valueLaw (hab j) (hfc j) (hfpos j) (hf1 j)
    exact fun i => integrable_sequentialPostedPrice_pay (valueLaw f a b) (σ := σ) (p := p) (i := i)
  integrable_pay_update i s _ :=
    integrable_sequentialPostedPrice_pay_update_Icc hab hfc hfpos hf1 σ p i s
  bic := sequentialPostedPrice_bic_Icc ha hab hfc hfpos hf1 σ p
  interimIR i _ hs := sequentialPostedPrice_interimIR_Icc ha hab hfc hfpos hf1 σ p i hs

/-- **The lowest type gets zero utility.** For a sequential posted-price mechanism, in any order,
whose every price is at least the lower endpoint `a i`, and under any profile law `μ`, the interim
utility of bidder `i`'s lowest type `a i` is `0`: when it is the first acceptor its price is exactly
`a i`, and otherwise it neither buys nor pays. -/
theorem sequentialPostedPrice_truthfulUtility_left (σ : Equiv.Perm (Fin n)) {p : Fin n → ℝ}
    (hp : ∀ i, a i ≤ p i) (μ : Measure (Fin n → ℝ)) (i : Fin n) :
    truthfulUtility (interimAlloc μ (sequentialPostedPrice σ p).alloc i)
      (interimPayment μ (sequentialPostedPrice σ p).pay i) (a i) = 0 := by
  have hpt : ∀ t : Fin n → ℝ, (sequentialPostedPrice σ p).pay (update t i (a i)) i =
      a i * (sequentialPostedPrice σ p).alloc (update t i (a i)) i := by
    intro t
    by_cases hb : IsFirstAcceptor σ p (update t i (a i)) i
    · have h0 := hb.1
      rw [Function.update_self] at h0
      rw [sequentialPostedPrice_pay_of_isFirstAcceptor (σ := σ) (p := p)
          (b := update t i (a i)) (i := i) hb,
        sequentialPostedPrice_alloc_of_isFirstAcceptor (σ := σ) (p := p)
          (b := update t i (a i)) (i := i) hb, mul_one]
      exact le_antisymm h0 (hp i)
    · rw [sequentialPostedPrice_pay_of_not_isFirstAcceptor (σ := σ) (p := p)
          (b := update t i (a i)) (i := i) hb,
        sequentialPostedPrice_alloc_of_not_isFirstAcceptor (σ := σ) (p := p)
          (b := update t i (a i)) (i := i) hb, mul_zero]
  unfold truthfulUtility interimAlloc interimPayment
  simp only [hpt, integral_const_mul, sub_self]

/-- **Revenue is virtual surplus on `[aᵢ, bᵢ]`.** Under independent values with continuous, strictly
positive densities of mass one on `[a i, b i]`, `0 ≤ a i < b i`, the expected actual payments, in
original units, of a sequential posted-price mechanism in any order whose prices are at least the
lower endpoints equal its expected virtual surplus `E[∑ᵢ φᵢ(vᵢ) xᵢ(v)]`: Myerson's revenue identity,
in which every lowest type `a i` has zero utility. -/
theorem sequentialPostedPriceRevenue_eq_integral_virtualValue_Icc (ha : ∀ i, 0 ≤ a i)
    (hab : ∀ i, a i < b i) (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    (σ : Equiv.Perm (Fin n)) {p : Fin n → ℝ} (hp : ∀ i, a i ≤ p i) :
    sequentialPostedPriceRevenue (valueLaw f a b) σ p =
      ∫ t, ∑ i, virtualValue (f i) (a i) (b i) (hf1 i) (t i) *
        (sequentialPostedPrice σ p).alloc t i ∂(Measure.pi (valueLaw f a b)) := by
  have hadm := isFeasibleBICIRIcc_sequentialPostedPrice ha hab hfc hfpos hf1 σ p
  unfold sequentialPostedPriceRevenue
  rw [integral_sum_payment_eq f a b hab hfc hfpos hf1 hadm.measurable_alloc
    (fun t i => sequentialPostedPrice_alloc_mem_Icc σ p t i) hadm.integrable_pay
    hadm.integrable_pay_update hadm.bic]
  rw [Finset.sum_eq_zero fun i _ => sequentialPostedPrice_truthfulUtility_left σ hp _ i,
    sub_zero]

/-! ### Virtual prizes and the optimal revenue on `[aᵢ, bᵢ]` -/

variable (f a b) in
/-- **Virtual prize on `[aᵢ, bᵢ]`**: the positive part of bidder `i`'s virtual score `scoreIcc` at
its value; for a value in `[a i, b i]` it is `φᵢ(tᵢ)⁺` (`virtualPrizeIcc_of_mem`). -/
noncomputable def virtualPrizeIcc (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1) (i : Fin n)
    (t : Fin n → ℝ) : ℝ :=
  max (scoreIcc f a b hf1 i (t i)) 0

/-- For a value `t i ∈ [a i, b i]`, the virtual prize is `φᵢ(tᵢ)⁺`. -/
theorem virtualPrizeIcc_of_mem {hf1 : ∀ i, ∫ t in a i..b i, f i t = 1} {i : Fin n}
    {t : Fin n → ℝ} (ht : t i ∈ Icc (a i) (b i)) :
    virtualPrizeIcc f a b hf1 i t = max (virtualValue (f i) (a i) (b i) (hf1 i) (t i)) 0 := by
  rw [virtualPrizeIcc, scoreIcc_of_mem i ht]

/-- For densities continuous and strictly positive on `[a i, b i]`, `a i < b i`, of mass one, the
virtual prizes are measurable. -/
theorem measurable_virtualPrizeIcc (hab : ∀ i, a i < b i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    (i : Fin n) : Measurable (virtualPrizeIcc f a b hf1 i) :=
  ((measurable_scoreIcc hab hfc hfpos i).comp (measurable_pi_apply i)).max measurable_const

/-- For densities continuous and strictly positive on `[a i, b i]`, `a i < b i`, of mass one, the
virtual prizes are integrable under the product of the value laws. -/
theorem integrable_virtualPrizeIcc (hab : ∀ i, a i < b i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    (i : Fin n) : Integrable (virtualPrizeIcc f a b hf1 i) (Measure.pi (valueLaw f a b)) := by
  have : ∀ j, IsProbabilityMeasure (valueLaw f a b j) := fun j =>
    isProbabilityMeasure_valueLaw (hab j) (hfc j) (hfpos j) (hf1 j)
  obtain ⟨C, hC⟩ := exists_abs_scoreIcc_le (hf1 := hf1) hab hfc hfpos i
  refine Integrable.of_bound (measurable_virtualPrizeIcc hab hfc hfpos hf1 i).aestronglyMeasurable
    C (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (hC _)) ((abs_nonneg _).trans (hC 0))

/-- For densities continuous and strictly positive on `[a i, b i]`, `a i < b i`, of mass one, the
virtual prizes of different bidders are independent under the product of the value laws. -/
theorem iIndepFun_virtualPrizeIcc (hab : ∀ i, a i < b i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1) :
    iIndepFun (virtualPrizeIcc f a b hf1) (Measure.pi (valueLaw f a b)) := by
  have : ∀ j, IsProbabilityMeasure (valueLaw f a b j) := fun j =>
    isProbabilityMeasure_valueLaw (hab j) (hfc j) (hfpos j) (hf1 j)
  exact iIndepFun_pi (X := fun i z => max (scoreIcc f a b hf1 i z) 0) fun i =>
    ((measurable_scoreIcc hab hfc hfpos i).max measurable_const).aemeasurable

/-- **The optimal revenue on `[aᵢ, bᵢ]` is the prophet's expected prize.** With at least one bidder,
under independent values with continuous, strictly positive densities `f i` of mass one on
`[a i, b i]`, `0 ≤ a i < b i`, and nondecreasing virtual values on the supports (regularity), the
expected revenue of the virtual-score auction `optimalPayIcc`, which is the optimal expected revenue
(`integral_sum_pay_le_optimalIcc`), equals `E[maxᵢ φᵢ(vᵢ)⁺]`. -/
theorem integral_sum_optimalPayIcc_eq_integral_sup' [Nonempty (Fin n)] (ha : ∀ i, 0 ≤ a i)
    (hab : ∀ i, a i < b i) (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    (hreg : ∀ i, MonotoneOn (virtualValue (f i) (a i) (b i) (hf1 i)) (Icc (a i) (b i))) :
    ∫ t, ∑ i, optimalPayIcc f a b hf1 t i ∂(Measure.pi (valueLaw f a b)) =
      ∫ t, Finset.univ.sup' Finset.univ_nonempty (fun i => virtualPrizeIcc f a b hf1 i t)
        ∂(Measure.pi (valueLaw f a b)) := by
  have : ∀ j, IsProbabilityMeasure (valueLaw f a b j) := fun j =>
    isProbabilityMeasure_valueLaw (hab j) (hfc j) (hfpos j) (hf1 j)
  rw [integral_sum_optimalPayIcc_eq ha hab hfc hfpos hreg]
  refine integral_congr_ae ?_
  filter_upwards [ae_forall_mem_Ioo_valueLaw hab hfc hfpos hf1] with t ht'
  have ht : ∀ i, t i ∈ Icc (a i) (b i) := fun i => Ioo_subset_Icc_self (ht' i)
  have e : ∀ i, virtualValue (f i) (a i) (b i) (hf1 i) (t i) = scoreIcc f a b hf1 i (t i) :=
    fun i => (scoreIcc_of_mem i (ht i)).symm
  simp only [e, optimalAllocIcc, scoreAlloc]
  exact sum_mul_scoreWinAlloc_eq_sup' (fun j => scoreIcc f a b hf1 j (t j))

/-! ### The prophet bound on `[aᵢ, bᵢ]` -/

/-- **The first acceptor is the first prize above the cutoff** on `[aᵢ, bᵢ]`. For regular value laws
`hR` whose densities are continuous and strictly positive on the closed supports, a positive cutoff
`τ` and a value profile `t` in the open intervals `(a i, b i)`, the single-threshold rule that
accepts the first virtual prize in `[τ, ∞)` in the order `σ` collects exactly `∑ᵢ φᵢ(tᵢ) xᵢ(t)` for
the sequential posted-price mechanism at the reserve prices `rᵢ(τ)`. Ties are accepted by both. The
cutoff must be positive: at `τ = 0` the prize `0` of a bidder with negative virtual value would be
accepted. -/
theorem singleThresholdReward_virtualPrizeIcc_eq (hR : RegularValues f a b)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (σ : Equiv.Perm (Fin n)) {τ : ℝ}
    (hτ : 0 < τ) {t : Fin n → ℝ} (ht : ∀ i, t i ∈ Ioo (a i) (b i)) :
    singleThresholdReward (fun k => virtualPrizeIcc f a b hR.one (σ k)) (Ici τ) t =
      ∑ i, virtualValue (f i) (a i) (b i) (hR.one i) (t i) *
        (sequentialPostedPrice σ fun i => hR.reservePrice i τ).alloc t i := by
  classical
  have hacc : ∀ j, hR.reservePrice j τ ≤ t j ↔ virtualPrizeIcc f a b hR.one j t ∈ Ici τ := by
    intro j
    rw [hR.reservePrice_le_iff_of_continuousOn hfc hfpos j τ (ht j), mem_Ici,
      virtualPrizeIcc_of_mem (Ioo_subset_Icc_self (ht j)), le_max_iff]
    exact ⟨Or.inl, fun hj => hj.elim id fun h0 => absurd h0 (not_le.2 hτ)⟩
  unfold singleThresholdReward
  rw [← Equiv.sum_comp σ.symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.apply_symm_apply]
  by_cases hb : IsFirstAcceptor σ (fun i => hR.reservePrice i τ) t i
  · rw [sequentialPostedPrice_alloc_of_isFirstAcceptor (b := t) (i := i) hb, mul_one]
    have hmem : t ∈ {η | virtualPrizeIcc f a b hR.one i η ∈ Ici τ ∧
        ∀ l, l < σ.symm i → virtualPrizeIcc f a b hR.one (σ l) η ∉ Ici τ} := by
      refine ⟨(hacc i).1 hb.1, fun l hl hl' => ?_⟩
      have hlt := hb.2 (σ l) (by rwa [Equiv.symm_apply_apply])
      exact absurd ((hacc (σ l)).2 hl') (not_le.2 hlt)
    rw [Set.indicator_of_mem hmem]
    have hsc : τ ≤ hR.virtual i (t i) :=
      (hR.reservePrice_le_iff_of_continuousOn hfc hfpos i τ (ht i)).1 hb.1
    rw [virtualPrizeIcc_of_mem (Ioo_subset_Icc_self (ht i)), max_eq_left (hτ.le.trans hsc)]
  · rw [sequentialPostedPrice_alloc_of_not_isFirstAcceptor (b := t) (i := i) hb, mul_zero]
    have hnot : t ∉ {η | virtualPrizeIcc f a b hR.one i η ∈ Ici τ ∧
        ∀ l, l < σ.symm i → virtualPrizeIcc f a b hR.one (σ l) η ∉ Ici τ} := by
      rintro ⟨h1, h2⟩
      refine hb ⟨(hacc i).2 h1, fun j hj => lt_of_not_ge fun hle => ?_⟩
      have := h2 (σ.symm j) hj
      rw [Equiv.apply_symm_apply] at this
      exact this ((hacc j).1 hle)
    exact Set.indicator_of_notMem hnot _

/-- **Prophet prices on `[aᵢ, bᵢ]`**: the reserve prices `rᵢ(τ)` of
`UnitDemandPricing.RegularValues.reservePrice` at the cutoff `τ = R / 2`, where `R` is the expected
revenue of the virtual-score auction `optimalPayIcc` under the product of the value laws. They do
not depend on any order. Each price is at least `a i` (`left_le_prophetPriceIcc`); if no interior
value reaches `τ`, the price is `max τ (b i) ≥ b i`. Under the hypotheses of
`half_integral_sum_optimalPayIcc_le_sequentialPostedPriceRevenue`, `R` is the optimal expected
revenue and, with at least one bidder, equals `E[maxᵢ φᵢ(vᵢ)⁺]`. -/
noncomputable def prophetPriceIcc (hR : RegularValues f a b) (i : Fin n) : ℝ :=
  hR.reservePrice i
    ((∫ t, ∑ j, optimalPayIcc f a b hR.one t j ∂(Measure.pi (valueLaw f a b))) / 2)

/-- Prophet prices are at least the lower endpoints `a i`. -/
theorem left_le_prophetPriceIcc (hR : RegularValues f a b) (i : Fin n) :
    a i ≤ prophetPriceIcc hR i :=
  hR.left_le_reservePrice i _

/-- **Sequential posted prices earn half of the optimal revenue on `[aᵢ, bᵢ]`.** For any number of
bidders, under independent values with continuous, strictly positive densities `f i` of mass one on
`[a i, b i]`, `0 ≤ a i < b i`, and nondecreasing virtual values on the supports (regularity), in
every order `σ` the expected actual payments, in original units, of the sequential posted-price
mechanism at the prophet prices are at least half the expected revenue of the virtual-score auction
`optimalPayIcc`, which is the optimal expected revenue. The prices are the same for every order;
their cutoff is half that revenue, which, with at least one bidder, equals half the expected maximal
virtual prize. -/
theorem half_integral_sum_optimalPayIcc_le_sequentialPostedPriceRevenue (ha : ∀ i, 0 ≤ a i)
    (hab : ∀ i, a i < b i) (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    (hreg : ∀ i, MonotoneOn (virtualValue (f i) (a i) (b i) (hf1 i)) (Icc (a i) (b i)))
    (σ : Equiv.Perm (Fin n)) :
    (∫ t, ∑ i, optimalPayIcc f a b hf1 t i ∂(Measure.pi (valueLaw f a b))) / 2 ≤
      sequentialPostedPriceRevenue (valueLaw f a b) σ
        (prophetPriceIcc (RegularValues.of_continuousOn hab hfc hfpos hf1 hreg)) := by
  set hR := RegularValues.of_continuousOn hab hfc hfpos hf1 hreg
  have : ∀ j, IsProbabilityMeasure (valueLaw f a b j) := fun j =>
    isProbabilityMeasure_valueLaw (hab j) (hfc j) (hfpos j) (hf1 j)
  have hrev0 : 0 ≤ sequentialPostedPriceRevenue (valueLaw f a b) σ (prophetPriceIcc hR) :=
    sequentialPostedPriceRevenue_nonneg _ (σ := σ) fun i =>
      (ha i).trans (left_le_prophetPriceIcc hR i)
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · have h0 : ∫ t, ∑ i, optimalPayIcc f a b hf1 t i ∂(Measure.pi (valueLaw f a b)) = 0 := by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, integral_zero]
    rw [h0, zero_div]
    exact hrev0
  have hE := integral_sum_optimalPayIcc_eq_integral_sup' ha hab hfc hfpos hf1 hreg
  have hOPT0 : 0 ≤ ∫ t, ∑ i, optimalPayIcc f a b hf1 t i ∂(Measure.pi (valueLaw f a b)) := by
    rw [hE]
    exact integral_nonneg fun t => (le_max_right _ _).trans
      (Finset.le_sup' (fun i => virtualPrizeIcc f a b hf1 i t)
        (Finset.mem_univ (Classical.arbitrary _)))
  rcases hOPT0.eq_or_lt with h0 | hpos
  · rw [← h0, zero_div]
    exact hrev0
  set τ := (∫ t, ∑ i, optimalPayIcc f a b hf1 t i ∂(Measure.pi (valueLaw f a b))) / 2
    with hτdef
  have hτ : 0 < τ := half_pos hpos
  let Y : Fin n → (Fin n → ℝ) → ℝ := fun k => virtualPrizeIcc f a b hf1 (σ k)
  have hsup : ∀ t, Finset.univ.sup' Finset.univ_nonempty (fun k => Y k t) =
      Finset.univ.sup' Finset.univ_nonempty (fun i => virtualPrizeIcc f a b hf1 i t) := by
    intro t
    refine le_antisymm (Finset.sup'_le _ _ fun k _ =>
      Finset.le_sup' (fun i => virtualPrizeIcc f a b hf1 i t) (Finset.mem_univ (σ k)))
      (Finset.sup'_le _ _ fun i _ => ?_)
    have := Finset.le_sup' (fun k => Y k t) (Finset.mem_univ (σ.symm i))
    simp only [Y, Equiv.apply_symm_apply] at this
    exact this
  have hY := single_threshold_prophet_inequality Y
    (fun k => measurable_virtualPrizeIcc hab hfc hfpos hf1 (σ k))
    (fun k => integrable_virtualPrizeIcc hab hfc hfpos hf1 (σ k))
    (ae_of_all _ fun t k => le_max_right _ _)
    ((iIndepFun_virtualPrizeIcc hab hfc hfpos hf1).precomp σ.injective)
  have hp : (∫ t, Finset.univ.sup' Finset.univ_nonempty (fun k => Y k t)
      ∂(Measure.pi (valueLaw f a b))) / 2 = τ := by
    rw [show (fun t => Finset.univ.sup' Finset.univ_nonempty (fun k => Y k t)) =
        fun t => Finset.univ.sup' Finset.univ_nonempty (fun i => virtualPrizeIcc f a b hf1 i t)
        from funext hsup, ← hE]
  have hreward : τ ≤ ∫ t, singleThresholdReward Y (Ici τ) t ∂(Measure.pi (valueLaw f a b)) := by
    have := hY (Ici τ) measurableSet_Ici (by rw [hp]; exact Ioi_subset_Ici_self) (by rw [hp])
    rwa [hp] at this
  have hprice : prophetPriceIcc hR = fun i => hR.reservePrice i τ := rfl
  calc τ ≤ ∫ t, singleThresholdReward Y (Ici τ) t ∂(Measure.pi (valueLaw f a b)) := hreward
    _ = ∫ t, ∑ i, virtualValue (f i) (a i) (b i) (hf1 i) (t i) *
          (sequentialPostedPrice σ fun i => hR.reservePrice i τ).alloc t i
          ∂(Measure.pi (valueLaw f a b)) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_forall_mem_Ioo_valueLaw hab hfc hfpos hf1] with t ht
      exact singleThresholdReward_virtualPrizeIcc_eq hR hfc hfpos σ hτ ht
    _ = sequentialPostedPriceRevenue (valueLaw f a b) σ (prophetPriceIcc hR) := by
      rw [hprice]
      exact (sequentialPostedPriceRevenue_eq_integral_virtualValue_Icc ha hab hfc hfpos hf1 σ
        fun i => hR.left_le_reservePrice i τ).symm

/-- **Half of every admissible mechanism's revenue on `[aᵢ, bᵢ]`.** For any number of bidders, under
independent values with continuous, strictly positive densities `f i` of mass one on `[a i, b i]`,
`0 ≤ a i < b i`, and nondecreasing virtual values on the supports (regularity), in every order `σ`
the sequential posted-price mechanism at the prophet prices (the same prices for every order) earns,
in original units, at least half the expected revenue of every feasible Bayesian
incentive-compatible, interim individually rational mechanism with integrable payments
(`IsFeasibleBICIRIcc f a b`) under the same product of value laws. -/
theorem half_integral_sum_pay_le_sequentialPostedPriceRevenue_Icc (ha : ∀ i, 0 ≤ a i)
    (hab : ∀ i, a i < b i) (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    (hreg : ∀ i, MonotoneOn (virtualValue (f i) (a i) (b i) (hf1 i)) (Icc (a i) (b i)))
    (σ : Equiv.Perm (Fin n)) {p x : (Fin n → ℝ) → Fin n → ℝ}
    (hadm : IsFeasibleBICIRIcc f a b p x) :
    (∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw f a b))) / 2 ≤
      sequentialPostedPriceRevenue (valueLaw f a b) σ
        (prophetPriceIcc (RegularValues.of_continuousOn hab hfc hfpos hf1 hreg)) := by
  have h1 := integral_sum_pay_le_optimalIcc ha hab hfc hfpos hreg hadm
  have h2 := half_integral_sum_optimalPayIcc_le_sequentialPostedPriceRevenue ha hab hfc hfpos hf1
    hreg σ
  linarith

/-- **A fixed-order sequential posted-price mechanism with half of the optimal revenue on
`[aᵢ, bᵢ]`.** Under independent values with continuous, strictly positive densities `f i` of mass
one on `[a i, b i]`, `0 ≤ a i < b i`, and nondecreasing virtual values on the supports (regularity),
in every order `σ` there are prices, each at least the lower endpoint, whose sequential posted-price
mechanism is admissible, DSIC, individually rational and normalized, gives every lowest type zero
interim utility, and earns, in original units, at least half the expected revenue of every
admissible mechanism. The witness is `prophetPriceIcc`, which does not depend on `σ`. -/
theorem exists_sequentialPostedPrice_half_optimalRevenue_Icc (ha : ∀ i, 0 ≤ a i)
    (hab : ∀ i, a i < b i) (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    (hreg : ∀ i, MonotoneOn (virtualValue (f i) (a i) (b i) (hf1 i)) (Icc (a i) (b i)))
    (σ : Equiv.Perm (Fin n)) :
    ∃ q : Fin n → ℝ, (∀ i, a i ≤ q i) ∧
      IsFeasibleBICIRIcc f a b (sequentialPostedPrice σ q).alloc (sequentialPostedPrice σ q).pay ∧
      (sequentialPostedPrice σ q).IsDSIC ∧ (sequentialPostedPrice σ q).IsIndividuallyRational ∧
      (sequentialPostedPrice σ q).IsNormalized ∧
      (∀ i, truthfulUtility
        (interimAlloc (Measure.pi (valueLaw f a b)) (sequentialPostedPrice σ q).alloc i)
        (interimPayment (Measure.pi (valueLaw f a b)) (sequentialPostedPrice σ q).pay i)
        (a i) = 0) ∧
      ∀ p x : (Fin n → ℝ) → Fin n → ℝ, IsFeasibleBICIRIcc f a b p x →
        (∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw f a b))) / 2 ≤
          sequentialPostedPriceRevenue (valueLaw f a b) σ q := by
  set hR := RegularValues.of_continuousOn hab hfc hfpos hf1 hreg
  exact ⟨prophetPriceIcc hR, left_le_prophetPriceIcc hR,
    isFeasibleBICIRIcc_sequentialPostedPrice ha hab hfc hfpos hf1 σ _,
    sequentialPostedPrice_isDSIC (σ := σ) (p := _),
    sequentialPostedPrice_isIndividuallyRational (σ := σ) (p := _),
    sequentialPostedPrice_isNormalized (σ := σ) (p := _)
      fun i => (ha i).trans (left_le_prophetPriceIcc hR i),
    fun i => sequentialPostedPrice_truthfulUtility_left σ (left_le_prophetPriceIcc hR) _ i,
    fun _ _ hadm =>
      half_integral_sum_pay_le_sequentialPostedPriceRevenue_Icc ha hab hfc hfpos hf1 hreg σ hadm⟩

end Interval

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
