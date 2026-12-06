/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.BulowKlempererRaw
public import MathlibExt.GameTheory.MechanismDesign.SequentialPostedPriceRevenue
import MathlibExt.GameTheory.MechanismDesign.InterimOfDominant
import MathlibExt.GameTheory.MechanismDesign.SequentialPostedPriceProphet

/-! # Anonymous pricing, the optimum and one more bidder, for raw-regular laws

Let `n` bidders have independent values from a common probability law `ν` on `[0, ∞)` whose raw
revenue curve is concave (`IsRegular ν`). Then the expected revenues satisfy

`AP_n(ν) ≤ OPT_n(ν) ≤ Vickrey_{n+1}(ν)`.

* `AP_n(ν)` is `anonymousPricingBenchmark`: the supremum over common prices `p ≥ 0` of the expected
  anonymous receipt. A bid equal to the price buys.
* `OPT_n(ν)` is `rawOptimalRevenue ν n`: the supremum in `ℝ≥0∞` of the expected total payment over
  the mechanisms of the class `IsRawAdmissible ν n` of `BulowKlempererRaw`. A negative expected
  payment counts as `0`, as in the pricing benchmarks.
* `Vickrey_{n+1}(ν)` is the expected second-price revenue with `n + 1` such bidders and no reserve.

**Lower inequality.** Each common price, run as the first-acceptor mechanism `sequentialPostedPrice`
with a constant offer, belongs to `IsRawAdmissible ν n`
(`isRawAdmissible_sequentialPostedPrice_const`). Its truthfulness and participation conditions
follow from dominant-strategy incentive compatibility and ex post individual rationality by
integration (`InterimOfDominant`).

**Upper inequality.** This is `raw_bulowKlemperer`.

No density, bounded support or finite mean is assumed, and atoms are allowed. Neither supremum is
claimed to be attained. `rawOptimalRevenue` is the optimum of this class only; it is not identified
with any other optimal-revenue notion.

## References

The comparison of the optimal mechanism with a second-price auction that has one more bidder is
due to Bulow and Klemperer; Roughgarden presents it. Both are cited here for that economic
comparison only. The raw-law class `IsRawAdmissible` and the inclusion of anonymous pricing in it
are formulations of this library, not statements quoted from these sources.

* J. Bulow and P. Klemperer, "Auctions versus negotiations", *American Economic Review* 86(1)
  (1996), 180–194, Section II.
* T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford University, Fall 2013, Lecture 6,
  Theorem 4.1.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

namespace MathlibExt.GameTheory.MechanismDesign.BulowKlemperer

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {n : ℕ}

local notation "law" m => Measure.pi (fun _ : Fin m => ν)

/-- Own-report slices of the first-acceptor allocation and payment are bounded and measurable,
so they are integrable under any finite product of probability laws. -/
private theorem integrable_slices (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    Integrable (fun t => (sequentialPostedPrice σ p).alloc (Function.update t i s) i) (law n) ∧
      Integrable (fun t => (sequentialPostedPrice σ p).pay (Function.update t i s) i) (law n) := by
  have hu : Measurable fun t : Fin n → ℝ => Function.update t i s := measurable_update_left
  refine ⟨Integrable.of_bound ((measurable_sequentialPostedPrice_alloc σ p i).comp
    hu).aestronglyMeasurable 1 (ae_of_all _ fun t => ?_), Integrable.of_bound
    ((measurable_sequentialPostedPrice_pay σ p i).comp hu).aestronglyMeasurable |p i|
    (ae_of_all _ fun t => ?_)⟩
  · have hz := sequentialPostedPrice_alloc_mem_Icc σ p (Function.update t i s) i
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith [hz.1], hz.2⟩
  · rw [Real.norm_eq_abs]
    exact abs_sequentialPostedPrice_pay_le σ p (Function.update t i s) i

/-- **A common price is admissible.** Let `ν` be a probability law on `[0, ∞)`. For every order `σ`
and every common price `c`, the first-acceptor mechanism `sequentialPostedPrice σ (fun _ => c)`
with `n` bidders belongs to `IsRawAdmissible ν n`. The anonymous pricing benchmark uses `c ≥ 0`,
but the sign of `c` is not needed here.

* Its allocation is measurable and feasible.
* Its payments are jointly integrable, and its payment slice at every nonnegative report is
  integrable.
* For each bidder and `ν`-almost every true type, truth maximizes interim utility against every
  nonnegative alternative report, and truthful interim utility is nonnegative.

The incentive conditions come from `sequentialPostedPrice_isDSIC` and
`sequentialPostedPrice_isIndividuallyRational` by integration against the product law. -/
theorem isRawAdmissible_sequentialPostedPrice_const (h0 : ν (Iio 0) = 0)
    (σ : Equiv.Perm (Fin n)) (c : ℝ) :
    IsRawAdmissible ν n (sequentialPostedPrice σ fun _ => c).alloc
      (sequentialPostedPrice σ fun _ => c).pay := by
  set M := sequentialPostedPrice σ fun _ => c
  have hν : ∀ᵐ t ∂ν, t ∈ Ici (0 : ℝ) := by
    rw [ae_iff]
    have he : {t : ℝ | ¬ t ∈ Ici (0 : ℝ)} = Iio 0 := by ext t; simp
    rw [he]; exact h0
  have hpos : ∀ᵐ t ∂(law n), ∀ j, 0 ≤ t j := ae_forall_mem ν hν
  have hpa := fun i s => (integrable_slices (ν := ν) σ (fun _ => c) i s).1
  have hpx := fun i s => (integrable_slices (ν := ν) σ (fun _ => c) i s).2
  refine ⟨fun i => ?_, fun t i => ?_, fun t => ?_, fun i => ?_, fun i s _ => hpx i s,
    fun i => ?_, fun i => ?_⟩
  · exact measurable_sequentialPostedPrice_alloc σ _ i
  · exact sequentialPostedPrice_alloc_mem_Icc σ _ t i
  · rw [sum_alloc_sequentialPostedPrice_const]
    split_ifs <;> norm_num
  · exact integrable_sequentialPostedPrice_pay (fun _ : Fin n => ν) σ _ i
  · filter_upwards [hν] with t ht s hs
    have hIC := QuasilinearMechanism.isIncentiveCompatibleOn_interim_of_isDSIC M
      (sequentialPostedPrice_isDSIC σ _) (law n) hpos (a := 0) (b := max s t) le_rfl i
      (fun s _ => hpa i s) (fun s _ => hpx i s)
    exact hIC s ⟨hs, le_max_left _ _⟩ t ⟨ht, le_max_right _ _⟩
  · filter_upwards [hν] with t ht
    exact QuasilinearMechanism.truthfulUtility_interim_nonneg_of_isIndividuallyRational M
      (sequentialPostedPrice_isIndividuallyRational σ _) (law n) hpos i ht (hpa i t) (hpx i t)

/-- **The optimal revenue over the raw-admissible class.** This is the supremum in `ℝ≥0∞`, over
all allocation and payment rules `(p, x)` with `IsRawAdmissible ν n p x`, of `ENNReal.ofReal` of
the integral of total payments under the product of `n` copies of `ν`. Negative integrals count
as zero. For a probability law these integrals are expectations; the definition itself accepts
any measure. It does not require a maximizing mechanism. -/
noncomputable def rawOptimalRevenue (ν : Measure ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨆ (p : (Fin n → ℝ) → Fin n → ℝ) (x : (Fin n → ℝ) → Fin n → ℝ) (_ : IsRawAdmissible ν n p x),
    ENNReal.ofReal (∫ t, ∑ i, x t i ∂Measure.pi (fun _ : Fin n => ν))

omit [IsProbabilityMeasure ν] in
/-- For any measure `ν`, if the allocation and payments satisfy `IsRawAdmissible ν n`, then
`ENNReal.ofReal` of the total-payment integral under the product of `n` copies of `ν` is at most
`rawOptimalRevenue ν n`. For a probability law this integral is an expected payment. -/
theorem ofReal_integral_le_rawOptimalRevenue {p x : (Fin n → ℝ) → Fin n → ℝ}
    (hM : IsRawAdmissible ν n p x) :
    ENNReal.ofReal (∫ t, ∑ i, x t i ∂(law n)) ≤ rawOptimalRevenue ν n :=
  le_iSup_of_le p <| le_iSup_of_le x <| le_iSup_of_le hM le_rfl

omit [IsProbabilityMeasure ν] in
/-- For any measure `ν`, a bound `c : ℝ≥0∞` on `ENNReal.ofReal` of every raw-admissible
mechanism's total-payment integral under the product of `n` copies of `ν` bounds the supremum
`rawOptimalRevenue ν n`. No normalization, finiteness of `c`, or attainment is required. -/
theorem rawOptimalRevenue_le {c : ℝ≥0∞}
    (h : ∀ p x, IsRawAdmissible ν n p x → ENNReal.ofReal (∫ t, ∑ i, x t i ∂(law n)) ≤ c) :
    rawOptimalRevenue ν n ≤ c :=
  iSup_le fun p => iSup_le fun x => iSup_le fun hM => h p x hM

/-- **The Bulow–Klemperer comparison with anonymous pricing, for raw-regular laws.** Let `n`
bidders have independent values from a law `ν` on `[0, ∞)` with a concave raw revenue curve. The
supremum of expected receipts at common prices `c ≥ 0` (ties buy) is at most the supremum of
expected payments over `IsRawAdmissible ν n`. That supremum is at most the expected revenue of
the no-reserve second-price auction with one more independent bidder from the same law. The
comparison uses `ℝ≥0∞` and `ENNReal.ofReal` of each payment integral. It is not a comparison at
each profile; it neither asserts strictness nor requires attainment, a density or a finite mean.

Source: Bulow and Klemperer, *American Economic Review* 86(1) (1996), Section II; Roughgarden,
CS364A, Fall 2013, Lecture 6, Theorem 4.1, for the economic upper comparison. The raw-law form is
`raw_bulowKlemperer`. The lower comparison is this library's common-price inclusion. -/
theorem anonymousPricingBenchmark_le_rawOptimalRevenue_le_vickrey (h0 : ν (Iio 0) = 0)
    (hr : IsRegular ν) :
    anonymousPricingBenchmark (fun _ : Fin n => ν) ≤ rawOptimalRevenue ν n ∧
      rawOptimalRevenue ν n ≤ ENNReal.ofReal (∫ t, vickreyPrice t ∂(law (n+1))) := by
  refine ⟨(anonymousPricingBenchmark_le_iff _).mpr fun c _ => ?_,
    rawOptimalRevenue_le fun _ _ hM => ENNReal.ofReal_le_ofReal (raw_bulowKlemperer h0 hr hM)⟩
  rw [← sequentialPostedPriceRevenue_const (fun _ : Fin n => ν) 1 c]
  exact ofReal_integral_le_rawOptimalRevenue (isRawAdmissible_sequentialPostedPrice_const h0 1 c)

end MathlibExt.GameTheory.MechanismDesign.BulowKlemperer
