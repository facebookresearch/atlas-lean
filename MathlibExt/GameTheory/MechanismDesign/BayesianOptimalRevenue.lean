/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.TriangularOptimalAuction
public import MathlibExt.GameTheory.MechanismDesign.BulowKlempererSandwich

/-! # The Bayesian optimal revenue for independent, possibly nonidentical, laws

For a finite family of marginal measures `ν i`, `bayesianOptimalRevenue ν` takes the supremum
in `ℝ≥0∞` of `ENNReal.ofReal` of the signed total-payment integral under `Measure.pi ν`, over
`IsBayesianAdmissible ν p x`. For probability marginals this integral is the expected total payment
of independent buyers, who may have different laws. The mechanism class requires:

* measurable, ex post feasible allocations;
* jointly integrable payments, with integrable own-report slices at every nonnegative report;
* Bayesian incentive compatibility at `ν i`-almost every type against every nonnegative report;
* interim individual rationality at `ν i`-almost every type.

Payments may be negative, and a mechanism with negative expected revenue contributes `0`. This is
the same convention as `anonymousPricingBenchmark` and `sequentialPostedPriceBenchmark`. No
finiteness is claimed in general: the supremum may be `⊤`.

* `sequentialPostedPriceBenchmark_le_bayesianOptimalRevenue`: every fixed order with nonnegative
  personal offers earns at most the optimum. So does every nonnegative common price
  (`anonymousPricingBenchmark_le_bayesianOptimalRevenue`). Laws on `[0, ∞)` are required; no
  regularity is needed.
* `isBayesianAdmissible_const_iff`: for a common law `ν`, the class is exactly the raw class
  `BulowKlemperer.IsRawAdmissible ν n`. Hence `bayesianOptimalRevenue_const`: the optimum is
  `BulowKlemperer.rawOptimalRevenue ν n`, and the i.i.d. comparison
  `anonymousPricingBenchmark_le_rawOptimalRevenue_le_vickrey` is the identical-law case.

This is the Bayesian benchmark used for Unit 2 of *Simple versus optimal mechanisms*: feasible
mechanisms with almost-everywhere truthful types, all nonnegative alternative reports, interim
individual rationality and the stated joint and slice integrability conditions.
It does not identify the optimum with any other class,
such as density-based or carrier-only incentive conditions, or one-buyer dominant-strategy
mechanisms with positive-part revenue.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.GameTheory.MechanismDesign.SingleParameter

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

variable {n : ℕ}

/-- **The Bayesian optimal revenue.** For any finite family of measures `ν`, take the supremum
in `ℝ≥0∞` of `ENNReal.ofReal` of the total-payment integral under `Measure.pi ν` over mechanisms
in `IsBayesianAdmissible ν`. For probability marginals the integral is expected total payment;
a negative value contributes zero. No finite upper bound or maximizer is assumed. The allocation
is jointly measurable and feasible at every profile. Payments are jointly integrable, with an
integrable own-report slice at every nonnegative report. For almost every own type the truthful
report is at least as good as every nonnegative report, and truthful interim utility is nonnegative.

Source: *Simple versus optimal mechanisms*, Unit 2, “Benchmarks as mechanisms”. This definition
fixes the precise Bayesian class and integrability convention for the formal benchmark. -/
noncomputable def bayesianOptimalRevenue (ν : Fin n → Measure ℝ) : ℝ≥0∞ :=
  ⨆ (p : (Fin n → ℝ) → Fin n → ℝ) (x : (Fin n → ℝ) → Fin n → ℝ)
    (_ : IsBayesianAdmissible ν p x), ENNReal.ofReal (∫ t, ∑ i, x t i ∂Measure.pi ν)

/-- For any family of marginal measures, the nonnegative part of the total-payment integral of
an `IsBayesianAdmissible` mechanism is at most `bayesianOptimalRevenue`. Under probability
marginals this bounds the nonnegative part of its expected revenue. -/
theorem ofReal_integral_le_bayesianOptimalRevenue {ν : Fin n → Measure ℝ}
    {p x : (Fin n → ℝ) → Fin n → ℝ} (hM : IsBayesianAdmissible ν p x) :
    ENNReal.ofReal (∫ t, ∑ i, x t i ∂Measure.pi ν) ≤ bayesianOptimalRevenue ν :=
  le_iSup_of_le p <| le_iSup_of_le x <| le_iSup_of_le hM le_rfl

/-- For any family of marginal measures, if `c : ℝ≥0∞` bounds the nonnegative part of the
total-payment integral of every `IsBayesianAdmissible` mechanism, it bounds their supremum.
For probability marginals these are positive parts of expectations, not expectations of positive
parts. -/
theorem bayesianOptimalRevenue_le {ν : Fin n → Measure ℝ} {c : ℝ≥0∞}
    (h : ∀ p x, IsBayesianAdmissible ν p x →
      ENNReal.ofReal (∫ t, ∑ i, x t i ∂Measure.pi ν) ≤ c) :
    bayesianOptimalRevenue ν ≤ c :=
  iSup_le fun p => iSup_le fun x => iSup_le fun hM => h p x hM

/-- For a finite family of marginal measures `ν`, suppose `w : ℝ` is the least upper bound
of the signed total-payment integrals under `Measure.pi ν` of all `IsBayesianAdmissible ν`
mechanisms. Then `bayesianOptimalRevenue ν = ENNReal.ofReal w`. For probability marginals these
integrals are expected revenues; no mechanism is required to attain `w`. -/
theorem bayesianOptimalRevenue_eq_of_isLUB {ν : Fin n → Measure ℝ} {w : ℝ}
    (h : IsLUB {a | ∃ p x, IsBayesianAdmissible ν p x ∧ ∫ t, ∑ i, x t i ∂Measure.pi ν = a} w) :
    bayesianOptimalRevenue ν = ENNReal.ofReal w := by
  have hu : bayesianOptimalRevenue ν ≤ ENNReal.ofReal w := by
    refine bayesianOptimalRevenue_le fun p x hm => ENNReal.ofReal_le_ofReal ?_
    exact h.1 ⟨p, x, hm, rfl⟩
  have ht : bayesianOptimalRevenue ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  apply le_antisymm hu
  apply (ENNReal.ofReal_le_iff_le_toReal ht).2
  apply h.2
  rintro a ⟨p, x, hm, rfl⟩
  exact (ENNReal.ofReal_le_iff_le_toReal ht).1 (ofReal_integral_le_bayesianOptimalRevenue hm)

variable (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]

/-- **Sequential posted prices earn at most the Bayesian optimum.** For independent probability
laws on `[0, ∞)`, possibly different, every order with nonnegative personal offers earns at most
`bayesianOptimalRevenue ν`, so the sequential posted-price benchmark does too. The proof uses
`sequentialPostedPrice_isBayesianAdmissible`; no regularity assumption is needed. -/
theorem sequentialPostedPriceBenchmark_le_bayesianOptimalRevenue (h0 : ∀ i, ν i (Iio 0) = 0) :
    sequentialPostedPriceBenchmark ν ≤ bayesianOptimalRevenue ν :=
  iSup₂_le fun y hy => ofReal_integral_le_bayesianOptimalRevenue
    (sequentialPostedPrice_isBayesianAdmissible ν h0 y.1 (Set.mem_prod.1 hy).2)

/-- **Anonymous pricing earns at most the Bayesian optimum**, for independent probability laws on
`[0, ∞)`, possibly different: a common price is the sequential posted price with equal offers. -/
theorem anonymousPricingBenchmark_le_bayesianOptimalRevenue (h0 : ∀ i, ν i (Iio 0) = 0) :
    anonymousPricingBenchmark ν ≤ bayesianOptimalRevenue ν :=
  (anonymousPricingBenchmark_le_sequentialPostedPriceBenchmark ν).trans
    (sequentialPostedPriceBenchmark_le_bayesianOptimalRevenue ν h0)

omit [∀ i, IsProbabilityMeasure (ν i)] in
/-- **Identical laws give the raw class.** For a common law `ν`, a mechanism is
`IsBayesianAdmissible (fun _ => ν)` exactly when it is `BulowKlemperer.IsRawAdmissible ν n`. The
fields match one by one. A nonnegative allocation with total at most `1` lies in `[0, 1]`, and
integrable slices at every report in `Ici 0` are the raw class's slices at every nonnegative
report. The incentive and participation conditions are literally the same. -/
theorem isBayesianAdmissible_const_iff (ν : Measure ℝ) {p x : (Fin n → ℝ) → Fin n → ℝ} :
    IsBayesianAdmissible (fun _ : Fin n => ν) p x ↔ BulowKlemperer.IsRawAdmissible ν n p x := by
  constructor
  · intro h
    exact ⟨h.measurable_alloc, h.alloc_mem_Icc, h.alloc_sum_le_one, h.integrable_pay,
      fun i s hs => h.integrable_pay_slices i s hs, h.bic, h.interim_ir⟩
  · intro h
    exact ⟨h.measurable_alloc, fun t i => (h.alloc_mem t i).1, h.sum_alloc_le, h.integrable_pay,
      fun i s hs => h.integrable_pay_update i s hs, h.bic, h.ir⟩

omit [∀ i, IsProbabilityMeasure (ν i)] in
/-- **A common marginal measure.** If each marginal is `ν`, the two suprema defined from the
Bayesian and raw classes agree. For a probability measure this is the i.i.d. identification
with `BulowKlemperer.rawOptimalRevenue ν n`. It does not identify the Bayesian and carrier-only
classes for different marginal laws. -/
theorem bayesianOptimalRevenue_const (ν : Measure ℝ) :
    bayesianOptimalRevenue (fun _ : Fin n => ν) = BulowKlemperer.rawOptimalRevenue ν n :=
  le_antisymm
    (bayesianOptimalRevenue_le fun _ _ hM => BulowKlemperer.ofReal_integral_le_rawOptimalRevenue
      ((isBayesianAdmissible_const_iff ν).1 hM))
    (BulowKlemperer.rawOptimalRevenue_le fun _ _ hM => ofReal_integral_le_bayesianOptimalRevenue
      ((isBayesianAdmissible_const_iff ν).2 hM))

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
