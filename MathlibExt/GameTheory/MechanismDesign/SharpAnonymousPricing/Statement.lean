/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
public import MathlibExt.GameTheory.MechanismDesign.VirtualWelfare

@[expose] public section

/-! # Locked statement of JQ Theorem 1 (sharp OPT/AP ratio, single item)

Jin, Lu, Qi, Tang and Xiao, "Tight approximation ratio of anonymous pricing", STOC 2019
(arXiv:1811.00763), Theorem 1: *to sell a single item among multiple buyers with independent
regular distributions, the supremum of the ratio of Myerson Auction to anonymous pricing
equals `C*`*, where `C*` is `AnonymousPricingConstant.cStar`.

This file fixes the setting and states the theorem as two `Prop`s. Nothing here is proved;
these are definitions of propositions, not assumptions or proofs of the headline result.

Conventions, following the source (§2):
* Values are independent, nonnegative, with arbitrary (not necessarily identical) marginal laws
  `μ i`; the joint law is `Measure.pi μ`.
* The CDF is left-continuous, `F(p) = μ (Iio p) = Pr[x < p]` (footnote 5): a buyer facing price
  `p` buys at equality.
* Regularity: the revenue-quantile curve `r(q) = q · max {p : F(p) ≤ 1 - q}` for `q ∈ (0, 1]`,
  `r(0) = lim_{p→∞} p (1 - F(p))`, is continuous and concave on `[0, 1]` (§2.3, stated in the
  source as equivalent to monotone virtual values). Atoms are allowed.
* Anonymous pricing: `AP(p) = p (1 - ∏ F_i(p))` (§2.4); `Bridge.anonymousPrice_revenue` proves it
  is the expected revenue of the constant posted price under `Measure.pi μ`.
* The optimum is the best expected revenue of an ex-post feasible (possibly randomized)
  direct mechanism that is Bayesian incentive compatible and interim individually rational
  with integrable transfers; Myerson's auction attains or approaches it for regular laws.
  The theorem compares against this optimum directly, not against the virtual-value formula
  (Fact 1 of the source), which is a separate, unproved bridge.
-/

open MeasureTheory Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

/-! ## Value laws and regularity -/

/-- The strict lower-tail mass `μ.real (Iio p)`. When `μ` is a probability measure, this is the
left-continuous CDF `Pr[x < p]`. -/
noncomputable def leftCDF (μ : Measure ℝ) (p : ℝ) : ℝ := μ.real (Iio p)

/-- A law of a nonnegative value. -/
def IsValueLaw (μ : Measure ℝ) : Prop := IsProbabilityMeasure μ ∧ μ (Iio 0) = 0

/-- Real supremum of the nonnegative prices `p` with `F(p) ≤ 1 - q`. The definition
does not assert that the set is nonempty, bounded, or has a greatest element. -/
noncomputable def quantilePrice (μ : Measure ℝ) (q : ℝ) : ℝ :=
  sSup {p : ℝ | 0 ≤ p ∧ leftCDF μ p ≤ 1 - q}

/-- The revenue-quantile curve of JQ §2.3. At `q = 0` it is the limit of `p (1 - F(p))`;
`IsRegular` requires that limit to exist. -/
noncomputable def revenueCurve (μ : Measure ℝ) (q : ℝ) : ℝ :=
  if q = 0 then limUnder atTop (fun p => p * (1 - leftCDF μ p)) else q * quantilePrice μ q

/-- Regularity in the revenue-curve form of JQ §2.3. -/
def IsRegular (μ : Measure ℝ) : Prop :=
  IsValueLaw μ ∧
    Tendsto (fun p => p * (1 - leftCDF μ p)) atTop (𝓝 (revenueCurve μ 0)) ∧
    ContinuousOn (revenueCurve μ) (Icc 0 1) ∧ ConcaveOn ℝ (Icc 0 1) (revenueCurve μ)

/-! ## Anonymous pricing -/

/-- The formula `p * (1 - ∏ i, leftCDF (μ i) p)`. When each `μ i` is a probability measure, this
equals the expected receipt of the anonymous posted price `p` under `Measure.pi μ`. -/
noncomputable def apRevenueAt {n : ℕ} (μ : Fin n → Measure ℝ) (p : ℝ) : ℝ :=
  p * (1 - ∏ i, leftCDF (μ i) p)

/-! ## Direct mechanisms, BIC and interim IR -/

/-- Raw allocation and payment maps `(Fin n → ℝ) → Fin n → ℝ` for `n` bidders. Feasibility and
integrability are stated separately in `Mechanism.IsAdmissible`. -/
structure Mechanism (n : ℕ) where
  /-- Raw allocation value assigned to bidder `i` at a reported profile. -/
  alloc : (Fin n → ℝ) → Fin n → ℝ
  /-- Raw payment value assigned to bidder `i` at a reported profile. -/
  pay : (Fin n → ℝ) → Fin n → ℝ

namespace Mechanism

variable {n : ℕ} (μ : Fin n → Measure ℝ) (M : Mechanism n)

/-- Slice integral `SingleParameter.interimAlloc (Measure.pi μ) M.alloc i t`. When the
marginals `μ` are probability measures and the slice is integrable, this is bidder `i`'s
interim allocation at report `t`. -/
noncomputable def interimAlloc (i : Fin n) (t : ℝ) : ℝ :=
  SingleParameter.interimAlloc (Measure.pi μ) M.alloc i t

/-- Slice integral `SingleParameter.interimPayment (Measure.pi μ) M.pay i t`. When the
marginals `μ` are probability measures and the slice is integrable, this is bidder `i`'s
interim payment at report `t`. -/
noncomputable def interimPay (i : Fin n) (t : ℝ) : ℝ :=
  SingleParameter.interimPayment (Measure.pi μ) M.pay i t

/-- Ex-post allocation feasibility (`0 ≤ M.alloc b i` and `∑ i, M.alloc b i ≤ 1`) together with
`Measure.pi μ`-integrability of every real own-report slice of `M.alloc` and `M.pay` and of each
coordinate payment `v ↦ M.pay v i`. Joint measurability of `M.alloc` is not required here. -/
def IsAdmissible : Prop :=
  (∀ b i, 0 ≤ M.alloc b i) ∧ (∀ b, ∑ i, M.alloc b i ≤ 1) ∧
    (∀ i t, Integrable (fun v => M.alloc (Function.update v i t) i) (Measure.pi μ)) ∧
    (∀ i t, Integrable (fun v => M.pay (Function.update v i t) i) (Measure.pi μ)) ∧
    (∀ i, Integrable (fun v => M.pay v i) (Measure.pi μ))

/-- Bayesian incentive compatibility: for almost every type, truthful reporting maximizes
interim utility against every real misreport, including negative reports. This auxiliary
comparison is stronger in report domain than the final nonnegative-report Bayesian benchmark. -/
def IsBIC : Prop :=
  ∀ i, ∀ᵐ t ∂μ i, ∀ t',
    t * M.interimAlloc μ i t' - M.interimPay μ i t' ≤ t * M.interimAlloc μ i t - M.interimPay μ i t

/-- Marginal almost-everywhere interim individual rationality: for each bidder `i` and `μ
i`-a.e. type `t`, `0 ≤ t * M.interimAlloc μ i t - M.interimPay μ i t`. -/
def IsInterimIR : Prop :=
  ∀ i, ∀ᵐ t ∂μ i, 0 ≤ t * M.interimAlloc μ i t - M.interimPay μ i t

/-- The product integral `∫ v, ∑ i, M.pay v i ∂Measure.pi μ`. Under `IsAdmissible` with
probability marginals, this is the mechanism's expected total payment under truthful reports. -/
noncomputable def revenue : ℝ := ∫ v, ∑ i, M.pay v i ∂Measure.pi μ

/-- The mechanism class `M.IsAdmissible μ ∧ M.IsBIC μ ∧ M.IsInterimIR μ`: ex-post feasible
mechanisms with integrable real own-report slices and payments, all-real-report BIC, and
marginal-a.e. interim IR (without requiring joint allocation measurability). -/
def IsBayesOptimalCandidate : Prop := M.IsAdmissible μ ∧ M.IsBIC μ ∧ M.IsInterimIR μ

end Mechanism

/-! ## The headline, as locked targets -/

/-- Upper-bound target proposition for the `IsBayesOptimalCandidate` class: for every finite
independent regular instance `μ`, every `M` satisfying `M.IsBayesOptimalCandidate μ` (without
requiring joint allocation measurability), and every real upper bound `A` with `apRevenueAt μ p
≤ A` for all `p ≥ 0`, `M.revenue μ ≤ AnonymousPricingConstant.cStar * A`. This states an upper
bound for this specific mechanism class rather than identifying it with Myerson's auction
revenue. -/
def JQTheorem1Upper : Prop :=
  ∀ (n : ℕ) (μ : Fin n → Measure ℝ), (∀ i, IsRegular (μ i)) →
    ∀ (M : Mechanism n), M.IsBayesOptimalCandidate μ →
      ∀ A : ℝ, (∀ p, 0 ≤ p → apRevenueAt μ p ≤ A) → M.revenue μ ≤ AnonymousPricingConstant.cStar * A

/-- Lower-approximation target proposition for the `IsBayesOptimalCandidate` class: for every `ε
> 0`, there exist a finite independent regular instance `μ`, a positive upper bound `A > 0` on
anonymous-pricing revenue (`apRevenueAt μ p ≤ A` for all `p ≥ 0`), and a mechanism `M`
satisfying `M.IsBayesOptimalCandidate μ` with `(AnonymousPricingConstant.cStar - ε) * A ≤
M.revenue μ`. Note that `0 < A` bounds `apRevenueAt μ` above and does not itself assert a price
with strictly positive anonymous-pricing revenue. -/
def JQTheorem1Lower : Prop :=
  ∀ ε > 0, ∃ (n : ℕ) (μ : Fin n → Measure ℝ), (∀ i, IsRegular (μ i)) ∧
    ∃ A > 0, (∀ p, 0 ≤ p → apRevenueAt μ p ≤ A) ∧
      ∃ M : Mechanism n,
        M.IsBayesOptimalCandidate μ ∧ (AnonymousPricingConstant.cStar - ε) * A ≤ M.revenue μ

/-- Conjunction `JQTheorem1Upper ∧ JQTheorem1Lower` of the upper-bound and lower-approximation
target propositions for the `IsBayesOptimalCandidate` class over finite independent regular
instances. -/
def JQTheorem1 : Prop := JQTheorem1Upper ∧ JQTheorem1Lower

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
