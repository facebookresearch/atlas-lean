/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.MaximalInRange
public import MathlibExt.GameTheory.MechanismDesign.RandomizedTruthfulness
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import MathlibExt.Probability.FiniteProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Maximal-in-distributional-range mechanisms

A *maximal-in-distributional-range* (MIDR) rule fixes, before any report is read, a set `D`
of probability laws (its *distributional range*) on a finite set `A` of outcomes. At every
report profile it chooses a law of `D` that maximizes the expected reported welfare among the
laws of `D`. It then samples an outcome from that law. Laws are probability mass functions
(`PMF A`), so they are normalized by construction, and expectations are finite sums
`∑ a, (μ a).toReal * φ a`. The expected welfare of a law is derived from the welfare of each
outcome; it is not a separate primitive.

The *expected Groves payment* of agent `i` for a pivot term `h` is
`h i v - E_{L v}[∑_{j ≠ i} v j]`. It is also the expectation of the realized Groves payment
`h i v - ∑_{j ≠ i} v j a` of the sampled outcome `a`. When `h` does not depend on agent `i`'s
own report (`VCG.IndependentOfOwn h`), a risk-neutral quasilinear agent with true valuation `v i`
gets expected utility `E_{L v'}[welfare v] - h i v` under any unilateral deviation
`v' = Function.update v i w` holding the other reports fixed. Because `L` is MIDR, `L v`
maximizes expected welfare at `v` over the fixed range `D` and `L v'` belongs to `D`, so
truthful reporting maximizes expected utility.

The bridge to `RandomizedMechanism` (a law on deterministic rules with payments) asks for an
MIDR rule `L`, an own-report-independent pivot `h` (`VCG.IndependentOfOwn h`), and two
implementation conditions. First, the sampled outcome at each report profile has the MIDR law.
Second, there is an outcome-dependent payment `q`: every rule in the support charges `q` of the
outcome it samples, and the mean of `q` under the outcome law equals the expected Groves payment
for `h`. That equality holds after averaging over the outcome law; a fixed seed's realized charge
need not equal it. The mechanism is then truthful in expectation
(`RandomizedMechanism.IsTruthfulInExpectation`).

Truthfulness in expectation does not give universal truthfulness. In the fair report-switched
coin, the outcome is a fair coin over `{false, true}` at every report, so every report has the
same expected utility. The failure comes from how a seed couples the outcomes at different
reports: the seed `true` gives the truthful report the poor outcome and the lie the good one.
A mechanism with the same fair marginal at every report, whose outcome depends on the seed
alone and which charges nothing, is universally truthful.

## Main results

* `expectedUtility_truthful`: MIDR with expected Groves payments and own-report-independent
  pivot terms gives truthful reporting at least the expected utility of any unilateral deviation,
  for a risk-neutral agent.
* `isTruthfulInExpectation_of_payments`, `isTruthfulInExpectation_realizedGroves`,
  `isTruthfulInExpectation_expectedGroves`: bridges to
  `RandomizedMechanism.IsTruthfulInExpectation` with realized or expected Groves payments and
  own-report-independent pivots.
* `sampled_mem_of_support_subset`: a range of laws supported on feasible outcomes makes every
  sampled outcome feasible.
* `isMaximalInDistributionalRange_pure`: an MIR rule is MIDR over the point-mass laws of its
  range, with the same welfare and Groves payments (`expectedGrovesPayment_pure`).
* `fairCoin_isMaximalInDistributionalRange`, `fairCoin_isTruthfulInExpectation`,
  `fairCoin_not_isUniversallyTruthful`: the fair report-switched coin, whose seed couples the
  outcomes at different reports.

## References

* S. Dughmi, "A truthful randomized mechanism for combinatorial public projects via convex
  optimization", *Proc. ACM EC* 2011, extended version arXiv:1103.0041, §2.2.
* R. Lavi, "Computationally efficient approximation mechanisms", Chapter 12 of
  N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
  Cambridge University Press, 2007, §12.3.1.
* N. Nisan, "Introduction to mechanism design (for computer scientists)", Chapter 9 of
  *Algorithmic Game Theory*, 2007, Theorem 9.17 (the deterministic full-range case), §9.5.3,
  Definition 9.30 and Proposition 9.31 (subranges), and §9.5.6, Definition 9.38.
-/

namespace MathlibExt.GameTheory.MechanismDesign.MaximalInDistributionalRange

open Finset

section Expectation

variable {A : Type*} [Fintype A]

/-- **Expectation under a finite law.** `E_μ[φ] = ∑ a, μ(a) φ(a)`. -/
noncomputable def expectation (μ : PMF A) (φ : A → ℝ) : ℝ := ∑ a, (μ a).toReal * φ a

theorem expectation_const (μ : PMF A) (c : ℝ) : expectation μ (fun _ ↦ c) = c := by
  rw [expectation, ← sum_mul, Probability.FiniteProbability.sum_toReal_eq_one, one_mul]

theorem expectation_add (μ : PMF A) (φ ψ : A → ℝ) :
    expectation μ (fun a ↦ φ a + ψ a) = expectation μ φ + expectation μ ψ := by
  simp only [expectation, mul_add, sum_add_distrib]

theorem expectation_sub (μ : PMF A) (φ ψ : A → ℝ) :
    expectation μ (fun a ↦ φ a - ψ a) = expectation μ φ - expectation μ ψ := by
  simp only [expectation, mul_sub, sum_sub_distrib]

theorem expectation_sum {κ : Type*} (s : Finset κ) (μ : PMF A) (φ : κ → A → ℝ) :
    expectation μ (fun a ↦ ∑ k ∈ s, φ k a) = ∑ k ∈ s, expectation μ (φ k) := by
  simp only [expectation, mul_sum]
  exact sum_comm

theorem expectation_mono (μ : PMF A) {φ ψ : A → ℝ} (h : ∀ a, φ a ≤ ψ a) :
    expectation μ φ ≤ expectation μ ψ :=
  sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg

/-- The expectation under a point mass is the value at that point. -/
theorem expectation_pure (a : A) (φ : A → ℝ) : expectation (PMF.pure a) φ = φ a := by
  classical
  simp only [expectation, PMF.pure_apply]
  rw [sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (mem_univ a) h

/-- **The sampled outcome.** For a law `M` on any type `X` and a map `π` into the finite set
`A`, the `M`-weighted values of `φ ∘ π` sum to the expectation of `φ` under the pushforward
law of `π`. -/
theorem hasSum_map {X : Type*} (M : PMF X) (π : X → A) (φ : A → ℝ) :
    HasSum (fun x ↦ (M x).toReal * φ (π x)) (expectation (M.map π) φ) := by
  classical
  have key : ∀ a, HasSum (fun x ↦ (if a = π x then M x else 0).toReal) ((M.map π) a).toReal := by
    intro a
    have hne : ∀ x, (if a = π x then M x else 0) ≠ ⊤ := fun x ↦ by
      split_ifs
      · exact M.apply_ne_top x
      · exact ENNReal.zero_ne_top
    have hs : ∑' x, (if a = π x then M x else 0) ≠ ⊤ := by
      rw [← PMF.map_apply]
      exact PMF.apply_ne_top _ a
    have h := ENNReal.hasSum_toReal hs
    rwa [← ENNReal.tsum_toReal_eq hne, ← PMF.map_apply] at h
  have hsum := hasSum_sum (s := (univ : Finset A)) fun a _ ↦ (key a).mul_right (φ a)
  unfold expectation
  convert hsum using 1
  funext x
  rw [sum_eq_single (π x)]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (mem_univ _) h

end Expectation

variable {ι A : Type*} [Fintype ι] [Fintype A]

/-- **Expected welfare** of the law `μ` at the report profile `v`. -/
noncomputable def expectedWelfare (v : ι → A → ℝ) (μ : PMF A) : ℝ :=
  expectation μ (VCG.welfare v)

/-- The expected welfare is the sum of the agents' expected values. -/
theorem expectedWelfare_eq_sum (v : ι → A → ℝ) (μ : PMF A) :
    expectedWelfare v μ = ∑ i, expectation μ (v i) :=
  expectation_sum univ μ v

/-- **Maximal in distributional range.** The rule `L` takes values in the fixed set `D` of
laws, and at every report profile `v` its law has at least the expected reported welfare of
every law of `D` (Dughmi 2011, §2.2). -/
def IsMaximalInDistributionalRange (D : Set (PMF A)) (L : (ι → A → ℝ) → D) : Prop :=
  ∀ (v : ι → A → ℝ) (μ : D), expectedWelfare v (μ : PMF A) ≤ expectedWelfare v (L v : PMF A)

/-- **Welfare bound against other report profiles.** For an MIDR rule, `L v` maximizes expected
welfare at `v` over `D`; since `L v'` belongs to `D`, its expected welfare at `v` is at most
that of `L v`. -/
theorem IsMaximalInDistributionalRange.expectedWelfare_le {D : Set (PMF A)}
    {L : (ι → A → ℝ) → D} (hL : IsMaximalInDistributionalRange D L) (v v' : ι → A → ℝ) :
    expectedWelfare v (L v' : PMF A) ≤ expectedWelfare v (L v : PMF A) :=
  hL v (L v')

/-- **Point masses.** An MIR rule is MIDR over the point-mass laws of its range. -/
theorem isMaximalInDistributionalRange_pure {R : Set A} {f : (ι → A → ℝ) → R}
    (hf : MaximalInRange.IsMaximalInRange R f) :
    IsMaximalInDistributionalRange (PMF.pure '' R)
      (fun v ↦ ⟨PMF.pure (f v : A), (f v : A), (f v).2, rfl⟩) := by
  rintro v ⟨μ, a, ha, rfl⟩
  simp only [expectedWelfare, expectation_pure]
  exact hf v ⟨a, ha⟩

variable [DecidableEq ι]

/-- **Expected welfare of the others.** -/
noncomputable def expectedOthersWelfare (v : ι → A → ℝ) (i : ι) (μ : PMF A) : ℝ :=
  expectation μ (VCG.othersWelfare v i)

theorem expectedWelfare_eq (v : ι → A → ℝ) (i : ι) (μ : PMF A) :
    expectedWelfare v μ = expectation μ (v i) + expectedOthersWelfare v i μ := by
  rw [expectedOthersWelfare, ← expectation_add]
  exact congrArg (expectation μ) (funext fun a ↦ VCG.welfare_eq v i a)

/-- **Expected Groves payment.** `h i v - E_{L v}[∑_{j ≠ i} v j]`. -/
noncomputable def expectedGrovesPayment (L : (ι → A → ℝ) → PMF A) (h : ι → (ι → A → ℝ) → ℝ)
    (v : ι → A → ℝ) (i : ι) : ℝ :=
  h i v - expectedOthersWelfare v i (L v)

/-- The expected Groves payment is the mean of the realized Groves payment of the sampled
outcome. -/
theorem expectation_realizedGroves (L : (ι → A → ℝ) → PMF A) (h : ι → (ι → A → ℝ) → ℝ)
    (v : ι → A → ℝ) (i : ι) :
    expectation (L v) (fun a ↦ h i v - VCG.othersWelfare v i a) =
      expectedGrovesPayment L h v i := by
  rw [expectation_sub, expectation_const]
  rfl

/-- For point-mass laws the expected Groves payment is the Groves payment. -/
theorem expectedGrovesPayment_pure (f : (ι → A → ℝ) → A) (h : ι → (ι → A → ℝ) → ℝ)
    (v : ι → A → ℝ) (i : ι) :
    expectedGrovesPayment (fun u ↦ PMF.pure (f u)) h v i = VCG.grovesPayment f h v i := by
  simp [expectedGrovesPayment, expectedOthersWelfare, expectation_pure, VCG.grovesPayment]

/-- **Risk-neutral expected utility.** The expected value, under the agent's true valuation
`θ`, of the outcome sampled at the report profile `r`, less the expected Groves payment. -/
noncomputable def expectedUtility (L : (ι → A → ℝ) → PMF A) (h : ι → (ι → A → ℝ) → ℝ)
    (i : ι) (θ : A → ℝ) (r : ι → A → ℝ) : ℝ :=
  expectation (L r) θ - expectedGrovesPayment L h r i

/-- **MIDR truthfulness in expectation.** With an MIDR rule and pivot terms independent of
the own report, agent `i` with true valuation `v i` gets at least as much expected utility
from the truth as from reporting `w` (Dughmi 2011, §2.2). -/
theorem expectedUtility_truthful {D : Set (PMF A)} {L : (ι → A → ℝ) → D}
    (hL : IsMaximalInDistributionalRange D L) {h : ι → (ι → A → ℝ) → ℝ}
    (hh : VCG.IndependentOfOwn h) (i : ι) (v : ι → A → ℝ) (w : A → ℝ) :
    expectedUtility (fun u ↦ (L u : PMF A)) h i (v i) (Function.update v i w) ≤
      expectedUtility (fun u ↦ (L u : PMF A)) h i (v i) v := by
  have hl := hL.expectedWelfare_le v (Function.update v i w)
  have ho : VCG.othersWelfare (Function.update v i w) i = VCG.othersWelfare v i :=
    funext fun a ↦ VCG.othersWelfare_update v i w a
  rw [expectedWelfare_eq v i, expectedWelfare_eq v i] at hl
  simp only [expectedUtility, expectedGrovesPayment, expectedOthersWelfare, hh i v w, ho] at *
  linarith

/-! ### Bridge to randomized mechanisms -/

omit [Fintype ι] [DecidableEq ι] in
/-- **Expected utility of a randomized mechanism.** If every rule in the support charges agent
`i` the realized payment `q` of the sampled outcome at `r`, the agent's expected quasilinear
utility is the expectation of `θ - q` under the law of the sampled outcome. -/
theorem hasExpectedUtility_of_payments
    (M : RandomizedMechanism (fun _ : ι ↦ A → ℝ) (A × (ι → ℝ))) (i : ι) (θ : A → ℝ)
    (r : ι → A → ℝ) (q : A → ℝ) (hpay : ∀ g ∈ M.support, (g r).2 i = q (g r).1) :
    M.HasExpectedUtility (Taxation.quasilinearUtility (fun _ θ ↦ θ)) i θ r
      (expectation (M.map fun g ↦ (g r).1) θ - expectation (M.map fun g ↦ (g r).1) q) := by
  rw [← expectation_sub]
  unfold RandomizedMechanism.HasExpectedUtility
  convert hasSum_map M (fun g ↦ (g r).1) (fun a ↦ θ a - q a) using 1
  funext g
  by_cases hg : g ∈ M.support
  · simp [Taxation.quasilinearUtility, hpay g hg]
  · rw [PMF.mem_support_iff, not_not] at hg
    simp [hg]

/-- **MIDR randomized mechanisms are truthful in expectation.** Suppose `L` is MIDR over `D`,
the pivot terms `h` do not depend on an agent's own report (`VCG.IndependentOfOwn h`), the
outcome sampled by `M` at every report profile `r` has law `L r`, every rule in the support of
`M` charges the outcome-dependent payment `q r i` of the outcome it samples, and the mean of
`q r i` under `L r` equals the expected Groves payment for `h`. Then `M` is truthful in
expectation for quasilinear agents. -/
theorem isTruthfulInExpectation_of_payments {D : Set (PMF A)} {L : (ι → A → ℝ) → D}
    (hL : IsMaximalInDistributionalRange D L) {h : ι → (ι → A → ℝ) → ℝ}
    (hh : VCG.IndependentOfOwn h)
    (M : RandomizedMechanism (fun _ : ι ↦ A → ℝ) (A × (ι → ℝ)))
    (hlaw : ∀ r, M.map (fun g ↦ (g r).1) = L r) (q : (ι → A → ℝ) → ι → A → ℝ)
    (hpay : ∀ g ∈ M.support, ∀ r i, (g r).2 i = q r i (g r).1)
    (hq : ∀ r i, expectation (L r) (q r i) = expectedGrovesPayment (fun u ↦ (L u : PMF A)) h r i) :
    M.IsTruthfulInExpectation (Taxation.quasilinearUtility (fun _ θ ↦ θ)) := by
  intro i θ t
  refine ⟨_, _, hasExpectedUtility_of_payments M i (θ i) _ _ fun g hg ↦ hpay g hg _ i,
    hasExpectedUtility_of_payments M i (θ i) _ _ fun g hg ↦ hpay g hg _ i, ?_⟩
  simp only [hlaw, hq]
  exact expectedUtility_truthful hL hh i θ t

/-- **Truthfulness in expectation with realized Groves payments.** If `L` is MIDR over `D`, the
pivot `h` is independent of the agent's own report, the outcome marginal of `M` at every report
profile `r` equals `L r`, and every rule in the support of `M` charges each agent the realized
Groves payment `h i r - VCG.othersWelfare r i (g r).1` of the sampled outcome, then `M` is
truthful in expectation for quasilinear utility. -/
theorem isTruthfulInExpectation_realizedGroves {D : Set (PMF A)} {L : (ι → A → ℝ) → D}
    (hL : IsMaximalInDistributionalRange D L) {h : ι → (ι → A → ℝ) → ℝ}
    (hh : VCG.IndependentOfOwn h)
    (M : RandomizedMechanism (fun _ : ι ↦ A → ℝ) (A × (ι → ℝ)))
    (hlaw : ∀ r, M.map (fun g ↦ (g r).1) = L r)
    (hpay : ∀ g ∈ M.support, ∀ r i, (g r).2 i = h i r - VCG.othersWelfare r i (g r).1) :
    M.IsTruthfulInExpectation (Taxation.quasilinearUtility (fun _ θ ↦ θ)) :=
  isTruthfulInExpectation_of_payments hL hh M hlaw (fun r i a ↦ h i r - VCG.othersWelfare r i a)
    hpay fun r i ↦ expectation_realizedGroves (fun u ↦ (L u : PMF A)) h r i

/-- **Truthfulness in expectation with expected Groves payments.** If `L` is MIDR over `D`, the
pivot `h` is independent of the agent's own report, the outcome marginal of `M` at every report
profile `r` equals `L r`, and every rule in the support of `M` charges the expected Groves
payment vector `expectedGrovesPayment L h r` regardless of the sampled outcome, then `M` is
truthful in expectation for quasilinear utility. -/
theorem isTruthfulInExpectation_expectedGroves {D : Set (PMF A)} {L : (ι → A → ℝ) → D}
    (hL : IsMaximalInDistributionalRange D L) {h : ι → (ι → A → ℝ) → ℝ}
    (hh : VCG.IndependentOfOwn h)
    (M : RandomizedMechanism (fun _ : ι ↦ A → ℝ) (A × (ι → ℝ)))
    (hlaw : ∀ r, M.map (fun g ↦ (g r).1) = L r)
    (hpay : ∀ g ∈ M.support, ∀ r,
      (g r).2 = expectedGrovesPayment (fun u ↦ (L u : PMF A)) h r) :
    M.IsTruthfulInExpectation (Taxation.quasilinearUtility (fun _ θ ↦ θ)) :=
  isTruthfulInExpectation_of_payments hL hh M hlaw
    (fun r i _ ↦ expectedGrovesPayment (fun u ↦ (L u : PMF A)) h r i)
    (fun g hg r i ↦ by rw [hpay g hg r]) fun r i ↦ expectation_const _ _

omit [Fintype ι] [Fintype A] [DecidableEq ι] in
/-- **Sampled outcomes are feasible.** If every law in `D` is supported on the feasible set `F`
and the outcome marginal of `M` at every report profile `r` equals `L r`, then every rule in the
support of `M` chooses a feasible outcome at every report profile. -/
theorem sampled_mem_of_support_subset {D : Set (PMF A)} {L : (ι → A → ℝ) → D} {F : Set A}
    (hD : ∀ μ ∈ D, μ.support ⊆ F) (M : RandomizedMechanism (fun _ : ι ↦ A → ℝ) (A × (ι → ℝ)))
    (hlaw : ∀ r, M.map (fun g ↦ (g r).1) = L r) {g : (ι → A → ℝ) → A × (ι → ℝ)}
    (hg : g ∈ M.support) (r : ι → A → ℝ) : (g r).1 ∈ F := by
  apply hD _ (L r).2
  rw [← hlaw r, PMF.support_map]
  exact ⟨g, hg, rfl⟩

/-! ### The fair report-switched coin -/

section FairCoin

/-- **The report-switched coin rule.** With seed `c`, one agent and outcomes `{false, true}`,
the outcome is `true` exactly when "the report values `true` above `false`" differs from `c`.
No payment is charged. The seed thus couples the outcomes at different reports. -/
noncomputable def coinRule (c : Bool) (r : Unit → Bool → ℝ) : Bool × (Unit → ℝ) :=
  (Bool.xor (decide (r () false < r () true)) c, fun _ ↦ 0)

/-- **The fair coin law** on `{false, true}`. -/
noncomputable def fairLaw : PMF Bool :=
  PMF.ofFintype (fun _ ↦ 2⁻¹) (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])

/-- **The fair report-switched coin.** The seed is a fair coin. -/
noncomputable def fairCoinMechanism :
    RandomizedMechanism (fun _ : Unit ↦ Bool → ℝ) (Bool × (Unit → ℝ)) :=
  fairLaw.map coinRule

theorem fairLaw_apply (a : Bool) : (fairLaw a).toReal = 1 / 2 := by
  simp [fairLaw]

/-- Switching a fair coin by a fixed bit leaves it fair. -/
theorem fairLaw_map_xor (b : Bool) : fairLaw.map (fun c ↦ Bool.xor b c) = fairLaw := by
  ext a
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases a <;> cases b <;> simp [fairLaw]

/-- At every report profile the sampled outcome is a fair coin. -/
theorem fairCoin_law (r : Unit → Bool → ℝ) :
    fairCoinMechanism.map (fun g ↦ (g r).1) = fairLaw := by
  rw [fairCoinMechanism, PMF.map_comp]
  exact fairLaw_map_xor (decide (r () false < r () true))

/-- The fair coin rule is MIDR over the one-law range `{fairLaw}`. -/
theorem fairCoin_isMaximalInDistributionalRange :
    IsMaximalInDistributionalRange ({fairLaw} : Set (PMF Bool))
      (fun (_ : Unit → Bool → ℝ) ↦ ⟨fairLaw, rfl⟩) := by
  intro v μ
  rw [Set.mem_singleton_iff.1 μ.2]

theorem expectation_fairLaw (φ : Bool → ℝ) : expectation fairLaw φ = (φ false + φ true) / 2 := by
  simp only [expectation, Fintype.sum_bool, fairLaw_apply]
  ring

/-- **The same expected utility for every report.** Whatever the agent reports, its expected
utility under its true valuation `θ` is `(θ false + θ true) / 2`. -/
theorem fairCoin_hasExpectedUtility (θ : Bool → ℝ) (r : Unit → Bool → ℝ) :
    fairCoinMechanism.HasExpectedUtility (Taxation.quasilinearUtility (fun _ θ ↦ θ)) () θ r
      ((θ false + θ true) / 2) := by
  have h := hasExpectedUtility_of_payments fairCoinMechanism () θ r (fun _ ↦ 0) (by
    intro g hg
    rw [fairCoinMechanism, PMF.support_map] at hg
    obtain ⟨c, -, rfl⟩ := hg
    rfl)
  rwa [fairCoin_law, expectation_const, sub_zero, expectation_fairLaw] at h

theorem fairCoin_isTruthfulInExpectation :
    fairCoinMechanism.IsTruthfulInExpectation (Taxation.quasilinearUtility (fun _ θ ↦ θ)) :=
  isTruthfulInExpectation_realizedGroves fairCoin_isMaximalInDistributionalRange
    (h := fun _ _ ↦ 0) (fun _ _ _ ↦ rfl) fairCoinMechanism fairCoin_law (by
      intro g hg r i
      rw [fairCoinMechanism, PMF.support_map] at hg
      obtain ⟨c, -, rfl⟩ := hg
      simp [coinRule, VCG.othersWelfare])

/-- **A realization that rewards a lie.** For the seed `true`, the agent with true valuation
`highTrue` gets utility `0` from the truth and `1` from reporting the zero valuation. -/
theorem coinRule_true_profitable_lie :
    Taxation.quasilinearUtility (V := fun _ : Unit ↦ Bool → ℝ) (fun _ θ ↦ θ) ()
        (MaximalInRange.highTrue ()) (coinRule true MaximalInRange.highTrue) = 0 ∧
      Taxation.quasilinearUtility (V := fun _ : Unit ↦ Bool → ℝ) (fun _ θ ↦ θ) ()
        (MaximalInRange.highTrue ())
        (coinRule true (Function.update MaximalInRange.highTrue () fun _ ↦ 0)) = 1 := by
  norm_num [Taxation.quasilinearUtility, MaximalInRange.highTrue, coinRule]

theorem coinRule_mem_support (c : Bool) : coinRule c ∈ fairCoinMechanism.support := by
  rw [fairCoinMechanism, PMF.support_map]
  exact ⟨c, by simp [fairLaw], rfl⟩

/-- **Not universally truthful.** The fair report-switched coin is not universally truthful
(paired with `fairCoin_isTruthfulInExpectation`, this separates truthfulness in expectation from
universal truthfulness). -/
theorem fairCoin_not_isUniversallyTruthful :
    ¬ fairCoinMechanism.IsUniversallyTruthful (Taxation.quasilinearUtility (fun _ θ ↦ θ)) := by
  intro hu
  have h := hu _ (coinRule_mem_support true) () MaximalInRange.highTrue fun _ ↦ 0
  have h2 := coinRule_true_profitable_lie
  linarith [h2.1, h2.2]

end FairCoin

end MathlibExt.GameTheory.MechanismDesign.MaximalInDistributionalRange
