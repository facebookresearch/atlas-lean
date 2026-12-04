/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis
public import MathlibExt.GameTheory.MechanismDesign.RandomizedTruthfulness

/-!
# Compressing a joint allocation and payment lottery

The same allocation may be drawn with different transfers. For a risk-neutral, quasilinear
agent on a finite draw space, the allocation marginal and the expected charge determine its
expected utility. No independence of the allocation and payment is assumed. `dsic_compress_iff`
shows that each dominant-strategy comparison of these expectations survives compression.
A risk-averse utility of money or an inequality required after the draw is not covered.

For payment-free randomized mechanisms, `dsic_marginals_iff` identifies the corresponding
finite-table condition with the existing `RandomizedMechanism.IsTruthfulInExpectation`.

## References

* V. Conitzer and T. Sandholm, *Automated mechanism design: complexity results stemming from the
  single-agent setting*, ICEC 2003, Definition 3 and the proof of Theorem 5 (expected transfers).
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis

open Convexity Finset

variable {I O D : Type*} {T : I → Type*}

/-- Compress a finite joint draw: push its distribution forward by the outcome map, and
charge each agent the mean of its own realized charges. -/
noncomputable def compress [Fintype D] (law : StdSimplex ℝ D) (out : D → O)
    (price : D → I → ℝ) : Contract I O :=
  (law.map out, fun i => ∑ d, law.weights d * price d i)

/-- Utility of the compressed contract equals expected quasilinear utility of the joint draw,
including when several draws have the same outcome but different charges. -/
theorem payoff_compress [Fintype D] [Fintype O] (law : StdSimplex ℝ D) (out : D → O)
    (price : D → I → ℝ) (v : ∀ i, T i → O → ℝ) (i : I) (s : T i) :
    payoff v i s (compress law out price) =
      ∑ d, law.weights d * (v i s (out d) - price d i) := by
  rw [expected_surplus_eq]
  unfold payoff compress
  congr 1
  change ∑ o, (law.map out).weights o * v i s o = ∑ d, law.weights d * v i s (out d)
  rw [← Finsupp.sum_fintype _ (fun o x => x * v i s o) (by simp), StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul]), Finsupp.sum_fintype _ _ (by simp)]

/-- Each row contract has a joint implementation: draw its allocation and charge its announced
expected charge independently of the draw (indeed, with certainty). -/
theorem compress_identity [Fintype O] (c : Contract I O) :
    compress c.1 id (fun _ => c.2) = c := by
  apply Prod.ext
  · exact StdSimplex.map_id _
  · funext i
    change ∑ o, c.1.weights o * c.2 i = c.2 i
    rw [← sum_mul, c.1.total_of_fintype, one_mul]

/-- **Incentive compatibility of a compressed joint rule.** For finite draw and outcome spaces,
the compressed rule is dominant-strategy incentive compatible if and only if, for every agent
`i`, report profile `r` and unilateral misreport `a` of agent `i`, the expected value minus
charge from reporting truthfully is at least that from reporting `a`. Both expectations value
outcomes at the agent's true type `r i`, and each uses the joint law, outcomes and charges at its
own report profile: those at `r` for truth and those at `Function.update r i a` for `a`. -/
theorem dsic_compress_iff [DecidableEq I] [Fintype D] [Fintype O]
    (law : Reports T → StdSimplex ℝ D) (out : Reports T → D → O)
    (price : Reports T → D → I → ℝ) (v : ∀ i, T i → O → ℝ) :
    IsDominantStrategyIncentiveCompatible (payoff v) (fun r => compress (law r) (out r) (price r)) ↔
    ∀ i (r : Reports T) (a : T i), let d := Function.update r i a
      (∑ z, (law d).weights z * (v i (r i) (out d z) - price d z i)) ≤
        ∑ z, (law r).weights z * (v i (r i) (out r z) - price r z i) := by
  simp only [IsDominantStrategyIncentiveCompatible, payoff_compress]

section Randomized

variable {J A : Type*} {S : J → Type*} [Fintype J] [DecidableEq J]
  [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)] [Fintype A]

/-- Jointly sampling a deterministic rule (the classical randomized direct-mechanism model)
induces the outcome marginal of each report. By `hasExpectedUtility_marginals`, this payment-free
rule has the same expected utilities as sampling that rule and running it. -/
noncomputable def marginals (m : RandomizedMechanism S A) : Rule S A := by
  classical
  let q := StdSimplex.ofWeights (fun f => (m f).toReal) (fun _ => ENNReal.toReal_nonneg)
    (by rw [← ENNReal.toReal_sum (fun f _ => m.apply_ne_top f),
           ← tsum_fintype (L := SummationFilter.unconditional _) m, m.tsum_coe, ENNReal.toReal_one])
  exact fun r => compress q (fun f => f r) (fun _ _ => 0)

/-- Computing expected utility from the finite marginal table agrees with the utility in the
randomized mechanism's probability model. -/
theorem hasExpectedUtility_marginals (m : RandomizedMechanism S A)
    (v : ∀ i, S i → A → ℝ) (i : J) (s : S i) (r : Reports S) :
    m.HasExpectedUtility v i s r (payoff v i s (marginals m r)) := by
  classical
  unfold marginals
  simp only [payoff_compress, StdSimplex.ofWeights_weights, sub_zero]
  exact hasSum_fintype _

/-- The finite marginal table is dominant-strategy truthful for its lottery-valued contracts if
and only if the original distribution over payment-free deterministic rules is truthful in
expectation. No claim of universal truthfulness is made. -/
theorem dsic_marginals_iff (m : RandomizedMechanism S A) (v : ∀ i, S i → A → ℝ) :
    IsDominantStrategyIncentiveCompatible (payoff v) (marginals m) ↔
      m.IsTruthfulInExpectation v := by
  constructor
  · intro h i r a
    exact ⟨_, _, hasExpectedUtility_marginals m v i (r i) _,
      hasExpectedUtility_marginals m v i (r i) _, h i r a⟩
  · intro h i r a
    obtain ⟨x, y, hx, hy, hxy⟩ := h i r a
    rw [hx.unique (hasExpectedUtility_marginals m v i (r i) _),
      hy.unique (hasExpectedUtility_marginals m v i (r i) _)] at hxy
    exact hxy

end Randomized

end MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis
