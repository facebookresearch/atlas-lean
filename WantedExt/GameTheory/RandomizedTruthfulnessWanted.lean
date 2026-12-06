/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.MechanismDesign.RevelationPrinciple
public import Mathlib.Probability.ProbabilityMassFunction.Basic

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.RandomizedTruthfulnessWanted

/-- A discrete probability distribution over deterministic direct mechanisms with common
type domains `V` and outcome space `O`, sampled independently of the reports. -/
abbrev RandomizedMechanism {ι : Type*} (V : ι → Type*) (O : Type*) :=
  PMF ((∀ i, V i) → O)

/-- **Universal truthfulness and truthfulness in expectation.** The first predicate is
universal truthfulness: every deterministic mechanism in the support is DSIC on `V`.
The second is truthfulness in expectation: for every agent, true type, tuple of other
reports, and alternative own report, truthful reporting maximizes expected quasilinear
utility. Outcomes consist of an allocation in `A` and a payment vector; utility is
`v i t a - p i`, with payments charged to the agent. The agent's true type stays fixed
when evaluating a misreport.

This is the discrete formulation, using a `PMF` with at most countable support rather
than requiring finite support. Both compared expectations must exist as finite real
sums, making explicit the existence of expected utility implicit in the definition.
The returned pair of predicates is characterized by the two equivalences below.

Source: Noam Nisan, "Introduction to mechanism design (for computer scientists)",
Chapter 9 of *Algorithmic Game Theory*, Cambridge University Press, 2007, §9.5.6. -/
def_wanted randomizedTruthfulness {ι : Type*} [DecidableEq ι]
    (V : ι → Type*) (A : Type*) (v : ∀ i, V i → A → ℝ) :
    { predicates : (RandomizedMechanism V (A × (ι → ℝ)) → Prop) ×
        (RandomizedMechanism V (A × (ι → ℝ)) → Prop) //
      (∀ m, predicates.1 m ↔
        ∀ f ∈ m.support,
          IsDominantStrategyIncentiveCompatible (fun i t o => v i t o.1 - o.2 i) f) ∧
      (∀ m, predicates.2 m ↔
        ∀ i (θ : ∀ j, V j) (θi' : V i), ∃ eTruth eDeviation : ℝ,
          HasSum (fun f : (∀ j, V j) → A × (ι → ℝ) =>
            (m f).toReal * (v i (θ i) (f θ).1 - (f θ).2 i)) eTruth ∧
          HasSum (fun f : (∀ j, V j) → A × (ι → ℝ) =>
            (m f).toReal *
              (v i (θ i) (f (Function.update θ i θi')).1 -
                (f (Function.update θ i θi')).2 i)) eDeviation ∧
          eDeviation ≤ eTruth) }

end MathlibExt.GameTheory.MechanismDesign.RandomizedTruthfulnessWanted
