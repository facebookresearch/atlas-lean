/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Probabilistic.DiscreteTimeMarkovChain
public import CSLibExt.Logics.Probabilistic.MarkovDecisionProcess

/-!
# Markov decision processes and adversaries

The data — the MDP, its histories, adversaries, infinite paths, cylinder σ-algebra and the
history probability — are proved in
`CSLibExt.Logics.Probabilistic.MarkovDecisionProcess`, under the same names. Only the
induced-chain theorem is wanted here.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Cslib.Probabilistic.MarkovDecisionProcessWanted

/-- **Reward structures.** A reward structure for a Markov decision process `M` with states `S`
and actions `A` is a pair `r = (r_state, r_action)` of a state reward function
`r_state : S → ℝ≥0` and an action reward function `r_action : S × A → ℝ≥0`, both with values in
the nonnegative reals. Action rewards are also called transition, impulse or state-action
rewards.

Source: V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated verification techniques
for probabilistic systems*, SFM 2011, LNCS 6659, §3, Definition 5.
https://www.prismmodelchecker.org/papers/sfm11.pdf -/
structure RewardStructure {S A AP : Type*} [Fintype S] [Fintype A] (M : MDP S A AP) where
  /-- The state reward function `r_state : S → ℝ≥0`. -/
  state : S → ℝ≥0
  /-- The action reward function `r_action : S × A → ℝ≥0`. -/
  action : S × A → ℝ≥0

/--
A labelled finite MDP and an admissible randomized adversary induce a labelled DTMC on the
countable type of action-sensitive finite histories. Exactly the one-step extensions can
receive mass, with weight equal to the adversary's action probability times the transition
probability. For every chosen start, decoding the induced chain gives a probability measure
on the cylinder σ-algebra of infinite MDP paths, with the corresponding product formula.
Deterministic adversaries are enabled-action selectors; memoryless adversaries are state-based
action laws and have a finite labelled quotient on `Option A × S`, retaining both the previous
action and the current state. Its path law agrees with the encoded action-and-state path law
from every chosen start, with `none` marking time zero. The finite state and optional-action
types have discrete σ-algebras; encoded sequences have the product σ-algebra.

Source: V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated verification techniques
for probabilistic systems*, SFM 2011, LNCS 6659, §3, Definitions 4, 7, 8 and 10, and the
quotient-chain discussion following Definition 11.
https://www.prismmodelchecker.org/papers/sfm11.pdf
-/
public theorem_wanted adversary_induced_chain_exists
    (S A AP : Type*) [Fintype S] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace (Option A)] [DiscreteMeasurableSpace (Option A)]
    (M : MDP S A AP) (σ : Adversary M) :
    (σ.Deterministic ↔
      ∃ d : History M → A,
        (∀ ρ, Enabled M ρ.last (d ρ)) ∧
        ∀ ρ, σ.actionLaw ρ = PMF.pure (d ρ)) ∧
    (σ.Memoryless ↔
      ∃ policy : S → PMF A,
        (∀ s a, 0 < policy s a → Enabled M s a) ∧
        ∀ ρ, σ.actionLaw ρ = policy ρ.last) ∧
    ∃ D : DTMC (History M) AP,
      D.initial = root M M.initial ∧
      (∀ ρ, D.label ρ = M.label ρ.last) ∧
      (∀ (ρ η : History M) (a : A) (t : S), IsExtension ρ η a t →
        D.transition ρ η = σ.actionLaw ρ a * weight M ρ.last a t) ∧
      (∀ ρ η, (¬ ∃ a t, IsExtension ρ η a t) → D.transition ρ η = 0) ∧
      ∃ (decode : ∀ s, D.InfinitePath (root M s) → InfinitePath M s)
        (μ : ∀ s, Measure (InfinitePath M s)),
        (∀ s,
          Measurable (decode s) ∧
          (∀ x n, (x.states n).val = (decode s x).trace n) ∧
          μ s = Measure.map (decode s) (D.pathMeasure (root M s)) ∧
          IsProbabilityMeasure (μ s) ∧
          ∀ ρ : History M, ρ.origin = s → μ s (cylinder s ρ) = ρ.probability σ) ∧
        (σ.Memoryless →
          ∃ F : DTMC (Option A × S) AP,
            F.initial = (none, M.initial) ∧
            (∀ q, F.label q = M.label q.2) ∧
            (∀ (o : Option A) (s : S) (a : A) (t : S),
              F.transition (o, s) (some a, t) =
                σ.actionLaw (root M s) a * weight M s a t) ∧
            (∀ (o : Option A) (s t : S), F.transition (o, s) (none, t) = 0) ∧
            ∀ s,
              Measurable (fun x : InfinitePath M s => x.encode) ∧
              Measurable (fun x : F.InfinitePath (none, s) => x.states) ∧
              Measure.map (fun x : InfinitePath M s => x.encode) (μ s) =
                Measure.map (fun x : F.InfinitePath (none, s) => x.states)
                  (F.pathMeasure (none, s)))

end Cslib.Probabilistic.MarkovDecisionProcessWanted
