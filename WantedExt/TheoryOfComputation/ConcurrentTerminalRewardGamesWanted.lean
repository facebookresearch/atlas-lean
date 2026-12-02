/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.List.Chain
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import MathlibExt.GameTheory.StrategicGame

@[expose] public section

namespace Cslib.ConcurrentTerminalRewardGamesWanted

open MeasureTheory
open scoped ENNReal

/-- A concurrent arena, allowing stochastic transitions. -/
structure Arena (S I A : Type*) where
  allow : I → S → Set A
  allow_nonempty : ∀ i s, (allow i s).Nonempty
  tab : S → (I → A) → PMF S

/-- Deterministic arenas are the Dirac-transition special case. -/
noncomputable def deterministicArena {S I A : Type*}
    (allow : I → S → Set A) (hne : ∀ i s, (allow i s).Nonempty)
    (tab : S → (I → A) → S) : Arena S I A :=
  ⟨allow, hne, fun s a => PMF.pure (tab s a)⟩

/-- Final states are absorbing for every joint action profile. -/
def Arena.IsFinal {S I A : Type*} (g : Arena S I A) (s : S) : Prop :=
  ∀ a, g.tab s a = PMF.pure s

/-- An edge realizable by an arbitrary joint action profile. -/
def Arena.Step {S I A : Type*} (g : Arena S I A) (s t : S) : Prop :=
  ∃ a : I → A, t ∈ (g.tab s a).support

/-- Nonempty finite sequences of observed states. -/
def StateHistory (S : Type*) := {h : List S // h ≠ []}

/-- Histories in the arena are precisely realizable nonempty state sequences. -/
def Arena.IsHistory {S I A : Type*} (g : Arena S I A) (h : StateHistory S) : Prop :=
  h.val.IsChain g.Step

/-- Infinite realizable sequences of states. -/
def Arena.IsRun {S I A : Type*} (g : Arena S I A) (r : ℕ → S) : Prop :=
  ∀ n, g.Step (r n) (r (n + 1))

/-- A run terminates when it visits a final state. -/
def Arena.Terminates {S I A : Type*} (g : Arena S I A) (r : ℕ → S) : Prop :=
  ∃ n, g.IsFinal (r n)

/-- A real terminal reward for each player. -/
structure TerminalRewardGame (S I A : Type*) where
  arena : Arena S I A
  reward : I → {s : S // arena.IsFinal s} → ℝ

/-- The rational-reward specialization used in algorithmic questions. -/
def TerminalRewardGame.HasRationalRewards {S I A : Type*}
    (g : TerminalRewardGame S I A) : Prop :=
  ∀ i f, ∃ q : ℚ, g.reward i f = (q : ℝ)

/-- The first final state supplies the payoff; nontermination pays zero. -/
noncomputable def TerminalRewardGame.runReward {S I A : Type*}
    (g : TerminalRewardGame S I A) (i : I) (r : ℕ → S) : ℝ := by
  classical
  exact if h : g.arena.Terminates r then
    g.reward i ⟨r (Nat.find h), Nat.find_spec h⟩ else 0

/-- Behavioral strategies observe the whole state history and use available actions. -/
def Strategy {S I A : Type*} (g : Arena S I A) (i : I) :=
  {σ : StateHistory S → PMF A //
    ∀ h, (σ h).support ⊆ g.allow i (h.val.getLast h.property)}

/-- The nonempty state prefix through time `n`. -/
def statePrefix {S : Type*} (r : ℕ → S) (n : ℕ) : StateHistory S :=
  ⟨(List.range (n + 1)).map r, by
    intro h
    have := congrArg List.length h
    simp at this⟩

/-- Independent simultaneous randomization followed by the arena transition. -/
noncomputable def nextProbability {S I A : Type*} [Fintype I] [Fintype A]
    (g : Arena S I A) (σ : ∀ i, Strategy g i) (h : StateHistory S) (t : S) : ℝ≥0∞ := by
  classical
  exact ∑ a : I → A, (∏ i, (σ i).val h (a i)) * g.tab (h.val.getLast h.property) a t

/-- The probability of a finite state prefix, including its initial state. -/
noncomputable def prefixProbability {S I A : Type*} [Fintype I] [Fintype A]
    (g : Arena S I A) (σ : ∀ i, Strategy g i) (s₀ : S) (r : ℕ → S) (n : ℕ) : ℝ≥0∞ := by
  classical
  exact if r 0 = s₀ then
    ∏ t ∈ Finset.range n, nextProbability g σ (statePrefix r t) (r (t + 1)) else 0

/-- Probability semantics determined by finite prefixes, with integrable terminal payoffs. -/
structure Semantics {S I A : Type*} [Fintype S] [Fintype I] [Fintype A]
    [MeasurableSpace S] (g : TerminalRewardGame S I A) where
  strategy_nonempty : ∀ i, Nonempty (Strategy g.arena i)
  law : (∀ i, Strategy g.arena i) → S → Measure (ℕ → S)
  probability : ∀ σ s₀, IsProbabilityMeasure (law σ s₀)
  cylinder : ∀ σ s₀ (r : ℕ → S) n,
    law σ s₀ {r' | ∀ t ≤ n, r' t = r t} = prefixProbability g.arena σ s₀ r n
  realizable : ∀ σ s₀, ∀ᵐ r ∂law σ s₀, g.arena.IsRun r
  unique : ∀ σ s₀ (μ : Measure (ℕ → S)), IsProbabilityMeasure μ →
    (∀ (r : ℕ → S) n,
      μ {r' | ∀ t ≤ n, r' t = r t} = prefixProbability g.arena σ s₀ r n) →
    μ = law σ s₀
  reward_measurable : ∀ i, Measurable (g.runReward i)
  reward_integrable : ∀ σ s₀ i, Integrable (g.runReward i) (law σ s₀)

/-- Expected terminal reward from the specified initial state. -/
noncomputable def expectedPayoff {S I A : Type*} [Fintype S] [Fintype I] [Fintype A]
    [MeasurableSpace S] {g : TerminalRewardGame S I A} (m : Semantics g)
    (s₀ : S) (i : I) (σ : ∀ j, Strategy g.arena j) : ℝ :=
  ∫ r, g.runReward i r ∂m.law σ s₀

/-- The strategic game whose choices are complete behavioral strategies. -/
noncomputable def strategicGame {S I A : Type*} [Fintype S] [Fintype I] [Fintype A]
    [MeasurableSpace S] {g : TerminalRewardGame S I A} (m : Semantics g) (s₀ : S) :
    MathlibExt.GameTheory.StrategicGame I (Strategy g.arena) :=
  ⟨expectedPayoff m s₀, m.strategy_nonempty⟩

/-- Nash equilibrium from `s₀` is exactly the unilateral expected-payoff inequality. -/
theorem isNash_iff {S I A : Type*} [Fintype S] [Fintype I] [Fintype A]
    [DecidableEq I] [MeasurableSpace S] {g : TerminalRewardGame S I A}
    (m : Semantics g) (s₀ : S) (σ : ∀ i, Strategy g.arena i) :
    (strategicGame m s₀).IsNash σ ↔
      ∀ (i : I) (σ' : Strategy g.arena i),
        expectedPayoff m s₀ i (Function.update σ i σ') ≤ expectedPayoff m s₀ i σ :=
  MathlibExt.GameTheory.StrategicGame.isNash_iff_update_le (strategicGame m s₀) σ

/-- Concurrent terminal-reward games on finite states, players and actions have
state-history behavioral strategies supported on available actions. Their independent
simultaneous randomization determines a unique probability measure on realizable runs.
Each player's payoff is the real reward of the first final state, or zero for
nontermination; `HasRationalRewards` specifies the algorithmic specialization.
`strategicGame` uses these expectations, and `isNash_iff` gives the Nash inequality.
Deterministic arenas are included through `deterministicArena`.

The state space carries its discrete sigma algebra (`MeasurableSingletonClass` on a
finite type); measurable, integrable payoffs make the expectations well defined.

Source: Patricia Bouyer, Nicolas Markey and Daniel Stan, "Stochastic Equilibria under
Imprecise Deviations in Terminal-Reward Concurrent Games", EPTCS 226 (2016), 61–75,
doi:10.4204/EPTCS.226.5, arXiv:1609.04089v1, Section 2, Definitions 1–4. -/
public def_wanted concurrent_terminal_reward_game_wanted {S I A : Type*}
    [Fintype S] [Fintype I] [Fintype A] [MeasurableSpace S] [MeasurableSingletonClass S]
    (g : TerminalRewardGame S I A) : Semantics g

end Cslib.ConcurrentTerminalRewardGamesWanted
