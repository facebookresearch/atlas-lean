/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.GameTheory.ConcurrentTerminalRewardSemantics

/-!
# Stationary strategies and Nash equilibria in concurrent terminal-reward games

A behavioral strategy sees a nonempty history of states, not the actions that led to it.
Stationarity requires it to forget everything except the last state. This restriction is on a
strategy, not on deviations: even from a stationary profile, a deviator may use the whole history.
The payoffs used below come from the constructed cylinder law of the finite game, not an extra
choice of probability measure. The approximation parameter bounds a gain in expected reward;
it does not bound the precision with which a deviator can change an action distribution.

## References

* Bouyer, Markey and Stan, [Stochastic Equilibria under Imprecise Deviations in Terminal-Reward
  Concurrent Games](https://doi.org/10.4204/EPTCS.226.5), §§2.1–2.3.
* Asadi, Brice, Chatterjee and Thejaswini, [ε-Stationary Nash Equilibria in Multi-Player
  Stochastic Graph Games](https://doi.org/10.4230/LIPIcs.FSTTCS.2025.9), §2.
-/

@[expose] public section

namespace Cslib.GameTheory.ConcurrentTerminalReward

open Cslib.ConcurrentTerminalRewardGamesWanted (concurrent_terminal_reward_game_wanted)
open scoped ENNReal NNReal

/-- A mixed strategy is stationary if any two nonempty state histories ending in the same state
are assigned the same action distribution. The distribution need not be a point mass.

Sources: Bouyer, Markey and Stan, *Stochastic Equilibria under Imprecise Deviations in
Terminal-Reward Concurrent Games*, §2.2, strategy classes following Definition 3. -/
def Strategy.IsStationary {S I A : Type*} {g : Arena S I A} {i : I} (σ : Strategy g i) : Prop :=
  ∀ h k : StateHistory S, h.val.getLast h.property = k.val.getLast k.property → σ.val h = σ.val k

/-- A policy assigning a distribution supported on the available actions at each state induces a
behavioral strategy by reading the policy at the last state of the observed history.

Sources: Bouyer, Markey and Stan, §2.2, Definition 3 and the stationary subclass. -/
def Strategy.ofStatePolicy {S I A : Type*} {g : Arena S I A} {i : I}
    (p : ∀ s, {μ : PMF A // μ.support ⊆ g.allow i s}) : Strategy g i :=
  ⟨fun h => (p (h.val.getLast h.property)).val, fun h => (p (h.val.getLast h.property)).property⟩

/-- A strategy is stationary exactly when it comes from an admissible state policy. In the
forward direction the policy at a state is recovered from the one-state history there.

Sources: Derived here from Bouyer, Markey and Stan, §2.2, following Definition 3. -/
theorem Strategy.isStationary_iff_exists_statePolicy {S I A : Type*} {g : Arena S I A} {i : I}
    (σ : Strategy g i) :
    σ.IsStationary ↔ ∃ p, σ = Strategy.ofStatePolicy p := by
  constructor
  · intro hσ
    let one (s : S) : StateHistory S := ⟨[s], by simp⟩
    refine ⟨fun s => ⟨σ.val (one s), σ.property (one s)⟩, Subtype.ext (funext fun h => ?_)⟩
    exact hσ h (one (h.val.getLast h.property)) rfl
  · rintro ⟨p, rfl⟩ h k hk
    exact congrArg (fun s => (p s).val) hk

/-- If every player's action distribution at `h` is a point mass, the one-step transition
probability at `h` is the arena transition probability at that joint action. This holds even
if `h` has zero probability under the profile, and the arena transition may be stochastic.

Sources: Derived here from Bouyer, Markey and Stan, §§2.1–2.2, Definitions 1 and 3. -/
theorem nextProbability_of_pure {S I A : Type*} [Fintype I] [Fintype A] {g : Arena S I A}
    (σ : ∀ j, Strategy g j)
    (h : StateHistory S) (a : I → A) (ha : ∀ j, (σ j).val h = PMF.pure (a j)) (t : S) :
    nextProbability g σ h t = g.tab (h.val.getLast h.property) a t := by
  classical
  unfold nextProbability
  rw [Finset.sum_eq_single a]
  · simp [ha]
  · intro b _ hba
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hba
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [ha]; exact PMF.pure_apply_of_ne _ _ hj),
      zero_mul]
  · simp

/-- From `s₀`, a profile is an additive `ε`-Nash equilibrium if, for every player and every
alternative behavioral strategy of that player, the expected terminal reward after replacing
just that strategy is at most the original expected reward plus `ε`. The expectation uses the
unique law induced by independent concurrent choices. The tolerance is nonnegative by type.

Sources: Bouyer, Markey and Stan, §2.3, Definition 4 (exact equilibrium); Asadi, Brice,
Chatterjee and Thejaswini, *ε-Stationary Nash Equilibria in Multi-Player Stochastic Graph
Games*, §2, Definition 4 (additive tolerance for positive ε in their stationary turn-based
setting). Here zero is included and deviations range over all state-history strategies. -/
def TerminalRewardGame.IsEpsilonNash {S I A : Type*} [Fintype S] [Fintype I] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] [DecidableEq I]
    (G : TerminalRewardGame S I A) (s₀ : S) (ε : ℝ≥0)
    (σ : ∀ j, Strategy G.arena j) : Prop :=
  let m := concurrent_terminal_reward_game_wanted G
  ∀ i (τ : Strategy G.arena i),
    expectedPayoff m s₀ i (Function.update σ i τ) ≤ expectedPayoff m s₀ i σ + ε

/-- Zero tolerance is exactly Nash equilibrium in the strategic game of expected terminal
rewards from the initial state, with no restriction to stationary deviations.

Sources: Bouyer, Markey and Stan, §2.3, Definition 4; the zero-tolerance equivalence is derived
here. -/
theorem TerminalRewardGame.isEpsilonNash_zero_iff {S I A : Type*}
    [Fintype S] [Fintype I] [Fintype A] [MeasurableSpace S] [MeasurableSingletonClass S]
    [DecidableEq I]
    (G : TerminalRewardGame S I A) (s₀ : S)
    (σ : ∀ j, Strategy G.arena j) :
    G.IsEpsilonNash s₀ 0 σ ↔
      (strategicGame (concurrent_terminal_reward_game_wanted G) s₀).IsNash σ := by
  rw [MathlibExt.GameTheory.StrategicGame.isNash_iff_update_le]
  simp [TerminalRewardGame.IsEpsilonNash, strategicGame]

end Cslib.GameTheory.ConcurrentTerminalReward
