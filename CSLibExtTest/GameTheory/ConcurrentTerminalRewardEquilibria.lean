/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.GameTheory.ConcurrentTerminalRewardEquilibria
import Mathlib.Tactic.NormNum

/-!
# A two-player terminal voting game

At state `0` both players vote simultaneously. Two yes votes reach the sink `2`, paying both
players one; any other pair reaches sink `1`, paying zero. The cylinder calculation keeps the
two mixed distributions arbitrary. The profile in which just the second player votes yes has
a profitable deviation of exactly one, whereas two yes votes are an exact equilibrium.
-/

namespace CSLibExtTest.GameTheory.ConcurrentTerminalRewardEquilibria

open MeasureTheory Cslib.GameTheory.ConcurrentTerminalReward
open Cslib.ConcurrentTerminalRewardGamesWanted (concurrent_terminal_reward_game_wanted)
open scoped ENNReal NNReal

/-- A unanimous yes leads to state two, and every other vote leads to state one.

Sources: Test construction for Bouyer, Markey and Stan, §2.1, Definition 1. -/
private def sink (yes : Bool) : Fin 3 := if yes then 2 else 1

/-- Both players can vote either way at any state. The initial vote selects an absorbing state;
only the unanimous-yes sink pays one, to both players.

Sources: Test construction for Bouyer, Markey and Stan, §2.1, Definitions 1–2. -/
private noncomputable def game : TerminalRewardGame (Fin 3) Bool Bool where
  arena := deterministicArena (fun _ _ => Set.univ) (fun _ _ => Set.univ_nonempty)
    (fun s a => if s = 0 then sink (a false && a true) else s)
  reward _ f := if f.val = 2 then 1 else 0

/-- The probability semantics constructed from the voting arena.

Sources: Bouyer, Markey and Stan, §2.2, cylinder probabilities. -/
private noncomputable abbrev m := concurrent_terminal_reward_game_wanted game

/-- Vote with the same distribution at every observed history.

Sources: Bouyer, Markey and Stan, §2.2, stationary strategies after Definition 3. -/
private noncomputable def ballot (i : Bool) (p : PMF Bool) : Strategy game.arena i :=
  Strategy.ofStatePolicy fun _ => ⟨p, Set.subset_univ _⟩

example (i : Bool) (p : PMF Bool) : (ballot i p).IsStationary :=
  (Strategy.isStationary_iff_exists_statePolicy _).2 ⟨_, rfl⟩

/-- A voter uses only states but remembers whether this is the first observation.

Sources: Test construction for Bouyer, Markey and Stan, §2.2, Definition 3. -/
private noncomputable def firstVote : Strategy game.arena false :=
  ⟨fun h => PMF.pure (decide (h.val.length = 1)), fun _ => Set.subset_univ _⟩

example : ¬ firstVote.IsStationary := by
  intro h
  have he := h ⟨[1], by decide⟩ ⟨[0, 1], by decide⟩ rfl
  have hp := congrArg (fun p : PMF Bool => p true) he
  norm_num [firstVote, PMF.pure_apply] at hp

/-- The infinite sequence starting at state zero and then remaining at the indicated sink.

Sources: Test construction for Bouyer, Markey and Stan, §2.2, cylinder probabilities. -/
private def path (b : Bool) (n : ℕ) : Fin 3 := if n = 0 then 0 else sink b

/-- The pure stationary profile casting the votes `a`.

Sources: Bouyer, Markey and Stan, §2.2, pure stationary strategies following Definition 3. -/
private noncomputable def votes (a : Bool → Bool) (i : Bool) : Strategy game.arena i :=
  ballot i (PMF.pure (a i))

private theorem sink_final (b : Bool) : game.arena.IsFinal (sink b) := by
  intro a
  cases b <;> simp [game, deterministicArena, sink]

private theorem start_not_final : ¬ game.arena.IsFinal 0 := by
  intro h
  have hp := congrArg (fun p : PMF (Fin 3) => p 0) (h fun _ => true)
  norm_num [game, deterministicArena, sink, PMF.pure_apply] at hp

-- The probability of unanimous yes is the product, not a joint distribution chosen by a player.
example (p : Bool → PMF Bool) :
    m.law (fun i => ballot i (p i)) 0 {r | ∀ k ≤ 1, r k = path true k} =
      p true true * p false true := by
  classical
  rw [m.cylinder]
  simp only [prefixProbability, path, Finset.prod_range_one]
  change nextProbability game.arena _ _ 2 = _
  unfold nextProbability
  rw [Finset.sum_eq_single (fun _ => true)]
  · change (∏ j, p j true) * PMF.pure (2 : Fin 3) 2 = _
    simp
  · intro b _ hb
    have hno : (b false && b true) = false := by
      cases h₀ : b false <;> cases h₁ : b true <;> try rfl
      exact (hb (funext fun j => by cases j <;> assumption)).elim
    change _ * PMF.pure (sink (b false && b true)) (2 : Fin 3) = 0
    rw [hno, PMF.pure_apply_of_ne _ _ (by decide), mul_zero]
  · simp

private theorem payoff_votes (a : Bool → Bool) (i : Bool) :
    expectedPayoff m 0 i (votes a) = if a false && a true then 1 else 0 := by
  classical
  let b := a false && a true
  let μ := m.law (votes a) 0
  have : IsProbabilityMeasure μ := m.probability _ _
  have hc : μ {r | ∀ k ≤ 1, r k = path b k} = 1 := by
    rw [show μ = m.law (votes a) 0 from rfl, m.cylinder]
    simp only [prefixProbability, path, Finset.prod_range_one]
    rw [nextProbability_of_pure (votes a) _ a (fun _ => rfl)]
    simp [game, deterministicArena, statePrefix, sink, b, path]
  have hm : Measurable fun r : ℕ → Fin 3 => ∀ k ≤ 1, r k = path b k :=
    Measurable.forall fun k : ℕ => measurable_const.imp
      ((measurable_pi_apply (X := fun _ : ℕ => Fin 3) k).eq_const (path b k))
  have he : ∀ᵐ r ∂μ, game.runReward i r = (if b then 1 else 0 : ℝ) := by
    filter_upwards [(ae_iff_prob_eq_one hm).2 hc] with r hr
    have h₀ : r 0 = 0 := hr 0 (by decide)
    have h₁ : r 1 = sink b := hr 1 le_rfl
    have hf : game.arena.IsFinal (r 1) := h₁ ▸ sink_final b
    have ht : game.arena.Terminates r := ⟨1, hf⟩
    have hn : Nat.find ht = 1 := (Nat.find_eq_iff ht).2 ⟨hf, fun k hk => by
      have : k = 0 := by omega
      simpa [this, h₀] using start_not_final⟩
    unfold TerminalRewardGame.runReward
    rw [dite_eq_left ht]
    change (if r (Nat.find ht) = 2 then 1 else 0) = _
    rw [hn, h₁]
    cases b <;> norm_num [sink]
  change ∫ r, game.runReward i r ∂μ = _
  rw [integral_congr_ae he, integral_const]
  simp [b]

private theorem payoff_le_one (σ : ∀ j, Strategy game.arena j) (i : Bool) :
    expectedPayoff m 0 i σ ≤ 1 := by
  have := m.probability σ 0
  have h (r : ℕ → Fin 3) : game.runReward i r ≤ 1 := by
    classical
    unfold TerminalRewardGame.runReward
    split
    · change (if _ then (1 : ℝ) else 0) ≤ 1
      split <;> norm_num
    · norm_num
  have := integral_mono_ae (m.reward_integrable σ 0 i) (integrable_const (1 : ℝ))
    (ae_of_all _ h)
  simpa [expectedPayoff] using this

example : (strategicGame m 0).IsNash (votes fun _ => true) := by
  apply (game.isEpsilonNash_zero_iff _ _).1
  intro i τ
  change expectedPayoff m 0 i _ ≤ expectedPayoff m 0 i (votes fun _ => true) + _
  rw [payoff_votes]
  simpa using payoff_le_one (Function.update (votes fun _ => true) i τ) i

-- One no voter can gain exactly one by switching to yes; the endpoint is included.
example (ε : ℝ≥0) : game.IsEpsilonNash 0 ε (votes id) ↔ 1 ≤ ε := by
  constructor
  · intro h
    have hh := h false (ballot false (PMF.pure true))
    have hu : Function.update (votes id) false (ballot false (PMF.pure true)) =
        votes (fun _ => true) := by
      funext i
      cases i <;> simp [Function.update, votes]
    change expectedPayoff m 0 false _ ≤ expectedPayoff m 0 false (votes id) + (ε : ℝ) at hh
    rw [hu, payoff_votes, payoff_votes] at hh
    simpa using hh
  · intro h i τ
    change expectedPayoff m 0 i _ ≤ expectedPayoff m 0 i (votes id) + (ε : ℝ)
    rw [payoff_votes]
    exact (payoff_le_one _ _).trans (by simpa using h)

end CSLibExtTest.GameTheory.ConcurrentTerminalRewardEquilibria
