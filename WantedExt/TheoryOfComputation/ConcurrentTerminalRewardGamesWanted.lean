/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.GameTheory.ConcurrentTerminalReward

/-!
# Probability semantics of concurrent terminal-reward games

The model of `CSLibExt.GameTheory.ConcurrentTerminalReward` specifies, in `Semantics`, a probability
law on runs determined by the probabilities of finite state prefixes. Its construction for every
game on finite states, players and actions is registered here as a `def_wanted`.
-/

@[expose] public section

namespace Cslib.ConcurrentTerminalRewardGamesWanted

open Cslib.GameTheory.ConcurrentTerminalReward

/-- **Probability semantics of concurrent terminal-reward games.** Let g be a terminal-reward
game on finite types of states, players and actions, with the discrete sigma algebra on states.
Then every player has a behavioral strategy (every set of available actions is nonempty, so a
player can play a Dirac distribution on an available action), and each strategy profile and
initial state determine a unique probability measure on runs whose probability of every finite
state prefix is the prefix probability of independent simultaneous randomization. That measure
is concentrated on realizable runs, and under it each player's terminal reward is measurable and
integrable, so the expected payoffs of the strategic game of expected rewards are well defined.

Source: Patricia Bouyer, Nicolas Markey and Daniel Stan, "Stochastic Equilibria under
Imprecise Deviations in Terminal-Reward Concurrent Games", EPTCS 226 (2016), 61–75,
doi:10.4204/EPTCS.226.5, arXiv:1609.04089v1, Section 2, Definitions 1–4. -/
public def_wanted concurrent_terminal_reward_game_wanted {S I A : Type*}
    [Fintype S] [Fintype I] [Fintype A] [MeasurableSpace S] [MeasurableSingletonClass S]
    (g : TerminalRewardGame S I A) : Semantics g

end Cslib.ConcurrentTerminalRewardGamesWanted
