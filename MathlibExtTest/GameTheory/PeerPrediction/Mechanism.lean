/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PeerPrediction.Mechanism
public import MathlibExtTest.GameTheory.PeerPrediction.CommonPrior
import Mathlib.Tactic

/-!
# Tests for the peer-prediction method

Proposition 1 of Miller, Resnick and Zeckhauser (Management Science 51(9), 2005, Section 2.1)
checked on three players on a cycle, each scored against the next. The models are the examples
of `MathlibExtTest.GameTheory.PeerPrediction.CommonPrior`; the symmetric one is a worked example
not taken from the source.

* In the symmetric example, truthful reporting is a Bayesian Nash equilibrium for the
  logarithmic and quadratic rules, and a false announcement of the high type costs
  `(1 / 4) * log (5 / 3)` under the log rule.
* Everybody announcing the same fixed signal is also an equilibrium there, although the example
  is stochastically relevant and the truthful equilibrium is strict (Kong, Ligett and
  Schoenebeck, WINE 2016).
* With equal likelihood rows both announcements tie, so no incentive is strict.
* Truthful reporting is also an equilibrium with the numbers of the source's worked example.
-/
set_option autoImplicit false

@[expose] public section

open scoped BigOperators

namespace MathlibExtTest.GameTheory.PeerPrediction.Mechanism

open MathlibExt.GameTheory
open MathlibExt.GameTheory.PeerPrediction
open MathlibExt.GameTheory.PeerPrediction.SignalModel
open MathlibExt.GameTheory.ProperScoring (logRule quadraticRule expectedScore)
open MathlibExtTest.GameTheory.PeerPrediction.CommonPrior

/-- Three players on a cycle: player `i` is scored against player `i + 1`. -/
def cycle : PeerAssignment (Fin 3) where
  ref i := i + 1
  ref_ne := by decide

/-- A single player has no admissible reference player. -/
example : IsEmpty (PeerAssignment (Fin 1)) :=
  ⟨fun ρ => ρ.ref_ne 0 (Subsingleton.elim _ _)⟩

/-- The log-rule peer-prediction game of the symmetric example on the cycle. -/
noncomputable abbrev logGame : BayesianGame (Fin 3) (fun _ => Fin 2) (fun _ => Fin 2) :=
  binary.game cycle (logRule (Fin 2))

/-- The log-rule payment of the symmetric example. -/
theorem binary_payment_log (a k : Fin 2) :
    binary.payment (logRule (Fin 2)) a k = Real.log (if a = k then 5 / 8 else 3 / 8) := by
  simp only [payment, logRule, binary_peerPosterior]

/-- **Proposition 1, logarithmic rule.** Truthful reporting is a Bayesian Nash equilibrium of
the three-player cycle. -/
example : logGame.IsBayesNash truthful :=
  (binary.isBayesNash_truthful_and_condInterim_lt_logRule cycle
    binary_stochasticallyRelevant).1

/-- **Proposition 1, quadratic rule.** -/
example : (binary.game cycle (quadraticRule (Fin 2))).IsBayesNash truthful :=
  (binary.isBayesNash_truthful_and_condInterim_lt_of_isStrictlyProper cycle
    (ProperScoring.quadraticRule_isStrictlyProper (Fin 2)) binary_stochasticallyRelevant).1

/-- The truthful ex-interim payoff of a high type: `5 / 8 * log (5 / 8) + 3 / 8 * log (3 / 8)`. -/
theorem logGame_truthful (i : Fin 3) :
    logGame.condInterim truthful i 1 =
      5 / 8 * Real.log (5 / 8) + 3 / 8 * Real.log (3 / 8) := by
  rw [condInterim_truthful]
  simp [expectedScore, logRule, binary_peerPosterior, Fin.sum_univ_two]
  ring

/-- A high type announcing low: `5 / 8 * log (3 / 8) + 3 / 8 * log (5 / 8)`. -/
theorem logGame_false (i : Fin 3) :
    logGame.condInterim (Function.update truthful i (fun _ => 0)) i 1 =
      5 / 8 * Real.log (3 / 8) + 3 / 8 * Real.log (5 / 8) := by
  rw [condInterim_deviate]
  simp [expectedScore, logRule, binary_peerPosterior, Fin.sum_univ_two]
  ring

/-- **False-type penalty.** Announcing low as a high type costs `(1 / 4) * log (5 / 3) > 0`. -/
example (i : Fin 3) :
    logGame.condInterim truthful i 1 -
        logGame.condInterim (Function.update truthful i (fun _ => 0)) i 1 =
      1 / 4 * Real.log (5 / 3) ∧ 0 < 1 / 4 * Real.log (5 / 3) := by
  refine ⟨?_, by have := Real.log_pos (by norm_num : (1 : ℝ) < 5 / 3); positivity⟩
  rw [logGame_truthful, logGame_false,
    show (5 / 3 : ℝ) = (5 / 8) / (3 / 8) by norm_num,
    Real.log_div (by norm_num : (5 / 8 : ℝ) ≠ 0) (by norm_num : (3 / 8 : ℝ) ≠ 0)]
  ring

/-- The strict inequality for every player, type and false announcement. -/
example (i : Fin 3) (c a : Fin 2) (h : a ≠ c) :
    logGame.condInterim (Function.update truthful i (fun _ => a)) i c <
      logGame.condInterim truthful i c :=
  (binary.isBayesNash_truthful_and_condInterim_lt_logRule cycle
    binary_stochasticallyRelevant).2 i c a h

/-- **An uninformative equilibrium.** Everybody announcing high, whatever they observe, is a
Bayesian Nash equilibrium of the same game: `log (3 / 8) ≤ log (5 / 8)`. -/
theorem logGame_constant_one : logGame.IsBayesNash (constant 1) := by
  rw [isBayesNash_constant_iff]
  intro a
  rw [binary_payment_log, binary_payment_log]
  fin_cases a
  · simp only [Fin.zero_eta, Fin.isValue, zero_ne_one, ite_false, ite_true]
    exact Real.log_le_log (by norm_num) (by norm_num)
  · simp

/-- Everybody announcing low is an equilibrium too. -/
example : logGame.IsBayesNash (constant 0) := by
  rw [isBayesNash_constant_iff]
  intro a
  rw [binary_payment_log, binary_payment_log]
  fin_cases a
  · simp
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ite_false, ite_true]
    exact Real.log_le_log (by norm_num) (by norm_num)

/-- The uninformative and the truthful profiles are different, and the truthful one is strict. -/
example : (constant 1 : Fin 3 → Fin 2 → Fin 2) ≠ truthful ∧
    logGame.IsBayesNash (constant 1) ∧ logGame.IsBayesNash truthful ∧
    logGame.condInterim (Function.update truthful 0 (fun _ => 0)) 0 1 <
      logGame.condInterim truthful 0 1 := by
  refine ⟨fun h => absurd (congrFun (congrFun h 0) 0) (by decide), logGame_constant_one,
    (binary.isBayesNash_truthful_and_condInterim_lt_logRule cycle
      binary_stochasticallyRelevant).1,
    (binary.isBayesNash_truthful_and_condInterim_lt_logRule cycle
      binary_stochasticallyRelevant).2 0 1 0 (by decide)⟩

/-- Against a constant high reference the own signal is ignored: announcing high earns
`log (5 / 8)` and announcing low `log (3 / 8)`, at either signal. -/
example (own : Fin 2) :
    binary.interimPayoff (logRule (Fin 2)) own 1 (fun _ => 1) = Real.log (5 / 8) ∧
      binary.interimPayoff (logRule (Fin 2)) own 0 (fun _ => 1) = Real.log (3 / 8) := by
  rw [interimPayoff_const, interimPayoff_const, binary_payment_log, binary_payment_log]
  simp

/-- Against a truthful reference, a high type announcing high earns
`5 / 8 * log (5 / 8) + 3 / 8 * log (3 / 8)`. -/
example : binary.interimPayoff (logRule (Fin 2)) 1 1 id =
    5 / 8 * Real.log (5 / 8) + 3 / 8 * Real.log (3 / 8) := by
  simp [interimPayoff, binary_payment_log, binary_peerPosterior, Fin.sum_univ_two]
  ring

/-- **No relevance, payoff tie.** In the irrelevant example a high type announcing low earns
exactly the truthful payoff, `log (1 / 2)`. -/
example (i : Fin 3) :
    (irrelevant.game cycle (logRule (Fin 2))).condInterim
        (Function.update truthful i (fun _ => 0)) i 1 =
      (irrelevant.game cycle (logRule (Fin 2))).condInterim truthful i 1 ∧
    (irrelevant.game cycle (logRule (Fin 2))).condInterim truthful i 1 = Real.log (1 / 2) := by
  refine ⟨condInterim_deviate_eq_of_peerPosterior_eq _ cycle _ i
    (funext fun s' => by rw [irrelevant_peerPosterior, irrelevant_peerPosterior]), ?_⟩
  rw [condInterim_truthful]
  simp [expectedScore, logRule, irrelevant_peerPosterior]

/-- In the irrelevant example strict incentives fail. -/
example : ¬ ∀ (i : Fin 3) (c a : Fin 2), a ≠ c →
    (irrelevant.game cycle (logRule (Fin 2))).condInterim
        (Function.update truthful i (fun _ => a)) i c <
      (irrelevant.game cycle (logRule (Fin 2))).condInterim truthful i c := by
  rw [forall_condInterim_deviate_lt_iff _ cycle (isStrictlyProperOnPositive_logRule (Fin 2))]
  exact irrelevant_not_stochasticallyRelevant

/-- **Proposition 1 with the numbers of the source's worked example**, log rule, on the cycle. -/
example : (sourceExample.game cycle (logRule (Fin 2))).IsBayesNash truthful :=
  (sourceExample.isBayesNash_truthful_and_condInterim_lt_logRule cycle
    sourceExample_stochasticallyRelevant).1

end MathlibExtTest.GameTheory.PeerPrediction.Mechanism
