/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PerfectInfoTreeEquilibrium
import MathlibExt.GameTheory.MixedNashSupport
import MathlibExt.GameTheory.MixedPayoffComputations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Regressions for owner indexing, off-path choices, and chance and mixed weights. -/

namespace MathlibExtTest.GameTheory.PerfectInfoTreeEmbedding

open MathlibExt.GameTheory MathlibExt.GameTheory.PerfectInfoChanceGame
open Convexity
open scoped NNReal ENNReal BigOperators

private noncomputable def biased : PMF (Fin 2) := by
  let f (b : Fin 2) : ℝ≥0 := if b = 0 then 1 / 4 else 3 / 4
  refine PMF.ofFintype (fun b => (f b : ℝ≥0∞)) ?_
  rw [Fin.sum_univ_two, ← ENNReal.coe_add]
  change ((1 / 4 + 3 / 4 : ℝ≥0) : ℝ≥0∞) = 1
  norm_num

private noncomputable def chanceBranch : PerfectInfoChanceGame (Fin 3) :=
  .chance biased fun b => .leaf fun i => if i = 0 then (if b = 0 then 2 else 6) else 0

private noncomputable def decisionBranch : PerfectInfoChanceGame (Fin 3) :=
  .node 1 (n := 1) fun b => .leaf fun i =>
    if i = 0 then (if b = 0 then -2 else 1) else if i = 1 ∧ b = 0 then 4 else 0

private noncomputable def tree : PerfectInfoChanceGame (Fin 3) :=
  .node 0 (n := 1) (Fin.cases chanceBranch (fun _ => decisionBranch))

private noncomputable def profile (a b : Fin 2) (i : Fin 3) : tree.Strategy i := by
  refine ⟨fun _ => a, ?_⟩
  intro k
  refine Fin.cases ?_ (fun _ => ?_) k
  · exact fun _ => ()
  · exact ⟨fun _ => b, fun _ => ()⟩

-- The player who owns no decisions has no information labels; the chance
-- node and the other two players' decision nodes do not give phantom moves.
example : IsEmpty (tree.OwnedInfo 2) := by
  constructor
  intro h
  rcases h with h | ⟨a, h⟩
  · exact (by decide : (2 : Fin 3) ≠ 0) h.down
  · fin_cases a
    · obtain ⟨b, h⟩ := h
      exact h.elim
    · rcases h with h | ⟨b, h⟩
      · exact (by decide : (2 : Fin 3) ≠ 1) h.down
      · exact h.elim

private def offPath : tree.OwnedInfo 1 := .inr ⟨1, .inl ⟨rfl⟩⟩

example : ∃! o : tree.toOwnedExtensive.Occurrence,
    (tree.toOwnedExtensive.subtreeAt o).rootLabel = some ⟨1, offPath⟩ :=
  tree.existsUnique_ownedOccurrence 1 offPath

-- Changing a genuine but unreached move changes the plan. The embedding
-- must not quotient strategies merely by the realized outcome.
example : tree.ownedStrategyEquiv 1 (profile 0 0 1) offPath = (0 : Fin 2) ∧
    tree.ownedStrategyEquiv 1 (profile 0 1 1) offPath = (1 : Fin 2) := ⟨rfl, rfl⟩

private theorem chance_payoff : tree.outcome (profile 0 0) 0 = 5 := by
  change (∑ b : Fin 2, (biased b).toReal * (if b = 0 then 2 else 6)) = 5
  norm_num [biased, PMF.ofFintype_apply, Fin.sum_univ_two]

-- The weighted result is 5, not 2, 6, or the unweighted average 4.
example : tree.toOwnedExtensive.toStrategicGame.payoff 0
    (fun i => tree.ownedStrategyEquiv i (profile 0 0 i)) = 5 :=
  (tree.payoff_toOwnedExtensive (profile 0 0) 0).trans chance_payoff

private theorem backward : tree.IsBackwardInduction (profile 0 0) := by
  constructor
  · intro k
    fin_cases k
    · exact le_rfl
    · change (-2 : ℝ) ≤ tree.outcome (profile 0 0) 0
      rw [chance_payoff]
      norm_num
  · intro k
    fin_cases k
    · intro a
      trivial
    · change decisionBranch.IsBackwardInduction (fun i => (profile 0 0 i).2 1)
      constructor
      · intro a
        fin_cases a
        · change (4 : ℝ) ≤ 4
          norm_num
        · change (0 : ℝ) ≤ 4
          norm_num
      · intro a
        trivial

example : tree.toOwnedExtensive.toStrategicGame.IsNash
    (fun i => tree.ownedStrategyEquiv i (profile 0 0 i)) :=
  tree.isNash_toOwnedExtensive_of_backwardInduction backward

private theorem root_choices_ne : profile 0 0 0 ≠ profile 1 0 0 := by
  intro h
  have he := congrArg (fun s : tree.Strategy 0 => s.1 rfl) h
  change (0 : Fin 2) = 1 at he
  exact (by decide : (0 : Fin 2) ≠ 1) he

private noncomputable def mixed : StdSimplex ℝ (tree.Strategy 0) :=
  StdSimplex.duple (profile 0 0 0) (profile 1 0 0)
    (s := 1 / 4) (t := 3 / 4) (by norm_num) (by norm_num) (by norm_num)

-- Different complete plans retain different, nonzero probability weights.
example :
    (StrategicGame.mixedStrategyCongr (tree.ownedStrategyEquiv 0) mixed).weights
        (tree.ownedStrategyEquiv 0 (profile 0 0 0)) = 1 / 4 ∧
    (StrategicGame.mixedStrategyCongr (tree.ownedStrategyEquiv 0) mixed).weights
        (tree.ownedStrategyEquiv 0 (profile 1 0 0)) = 3 / 4 := by
  rw [StrategicGame.mixedStrategyCongr_weights, StrategicGame.mixedStrategyCongr_weights]
  simp [mixed, StdSimplex.duple, root_choices_ne, root_choices_ne.symm]

private noncomputable def pointProfile (i : Fin 3) : StdSimplex ℝ (tree.Strategy i) :=
  StdSimplex.single (profile 0 0 i)

private noncomputable def mixedProfile : ∀ i, StdSimplex ℝ (tree.Strategy i) :=
  Function.update pointProfile 0 mixed

private theorem payoff_point_deviation (a : tree.Strategy 0) :
    MixedNashExistence.expectedPayoff tree.strategicForm.payoff
        (Function.update pointProfile 0 (StdSimplex.single a)) 0 =
      tree.strategicForm.payoff 0 (Function.update (profile 0 0) 0 a) := by
  have he : Function.update pointProfile 0 (StdSimplex.single a) =
      (fun i => StdSimplex.single ((Function.update (profile 0 0) 0 a) i)) := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp
    · simp [Function.update_of_ne hi, pointProfile]
  rw [he, MixedNashExistence.expectedPayoff_single]

private theorem mixed_payoff :
    MixedNashExistence.expectedPayoff tree.strategicForm.payoff mixedProfile 0 = -1 / 4 := by
  classical
  have h₀ : tree.strategicForm.payoff 0 (Function.update (profile 0 0) 0 (profile 0 0 0)) = 5 := by
    rw [Function.update_eq_self]
    exact chance_payoff
  have h₁ : tree.strategicForm.payoff 0 (Function.update (profile 0 0) 0 (profile 1 0 0)) = -2 := by
    rfl
  rw [mixedProfile, MixedNashExistence.expectedPayoff_update_eq_sum_update_single]
  simp only [mixed, StdSimplex.duple, Finsupp.add_apply, add_mul, Finset.sum_add_distrib,
    Finsupp.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [payoff_point_deviation, payoff_point_deviation, h₀, h₁]
  norm_num

private noncomputable def embeddedMixedProfile (i : Fin 3) :
    StdSimplex ℝ (ExtensiveFormGame.PureStrategy tree.OwnedAct i) :=
  StrategicGame.mixedStrategyCongr (tree.ownedStrategyEquiv i) (mixedProfile i)

-- Chance contributes 5 and the off-path player's fixed action would give
-- -2 on the other branch. Swapping the root weights changes the expectation.
example : MixedNashExistence.expectedPayoff tree.strategicForm.payoff mixedProfile 0 = -1 / 4 ∧
    MixedNashExistence.expectedPayoff tree.toOwnedExtensive.toStrategicGame.payoff
      embeddedMixedProfile 0 = -1 / 4 := by
  refine ⟨mixed_payoff, ?_⟩
  exact (StrategicGame.expectedPayoff_piCongrRight tree.strategicForm
    tree.toOwnedExtensive.toStrategicGame tree.ownedStrategyEquiv
    (fun i s => tree.payoff_toOwnedExtensive s i) mixedProfile 0).trans mixed_payoff

-- The chance-branch deviation yields 5, so the same mixed profile is not
-- Nash in either form. This uses the mixed-Nash correspondence itself.
example : ¬ MixedNashExistence.IsMixedNash tree.strategicForm.payoff mixedProfile ∧
    ¬ MixedNashExistence.IsMixedNash tree.toOwnedExtensive.toStrategicGame.payoff
      embeddedMixedProfile := by
  have hn : ¬ MixedNashExistence.IsMixedNash tree.strategicForm.payoff mixedProfile := by
    intro h
    have hd := h 0 (StdSimplex.single (profile 0 0 0))
    rw [mixedProfile, Function.update_idem, payoff_point_deviation, Function.update_eq_self] at hd
    change tree.outcome (profile 0 0) 0 ≤ _ at hd
    rw [chance_payoff] at hd
    have he : MixedNashExistence.expectedPayoff tree.strategicForm.payoff
        (Function.update pointProfile 0 mixed) 0 = -1 / 4 := mixed_payoff
    rw [he] at hd
    norm_num at hd
  exact ⟨hn, fun h => hn ((tree.isMixedNash_toOwnedExtensive_iff mixedProfile).mp h)⟩

end MathlibExtTest.GameTheory.PerfectInfoTreeEmbedding
