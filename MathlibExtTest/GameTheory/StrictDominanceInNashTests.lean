/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.StrictDominanceInNash
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.StrictDominanceInNash

open Convexity MathlibExt.GameTheory MathlibExt.GameTheory.MixedNashExistence

private def gain : StrategicGame Unit (fun _ => Bool) where
  payoff _ s := if s () then 1 else 0
  strategy_nonempty _ := ⟨false⟩

private theorem false_dominated (p : Unit → Bool) :
    gain.payoff () (Function.update p () false) < gain.payoff () (Function.update p () true) := by
  norm_num [gain]

example : gain.IsNash (fun _ => true) := by
  apply (gain.isNash_iff_update_le _).mpr
  intro i b
  cases i
  cases b <;> norm_num [gain]

example {s : Unit → Bool} (h : gain.IsNash s) : s () = true := by
  have hn := gain.ne_of_isNash_of_strictlyDominated h () false true false_dominated
  simpa using hn

private theorem false_mixed_dominated :
    gain.IsStrictlyDominatedByMixed () false (StdSimplex.single true) := by
  intro s _
  simp [gain, StdSimplex.weights_single]

example {σ : Unit → StdSimplex ℝ Bool} (h : IsMixedNash gain.payoff σ) :
    (σ ()).weights false = 0 :=
  gain.weight_eq_zero_of_isMixedNash_of_isStrictlyDominatedByMixed h () false
    (StdSimplex.single true) false_mixed_dominated

private theorem gain_expected_pure (b : Bool) :
    expectedPayoff gain.payoff (fun _ => StdSimplex.single b) () = (if b then 1 else 0) := by
  classical
  rw [expectedPayoff, Finset.sum_eq_single (fun _ => b)]
  · simp [gain, StdSimplex.weights_single]
  · intro s _ hs
    have hne : s () ≠ b := by
      intro h
      apply hs
      funext i
      cases i
      exact h
    have hz : (∏ i : Unit, (StdSimplex.single (R := ℝ) b).weights (s i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ()) (by simp [StdSimplex.weights_single, Ne.symm hne])
    rw [hz, zero_mul]
  · simp

private theorem gain_mixed_nash :
    IsMixedNash gain.payoff (fun _ => StdSimplex.single true) := by
  apply (isMixedNash_iff_forall_pureExpectedPayoff_le _ _).mpr
  intro i b
  cases i
  have heq : Function.update (fun _ : Unit => StdSimplex.single (R := ℝ) true) ()
      (StdSimplex.single b) = fun _ => StdSimplex.single b := by
    funext i
    cases i
    simp
  rw [pureExpectedPayoff, heq, gain_expected_pure, gain_expected_pure]
  cases b <;> norm_num

example : (StdSimplex.single (R := ℝ) true).weights false = 0 :=
  gain.weight_eq_zero_of_isMixedNash_of_isStrictlyDominatedByMixed gain_mixed_nash () false
    (StdSimplex.single true) false_mixed_dominated

private def coordinated : StrategicGame (Fin 2) (fun _ => Bool) where
  payoff _ s := if s 0 && s 1 then 1 else 0
  strategy_nonempty _ := ⟨false⟩

/-- The all-false profile is a Nash equilibrium of the coordination game. -/
example : coordinated.IsNash (fun _ => false) := by
  apply (coordinated.isNash_iff_update_le _).mpr
  intro i b
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with h | h <;> subst i <;> simp [coordinated, Function.update_of_ne]

/-- Its first player's equilibrium action is weakly dominated by the action `true`. -/
example : coordinated.IsWeaklyDominatedByMixed 0 false (StdSimplex.single true) := by
  constructor
  · intro s _
    cases h : s 1 <;> simp [coordinated, h, StdSimplex.weights_single]
  · refine ⟨fun _ => true, fun _ _ => Set.mem_univ _, ?_⟩
    norm_num [coordinated, Fintype.sum_bool, StdSimplex.weights_single]

/-- Neither pure alternative wins against both opponent choices, but their fair mixture does. -/
private def splitPayoff : StrategicGame (Fin 2) (fun _ => Fin 3) where
  payoff i s := if i = 0 then
    if (s 0 = 1 ∧ s 1 = 0) ∨ (s 0 = 2 ∧ s 1 ≠ 0) then 1 else 0
    else 0
  strategy_nonempty _ := ⟨0⟩

private noncomputable def fairAlternatives : StdSimplex ℝ (Fin 3) :=
  StdSimplex.duple 1 2 (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num)

private theorem split_dominated : splitPayoff.IsStrictlyDominatedByMixed 0 0 fairAlternatives := by
  intro s _
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  by_cases hs : s 1 = 0 <;>
    norm_num [splitPayoff, fairAlternatives, StdSimplex.duple, Finsupp.add_apply,
      Finsupp.single_apply, Fin.sum_univ_three, Function.update_of_ne h01, hs]

example (b : Fin 3) :
    ¬ ∀ p, splitPayoff.payoff 0 (Function.update p 0 0) <
      splitPayoff.payoff 0 (Function.update p 0 b) := by
  intro h
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  by_cases hb : b = 1
  · subst b
    simpa [splitPayoff, Function.update_of_ne h01] using h (fun _ => 1)
  · simpa [splitPayoff, Function.update_of_ne h01, hb] using h (fun _ => 0)

example {σ : ∀ _ : Fin 2, StdSimplex ℝ (Fin 3)} (h : IsMixedNash splitPayoff.payoff σ) :
    (σ 0).weights 0 = 0 :=
  splitPayoff.weight_eq_zero_of_isMixedNash_of_isStrictlyDominatedByMixed h 0 0
    fairAlternatives split_dominated

end MathlibExtTest.GameTheory.StrictDominanceInNash
