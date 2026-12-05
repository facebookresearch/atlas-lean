/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.NA.MeanPayoff
meta import CSLibExt.Computability.Automata.NA.MeanPayoff
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Tests for mean-payoff automata -/

open scoped BigOperators

open MathlibExt.Analysis.FunctionalAnalysis.CesaroOperator (cesaroMean)

namespace Cslib.Automata.MeanPayoff

private theorem average_const (v : ℝ) (n : Nat) : cesaroMean (fun _ => v) n = v := by
  unfold cesaroMean
  apply (div_eq_iff (by positivity : ((n : ℝ) + 1) ≠ 0)).2
  simp [mul_comm]

private theorem eval_const (m : Mode) (v : ℝ) : m.eval (fun _ => v) = (v : EReal) := by
  cases m <;> simp [Mode.eval, average_const]

private def twoLetters : Automaton 0 2 where
  initial := 0
  weight _ a _ := some (if a = 0 then 1 else -3)
  total := fun _ _ => ⟨0, rfl⟩

private theorem twoLetters_deterministic : twoLetters.toNA.toLTS.Deterministic := by
  constructor
  intro _ _ s t _ _
  apply Fin.ext
  exact (Nat.lt_one_iff.mp s.isLt).trans (Nat.lt_one_iff.mp t.isLt).symm

private def constantWord (a : Fin 2) : Nat → Fin 2 := fun _ => a

private def constantRun (a : Fin 2) : twoLetters.Run (constantWord a) :=
  ⟨fun _ => 0, ⟨rfl, fun _ => rfl⟩⟩

private theorem high (m : Mode) : twoLetters.language m (constantWord 0) = 1 := by
  change (twoLetters.score m (constantWord 0)).toReal = 1
  rw [twoLetters.score_deterministic twoLetters_deterministic m _ (constantRun 0)]
  have hc : (constantRun 0).weights = fun _ => (1 : ℝ) := by
    funext n
    simp [Automaton.Run.weights, twoLetters, constantRun, constantWord]
  rw [hc, eval_const]
  rfl

private theorem low (m : Mode) : twoLetters.language m (constantWord 1) = -3 := by
  change (twoLetters.score m (constantWord 1)).toReal = -3
  rw [twoLetters.score_deterministic twoLetters_deterministic m _ (constantRun 1)]
  have hc : (constantRun 1).weights = fun _ => (-3 : ℝ) := by
    funext n
    norm_num [Automaton.Run.weights, twoLetters, constantRun, constantWord]
  rw [hc, eval_const]
  rfl

-- The threshold includes equality, and is existential rather than universal.
example (m : Mode) : (twoLetters.language m).ThresholdNonemptyAtLeast 1 := by
  exact ⟨constantWord 0, by simp [high]⟩

example (m : Mode) : ¬ (twoLetters.language m).UniversalAt 1 := by
  intro h
  have hx := h (constantWord 1)
  rw [low m] at hx
  norm_num at hx

example (m : Mode) : ¬ (twoLetters.language m ≤ (fun _ => 0)) := by
  intro h
  have hx := h (constantWord 0)
  rw [high m] at hx
  norm_num at hx

private def chooseTarget : Automaton 1 1 where
  initial := 0
  weight _ _ t := some (if t = 0 then 2 else -4)
  total := fun _ _ => ⟨0, rfl⟩

private def w : Nat → Fin 1 := fun _ => 0
private def stay : chooseTarget.Run w := ⟨fun _ => 0, ⟨rfl, fun _ => rfl⟩⟩
private def leave : chooseTarget.Run w := ⟨fun n => if n = 0 then 0 else 1,
  ⟨rfl, fun _ => rfl⟩⟩

example : ¬ chooseTarget.toNA.toLTS.Deterministic := by
  intro h
  exact (by decide : (0 : Fin 2) ≠ 1) (h.deterministic 0 0 0 1 rfl rfl)

example (m : Mode) : m.eval leave.weights = ((-4 : ℝ) : EReal) := by
  have h : leave.weights = fun _ => (-4 : ℝ) := by
    funext i
    norm_num [Automaton.Run.weights, chooseTarget, leave, w]
  rw [h, eval_const]

-- A lower-valued run exists, so taking an infimum would lose this bound.
example (m : Mode) : ((2 : ℝ) : EReal) ≤ chooseTarget.score m w := by
  have h : stay.weights = fun _ => (2 : ℝ) := by
    funext i
    norm_num [Automaton.Run.weights, chooseTarget, stay, w]
  have hp : m.eval stay.weights = ((2 : ℝ) : EReal) := by rw [h, eval_const]
  rw [← hp]
  exact le_iSup (fun r : chooseTarget.Run w => m.eval r.weights) stay

#guard encodeWeight none == [false]
#guard encodeWeight (some (-2 / 3)) ==
  ([true, true] ++ [true, false, true, true, false] ++ [true, true, true, true, false])

-- Telescoping weights make the nonempty averages alternate between 1 and -1.
private noncomputable def alternating (n : Nat) : ℝ := if n % 2 = 0 then 1 else -1
private noncomputable def totals (n : Nat) : ℝ := (n : ℝ) * alternating (n - 1)
private noncomputable def differences (n : Nat) : ℝ := totals (n + 1) - totals n

private theorem sum_differences (n : Nat) :
    (∑ i ∈ Finset.range n, differences i) = totals n := by
  induction n with
  | zero => simp [totals]
  | succ n ih => rw [Finset.sum_range_succ, ih, differences, add_sub_cancel]

private theorem average_differences (n : Nat) :
    cesaroMean differences n = alternating n := by
  unfold cesaroMean
  rw [sum_differences]
  apply (div_eq_iff (by positivity : ((n : ℝ) + 1) ≠ 0)).2
  simp [totals, mul_comm]

example : Mode.limInfAvg.eval differences = ((-1 : ℝ) : EReal) := by
  simp only [Mode.eval, average_differences]
  apply le_antisymm
  · apply Filter.liminf_le_of_frequently_le'
    refine Filter.frequently_atTop.2 fun b => ⟨2 * b + 1, by omega, ?_⟩
    simp [alternating]
  · refine Filter.le_liminf_of_le (h := Filter.Eventually.of_forall fun i => ?_)
    simp only [alternating, EReal.coe_le_coe_iff]
    split <;> norm_num

example : Mode.limSupAvg.eval differences = ((1 : ℝ) : EReal) := by
  simp only [Mode.eval, average_differences]
  apply le_antisymm
  · refine Filter.limsup_le_of_le (h := Filter.Eventually.of_forall fun i => ?_)
    simp only [alternating, EReal.coe_le_coe_iff]
    split <;> norm_num
  · apply Filter.le_limsup_of_frequently_le'
    refine Filter.frequently_atTop.2 fun b => ⟨2 * b, by omega, ?_⟩
    simp [alternating, show (2 * b) % 2 = 0 by omega]

-- Nonemptiness asks for a value at or above the threshold, not below it.
private def oneLetter : Automaton 0 1 where
  initial := 0
  weight _ _ _ := some 1
  total := fun _ _ => ⟨0, rfl⟩

private theorem oneLetter_deterministic : oneLetter.toNA.toLTS.Deterministic := by
  constructor
  intro _ _ s t _ _
  apply Fin.ext
  exact (Nat.lt_one_iff.mp s.isLt).trans (Nat.lt_one_iff.mp t.isLt).symm

private def oneRun (v : Nat → Fin 1) : oneLetter.Run v := ⟨fun _ => 0, ⟨rfl, fun _ => rfl⟩⟩

private theorem oneLetter_value (m : Mode) (v : Nat → Fin 1) : oneLetter.language m v = 1 := by
  change (oneLetter.score m v).toReal = 1
  rw [oneLetter.score_deterministic oneLetter_deterministic m _ (oneRun v)]
  have hc : (oneRun v).weights = fun _ => (1 : ℝ) := by
    funext n
    simp [Automaton.Run.weights, oneLetter, oneRun]
  rw [hc, eval_const]
  rfl

example (m : Mode) : ¬ (oneLetter.language m).ThresholdNonemptyAtLeast 2 := by
  rintro ⟨v, h⟩
  rw [oneLetter_value] at h
  norm_num at h

-- Weight `i` belongs to the edge from state `i` to state `i + 1`, read with letter `i`.
private def edgeWeights : Automaton 1 1 where
  initial := 0
  weight s _ t := some (10 * (s.val : ℚ) + t.val)
  total := fun _ _ => ⟨0, rfl⟩

private def edgeRun : edgeWeights.Run (fun _ => 0) :=
  ⟨fun n => if n = 0 then 0 else 1, ⟨rfl, fun _ => rfl⟩⟩

example : edgeRun.weights 0 = 1 ∧ edgeRun.weights 1 = 11 := by
  norm_num [Automaton.Run.weights, edgeWeights, edgeRun]

private def zeroThenOne : Nat → Fin 2 := fun n => if n = 0 then 0 else 1

private def zeroThenOneRun : twoLetters.Run zeroThenOne := ⟨fun _ => 0, ⟨rfl, fun _ => rfl⟩⟩

example : zeroThenOneRun.weights 0 = 1 ∧ zeroThenOneRun.weights 1 = -3 := by
  norm_num [Automaton.Run.weights, twoLetters, zeroThenOneRun, zeroThenOne]

-- The table lists the state count, letter count and initial state, then every entry
-- with the source state outermost and the target state innermost.
private def table : Automaton 1 1 where
  initial := 0
  weight s _ t := if s = t then none else some (if s = 0 then 1 else -1)
  total := fun s _ => ⟨s + 1, by fin_cases s <;> rfl⟩

#guard table.encode ==
  ([true, false, true, true, false] ++ [true, true, false] ++ [false] ++
    [false] ++ ([true, false] ++ [true, true, false] ++ [true, true, false]) ++
    ([true, true] ++ [true, true, false] ++ [true, true, false]) ++ [false])

-- Signed sum would be zero and maximum absolute weight would be one.
example : table.weightBound = 2 := by
  simp only [Automaton.weightBound, Fintype.sum_prod_type, Nat.reduceAdd,
    Fin.sum_univ_one, Fin.sum_univ_two]
  norm_num [table]

end Cslib.Automata.MeanPayoff
