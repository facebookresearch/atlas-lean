/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumInferredFiniteStateAutomatonDefs

namespace MetaMathlibExt.Complexity.NPComplete.MinimumInferredFiniteStateAutomaton

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MinimumInferredFiniteStateAutomatonInstance) :
    minimumInferredFiniteStateAutomatonDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumInferredFiniteStateAutomatonFeasible i := by
  simp [minimumInferredFiniteStateAutomatonDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := MinimumInferredFiniteStateAutomatonInstance

/-- The automaton with states `0`, `1` that moves to `1` on every letter and accepts in `1`. -/
private def twoState (m : ℕ) : DFA (Fin m) (Fin 2) where
  step _ _ := 1
  start := 0
  accept := {1}

/-- From any state, a nonempty word leads `twoState` to state `1`. -/
private theorem twoState_evalFrom (m : ℕ) (s : Fin 2) (w : List (Fin m)) (hw : w ≠ []) :
    (twoState m).evalFrom s w = 1 := by
  induction w generalizing s with
  | nil => exact absurd rfl hw
  | cons a w ih =>
    rw [DFA.evalFrom_cons]
    by_cases hw' : w = []
    · subst hw'
      rfl
    · exact ih _ hw'

/-- `twoState` accepts exactly the nonempty words. -/
private theorem twoState_accepts (m : ℕ) (w : List (Fin m)) :
    w ∈ (twoState m).accepts ↔ w ≠ [] := by
  rw [DFA.mem_accepts]
  by_cases hw : w = []
  · subst hw
    simp [DFA.eval, twoState]
  · simp only [DFA.eval, twoState_evalFrom m _ w hw, ne_eq, hw, not_false_eq_true, iff_true]
    rfl

/-- A word of `Fin 1` letters spelling `[0]` is `[0]`. -/
private theorem eq_singleton {w : List (Fin 1)} (h : w.map Fin.val = [0]) : w = [0] := by
  cases w with
  | nil => simp at h
  | cons a w =>
    cases w with
    | nil => rw [Subsingleton.elim a 0]
    | cons b w => simp at h

/-- A word spelling the empty string is empty. -/
private theorem eq_nil {m : ℕ} {w : List (Fin m)} (h : w.map Fin.val = []) : w = [] :=
  List.map_eq_nil_iff.1 h

/-- With one state an automaton ends in the same state on `[]` and `[0]`, so it cannot accept one
and reject the other. -/
private theorem one_state_infeasible (S T : List (List ℕ)) (hS : [0] ∈ S) (hT : [] ∈ T) :
    ¬ MinimumInferredFiniteStateAutomatonFeasible (1, S, T, 1) := by
  rintro ⟨A, hacc, hrej⟩
  have h1 := hacc [0] (by simpa using hS)
  have h2 := hrej [] (by simpa using hT)
  rw [DFA.mem_accepts] at h1 h2
  exact h2 (Subsingleton.elim (A.eval []) (A.eval [0]) ▸ h1)

/-- No automaton both accepts and rejects the empty word. -/
private theorem same_infeasible (m K : ℕ) :
    ¬ MinimumInferredFiniteStateAutomatonFeasible (m, [[]], [[]], K) := by
  rintro ⟨A, hacc, hrej⟩
  exact hrej [] (by simp) (hacc [] (by simp))

/-- One letter, accept `0`, reject the empty word, two states. -/
private abbrev yes : MinimumInferredFiniteStateAutomatonInstance := (1, [[0]], [[]], 2)

/-- `twoState` accepts `0` and rejects the empty word. -/
private theorem yes_feasible : MinimumInferredFiniteStateAutomatonFeasible yes := by
  refine ⟨twoState 1, fun w hw => ?_, fun w hw => ?_⟩
  · simp only [List.mem_singleton] at hw
    rw [eq_singleton hw, twoState_accepts]
    simp
  · simp only [List.mem_singleton] at hw
    rw [eq_nil hw, twoState_accepts]
    simp

/-- The decision problem accepts `yes`. -/
example : minimumInferredFiniteStateAutomatonDec (bitEncode yes) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, yes_feasible⟩

/-- One state cannot tell `0` from the empty word: the same sample with `K = 1` is rejected. -/
example : WellFormed ((1, [[0]], [[]], 1) : Inst) ∧
    minimumInferredFiniteStateAutomatonDec (bitEncode ((1, [[0]], [[]], 1) : Inst)) = false := by
  have hf := one_state_infeasible [[0]] [[]] (by simp) (by simp)
  exact ⟨by unfold WellFormed; decide,
    by simp [minimumInferredFiniteStateAutomatonDec, bitDecode_bitEncode, hf]⟩

/-- A word in both `S` and `T` is rejected, however many states are allowed. -/
example : minimumInferredFiniteStateAutomatonDec (bitEncode ((1, [[]], [[]], 5) : Inst)) = false :=
  by
  simp [minimumInferredFiniteStateAutomatonDec, bitDecode_bitEncode, same_infeasible]

/-- A letter outside the alphabet is malformed; no word of `Fin 1` letters spells `[1]`, so the
sample constrains nothing and the instance is feasible. -/
example : MinimumInferredFiniteStateAutomatonFeasible ((1, [[1]], [], 1) : Inst) ∧
    minimumInferredFiniteStateAutomatonDec (bitEncode ((1, [[1]], [], 1) : Inst)) = false := by
  have hw : ¬ WellFormed ((1, [[1]], [], 1) : Inst) := by unfold WellFormed; decide
  refine ⟨⟨⟨fun _ _ => 0, 0, Set.univ⟩, fun w hw => ?_, fun w hw => by simp at hw⟩,
    by simp [minimumInferredFiniteStateAutomatonDec, bitDecode_bitEncode, hw]⟩
  simp only [List.mem_singleton] at hw
  cases w with
  | nil => simp at hw
  | cons a w =>
    simp only [List.map_cons, List.cons.injEq] at hw
    exact absurd a.2 (by omega)

/-- The state count `0` is malformed. -/
example : ¬ WellFormed ((1, [], [], 0) : Inst) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumInferredFiniteStateAutomatonDec [true] = false := by
  have h : bitDecode (α := MinimumInferredFiniteStateAutomatonInstance) [true] = none := rfl
  simp [minimumInferredFiniteStateAutomatonDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumInferredFiniteStateAutomaton
