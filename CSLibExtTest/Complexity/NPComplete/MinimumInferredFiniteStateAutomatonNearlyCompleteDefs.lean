/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumInferredFiniteStateAutomatonNearlyCompleteDefs

namespace MetaMathlibExt.Complexity.NPComplete.MinimumInferredFiniteStateAutomatonNearlyComplete

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MinimumInferredFiniteStateAutomaton

/-- The decision problem accepts an encoded instance exactly when the decided proposition holds. -/
private theorem dec_bitEncode (p q : ℕ) (i : MinimumInferredFiniteStateAutomatonInstance) :
    minimumInferredFiniteStateAutomatonNearlyCompleteDec p q (bitEncode i) = true ↔
      WellFormed p q i ∧ MinimumInferredFiniteStateAutomatonFeasible i := by
  simp [minimumInferredFiniteStateAutomatonNearlyCompleteDec, bitDecode_bitEncode]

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

/-- `|Σ^(n)|` counts the words of length at most `n`: `1 + 2 + 4 = 7` over two letters up to
length `2`. -/
example : stringsUpTo 2 2 = 7 := by decide

/-- One letter, accept `0`, reject the empty word, two states. -/
private abbrev yes : MinimumInferredFiniteStateAutomatonInstance := (1, [[0]], [[]], 2)

/-- The sample of `yes` is every word up to length `1`, so it is nearly complete for any `(p, q)`
with `q > 0`. -/
private theorem yes_nearly (p q : ℕ) (hq : 0 < q) : NearlyComplete p q yes :=
  ⟨1, by decide, by
    have : stringsUpTo 1 1 - ([[0], []] : List (List ℕ)).toFinset.card = 0 := by decide
    show (stringsUpTo 1 1 - ([[0], []] : List (List ℕ)).toFinset.card) ^ q ≤ _
    rw [this, zero_pow hq.ne']
    exact Nat.zero_le _⟩

/-- `twoState` accepts `0` and rejects the empty word. -/
private theorem yes_feasible : MinimumInferredFiniteStateAutomatonFeasible yes := by
  refine ⟨twoState 1, fun w hw => ?_, fun w hw => ?_⟩
  · simp only [List.mem_singleton] at hw
    rw [eq_singleton hw, twoState_accepts]
    simp
  · simp only [List.mem_singleton] at hw
    rw [eq_nil hw, twoState_accepts]
    simp

/-- The decision problem for `(p, q) = (1, 1)` accepts `yes`. -/
example : minimumInferredFiniteStateAutomatonNearlyCompleteDec 1 1 (bitEncode yes) = true :=
  (dec_bitEncode _ _ _).2 ⟨⟨by unfold MinimumInferredFiniteStateAutomaton.WellFormed; decide,
    yes_nearly 1 1 one_pos⟩, yes_feasible⟩

/-- The sample of `yes` with one state. -/
private abbrev oneState : MinimumInferredFiniteStateAutomatonInstance := (1, [[0]], [[]], 1)

/-- With one state the same sample is nearly complete but cannot be separated: rejected. -/
example : minimumInferredFiniteStateAutomatonNearlyCompleteDec 1 1 (bitEncode oneState) = false :=
  by
  have hf := one_state_infeasible [[0]] [[]] (by simp) (by simp)
  simp [minimumInferredFiniteStateAutomatonNearlyCompleteDec, bitDecode_bitEncode, hf]

/-- Over two letters there are at least three words of length at most `n ≥ 1`. -/
private theorem three_le (n : ℕ) (hn : 1 ≤ n) : 3 ≤ stringsUpTo 2 n := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold stringsUpTo
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_zero, zero_add, pow_one]
  omega

/-- The single word `0` over two letters, one state. -/
private abbrev sparse : MinimumInferredFiniteStateAutomatonInstance := (2, [[0]], [], 1)

/-- The single word `0` over two letters is far from complete for `(p, q) = (0, 1)`: at least two
of the words up to the needed length are missing, more than `|Σ^(n)|^0 = 1`. One state accepting
everything fits the sample, so the instance is feasible, but it is malformed. -/
example : MinimumInferredFiniteStateAutomatonFeasible sparse ∧
    minimumInferredFiniteStateAutomatonNearlyCompleteDec 0 1 (bitEncode sparse) = false := by
  have hn : ¬ NearlyComplete 0 1 sparse := by
    rintro ⟨n, hlen, hle⟩
    have h1 : 1 ≤ n := hlen [0] (by simp)
    have h3 : 3 ≤ stringsUpTo sparse.1 n := three_le n h1
    have hc : ([[0]] ++ [] : List (List ℕ)).toFinset.card = 1 := by decide
    rw [hc, pow_one, pow_zero] at hle
    omega
  refine ⟨⟨⟨fun _ _ => 0, 0, Set.univ⟩, fun _ _ => Set.mem_univ _, fun w hw => by simp at hw⟩, ?_⟩
  simp [minimumInferredFiniteStateAutomatonNearlyCompleteDec, bitDecode_bitEncode, WellFormed, hn]

/-- A lone continuation bit is a truncated instance encoding. -/
example (p q : ℕ) : minimumInferredFiniteStateAutomatonNearlyCompleteDec p q [true] = false := by
  have h : bitDecode (α := MinimumInferredFiniteStateAutomatonInstance) [true] = none := rfl
  simp [minimumInferredFiniteStateAutomatonNearlyCompleteDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumInferredFiniteStateAutomatonNearlyComplete
