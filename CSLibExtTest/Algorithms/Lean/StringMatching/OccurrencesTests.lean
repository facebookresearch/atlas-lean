/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.StringMatching.Occurrences
public meta import CSLibExt.Algorithms.Lean.StringMatching.Occurrences

/-!
# Tests for the occurrence specification

Kernel-checked examples of the specification (overlapping occurrences of `aa` in `aaaa`, the
empty pattern, a pattern longer than the text, an absent pattern and a single interior
occurrence), one adapter test per matcher on `aa` in `aaaa`, and `#guard` runs of each matcher's
own code on the same input. The symbol `a` is `0`.
-/

set_option autoImplicit false

universe u

open Cslib.Algorithms.Lean.StringMatching
open Cslib.Algorithms.Lean.TimeM

/-! ## The specification -/

example : occurrences ([0, 0] : List Nat) [0, 0, 0, 0] = [0, 1, 2] := by decide

example : occurrences ([] : List Nat) [0, 1] = [0, 1, 2] := by decide

example : occurrences ([] : List Nat) [] = [0] := by decide

example : occurrences ([0, 0, 0] : List Nat) [0, 0] = [] := by decide

example : occurrences ([1] : List Nat) [0, 0, 0] = [] := by decide

example : occurrences ([0, 1] : List Nat) [1, 0, 1, 1] = [1] := by decide

example : occurrences ([0, 1, 0] : List Nat) [0, 1, 0, 1, 0] = [0, 2] := by decide

example : occurrences ([0, 1, 0] : List Nat) [0, 1, 1, 0, 0, 0, 1, 0] = [5] := by decide

example : occurrences ([0, 1, 2, 3] : List Nat) [0, 1, 2, 4, 0, 1, 2, 3] = [4] := by decide

example : (occurrences ([0, 0] : List Nat) [1, 0, 0, 0]).head? = some 1 := by decide

example : 4 ∉ occurrences ([] : List Nat) [0, 0, 0] := by decide

example {α : Type u} [DecidableEq α] (pattern text : List α) (offset : Nat) :
    offset ∈ occurrences pattern text ↔ MatchAt pattern text offset :=
  mem_occurrences_iff pattern text offset

example {α : Type u} [DecidableEq α] (pattern text : List α) (offset : Nat) :
    offset ∈ occurrences pattern text ↔
      offset + pattern.length ≤ text.length ∧
        (text.drop offset).take pattern.length = pattern :=
  mem_occurrences_iff_take_drop pattern text offset

example {α : Type u} [DecidableEq α] (pattern text : List α) :
    (occurrences pattern text).Pairwise (· < ·) := occurrences_pairwise_lt pattern text

example {α : Type u} [DecidableEq α] (text : List α) :
    occurrences [] text = List.range (text.length + 1) := occurrences_nil text

example {α : Type u} [DecidableEq α] (pattern text : List α) (offset : Nat) :
    (occurrences pattern text).head? = some offset ↔
      MatchAt pattern text offset ∧ ∀ earlier < offset, ¬MatchAt pattern text earlier :=
  head?_occurrences_eq_some_iff pattern text offset

example : occurrences ([0, 0, 1] : List Nat) [0, 1] = [] :=
  occurrences_eq_nil_of_length_lt _ _ (by decide)

/-! ## One adapter test per matcher: `aa` in `aaaa` -/

example : (kmpSearch ([0, 0] : List Nat) [0, 0, 0, 0]).ret = some 0 := by
  rw [kmpSearch_ret_eq_head?_occurrences]
  decide

example : (kmpSearch ([0, 0] : List Nat) [0, 0, 0, 0]).time ≤ 12 :=
  (kmpSearch_ret_eq_head?_occurrences_and_time_le _ _).2

example : (kmpSearch ([1] : List Nat) [0, 0, 0, 0]).ret = none := by
  rw [kmpSearch_ret_eq_head?_occurrences]
  decide

example : (naiveMatches ([0, 0] : List Nat) [0, 0, 0, 0]).ret = [0, 1, 2] := by
  rw [naiveMatches_ret_eq_occurrences]
  decide

example : (finiteAutomatonMatches ([0, 0] : List (Fin 2)) [0, 0, 0, 0]).ret = [0, 1, 2] := by
  rw [finiteAutomatonMatches_ret_eq_occurrences]
  decide

example : (rabinKarpMatches 10 13 ([0, 0] : List Nat) [0, 0, 0, 0] (by decide)).ret =
    [0, 1, 2] := by
  rw [rabinKarpMatches_ret_eq_occurrences]
  decide

example : (boyerMooreMatches ([0, 0] : List (Fin 2)) [0, 0, 0, 0]).ret = [0, 1, 2] := by
  rw [boyerMooreMatches_ret_eq_occurrences]
  decide

/-- The Z-array of `[0, 0] ++ [0, 0, 0, 0]` is `6, 5, 4, 3, 2, 1`, so among the offsets `k < 4`
the ones with `2 ≤ Z[2 + k]` are exactly `0`, `1` and `2`. -/
example (k : Nat) (hk : k < 4) : MatchAt ([0, 0] : List Nat) [0, 0, 0, 0] k ↔ k ≤ 2 := by
  rw [matchAt_iff_length_le_computeZ _ _ _ hk]
  have hv : (([0, 0] ++ [0, 0, 0, 0] : List Nat).toArray.toVector.cast (by simp) :
      Vector Nat (List.length [0, 0] + List.length [0, 0, 0, 0])) = Vector.replicate 6 0 := by
    decide
  rw [hv]
  change 2 ≤ (computeZ (Vector.replicate 6 0)).ret[2 + k]'(by omega) ↔ k ≤ 2
  rw [computeZ_replicate, Vector.getElem_ofFn]
  dsimp only
  omega

/-! ## Runs of the matchers' own code on `aa` in `aaaa` -/

#guard occurrences ([0, 0] : List Nat) [0, 0, 0, 0] == [0, 1, 2]

#guard (kmpSearch ([0, 0] : List Nat) [0, 0, 0, 0]).ret == some 0

#guard (naiveMatches ([0, 0] : List Nat) [0, 0, 0, 0]).ret == [0, 1, 2]

#guard (finiteAutomatonMatches ([0, 0] : List (Fin 2)) [0, 0, 0, 0]).ret == [0, 1, 2]

#guard (rabinKarpMatches 10 13 ([0, 0] : List Nat) [0, 0, 0, 0] (by decide)).ret == [0, 1, 2]

#guard (boyerMooreMatches ([0, 0] : List (Fin 2)) [0, 0, 0, 0]).ret == [0, 1, 2]

#guard (computeZ (#v[0, 0, 0, 0, 0, 0] : Vector Nat 6)).ret.toList == [6, 5, 4, 3, 2, 1]
