/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Motifs.AhoCorasick

/-!
# Aho–Corasick automaton tests

Letters are natural numbers. The checks cover the example of Lladser, Betterton and Knight that
needs all states ending with a keyword (`W = {a, bac}`, `x = ba`), the example of Aho and
Corasick (`he`, `she`, `his`, `hers` over `ushers`), overlapping occurrences counted at
consecutive positions (`aa` in `aaaa`), the empty keyword, which the count excludes, the number of
states, the longest-prefix-suffix rule after a mismatch, and the main theorem.
-/

@[expose] public section

set_option autoImplicit false

universe u

open Cslib.Algorithms.Lean.StringMatching
open Cslib.Bioinformatics.Motifs.AhoCorasick

/-! ### `W = {a, bac}` and `x = ba`, with `a = 0`, `b = 1`, `c = 2` -/

/-- `a`, `bac`. -/
private abbrev W₁ : List (List ℕ) := [[0], [1, 0, 2]]

/-- Five states: `ε`, `a`, `b`, `ba`, `bac`. -/
example : Fintype.card (State W₁) = 5 := by decide

/-- After `b` the automaton is in the state `b`, and after `ba` in the state `ba`. -/
example : ((automaton W₁).eval [1]).1 = [1] := by decide

example : ((automaton W₁).eval [1, 0]).1 = [1, 0] := by decide

/-- The state `ba` is no keyword, so `ba` is not accepted, although it ends with the keyword `a`. -/
example : (automaton W₁).eval [1, 0] ∉ (automaton W₁).accept := by
  change ((automaton W₁).eval [1, 0]).1 ∉ W₁
  decide

/-- Along `ba` the automaton never visits the keyword `a`. -/
example : ∀ i ∈ Finset.Icc 1 2, ((automaton W₁).eval ([1, 0].take i)).1 ≠ [0] := by decide

/-- `a` occurs once in `ba`, at offset `1`, and the state ends with `a` exactly at position `2`. -/
example : occurrences [0] [1, 0] = [1] := by decide

example :
    ((Finset.Icc 1 2).filter fun i => [0] <:+ ((automaton W₁).eval ([1, 0].take i)).1) = {2} := by
  decide

/-- The count of the main theorem for `a` in `ba`. -/
example : (occurrences [0] [1, 0]).length =
    ((Finset.Icc 1 2).filter fun i => [0] <:+ ((automaton W₁).eval ([1, 0].take i)).1).card :=
  ((automaton_counts_keyword_occurrences W₁).2.2 [0] (by decide) (by decide) [1, 0]).2

/-! ### `he`, `she`, `his`, `hers` over `ushers`

The letters are encoded as `h = 1`, `e = 2`, `s = 3`, `i = 4`, `r = 5`, `u = 6`. -/

/-- `he`, `she`, `his`, `hers`. -/
private abbrev W₂ : List (List ℕ) := [[1, 2], [3, 1, 2], [1, 4, 3], [1, 2, 5, 3]]

/-- `ushers`. -/
private abbrev x₂ : List ℕ := [6, 3, 1, 2, 5, 3]

/-- Ten states: `ε`, `h`, `he`, `her`, `hers`, `hi`, `his`, `s`, `sh`, `she`. -/
example : Fintype.card (State W₂) = 10 := by decide

/-- The states after `u`, `us`, `ush`, `ushe`, `usher` and `ushers`: `ε`, `s`, `sh`, `she`, `her`
and `hers`. -/
example : (List.range 6).map (fun j => ((automaton W₂).eval (x₂.take (j + 1))).1) =
    [[], [3], [3, 1], [3, 1, 2], [1, 2, 5], [1, 2, 5, 3]] := by
  decide

/-- The longest-prefix-suffix rule after a mismatch: `sher` is no state, and from `she` on `r` the
automaton moves to `her`, the longest state that is a suffix of `sher`. -/
example : (automaton W₂).step ⟨[3, 1, 2], by decide⟩ 5 = ⟨[1, 2, 5], by decide⟩ := by decide

/-- `he` ends at position `4`, where the state is `she`, not the keyword `he`; it occurs once. -/
example :
    ((Finset.Icc 1 6).filter fun i => [1, 2] <:+ ((automaton W₂).eval (x₂.take i)).1) = {4} := by
  decide

example : (occurrences [1, 2] x₂).length = 1 := by decide

/-- `she` and `hers` occur once each, `his` never. -/
example : (occurrences [3, 1, 2] x₂).length = 1 ∧ (occurrences [1, 2, 5, 3] x₂).length = 1 ∧
    (occurrences [1, 4, 3] x₂).length = 0 := by
  decide

example :
    ((Finset.Icc 1 6).filter fun i => [1, 4, 3] <:+ ((automaton W₂).eval (x₂.take i)).1) = ∅ := by
  decide

/-! ### Overlapping occurrences: `aa` in `aaaa`, with `a = 0` -/

/-- `aa` occurs at the offsets `0`, `1` and `2`, and the state ends with `aa` at the three
consecutive positions `2`, `3` and `4`, each of which counts. -/
example : occurrences [0, 0] [0, 0, 0, 0] = [0, 1, 2] := by decide

example : ((Finset.Icc 1 4).filter fun i =>
    [0, 0] <:+ ((automaton [[0, 0]]).eval ([0, 0, 0, 0].take i)).1) = {2, 3, 4} := by
  decide

/-! ### The empty keyword -/

/-- The empty keyword occurs at the three offsets `0`, `1` and `2` of a text of length `2`, but
only the positions `1` and `2` are counted, so the count needs a nonempty keyword. -/
example : (occurrences ([] : List ℕ) [0, 1]).length = 3 := by decide

example : ((Finset.Icc 1 2).filter fun i =>
    ([] : List ℕ) <:+ ((automaton [[], [0]]).eval ([0, 1].take i)).1).card = 2 := by
  decide

/-! ### API -/

example {α : Type u} [DecidableEq α] (W : List (List α)) (u v : State W) (a : α) :
    (automaton W).step u a = v ↔
      v.1 <:+ u.1 ++ [a] ∧ ∀ v' : State W, v'.1 <:+ u.1 ++ [a] → v'.1.length ≤ v.1.length :=
  (automaton_counts_keyword_occurrences W).1 u a v

example {α : Type u} [DecidableEq α] (W : List (List α)) (x : List α) (u : State W) :
    (automaton W).eval x = u ↔ u.1 <:+ x ∧ ∀ v : State W, v.1 <:+ x → v.1.length ≤ u.1.length :=
  (automaton_counts_keyword_occurrences W).2.1 x u

example {α : Type u} [DecidableEq α] (W : List (List α)) (x : List α) :
    ((automaton W).eval x).1 = Cslib.Algorithms.Lean.StringMatching.AhoCorasick.stateSpec W x :=
  val_eval W x

example {α : Type u} [DecidableEq α] {W : List (List α)} {w : List α} (hw : w ∈ W) (hne : w ≠ [])
    (x : List α) {i : ℕ} (hi : 1 ≤ i) (hix : i ≤ x.length) :
    w <:+ x.take i ↔ w <:+ ((automaton W).eval (x.take i)).1 :=
  ((automaton_counts_keyword_occurrences W).2.2 w hw hne x).1 i hi hix

example {α : Type u} [DecidableEq α] {W : List (List α)} {w : List α} (hw : w ∈ W) (hne : w ≠ [])
    (x : List α) :
    (occurrences w x).length =
      ((Finset.Icc 1 x.length).filter fun i => w <:+ ((automaton W).eval (x.take i)).1).card :=
  ((automaton_counts_keyword_occurrences W).2.2 w hw hne x).2
