/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Filtering.DominatedIntervalFilter
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests for plane-sweep filtering of dominated weighted intervals

The main example is the one on the roadmap page: `[1, 9]` with score `1`, and `[0, 3]` and
`[7, 10]` with score `2`. Every segment is good, although the first one is not a top segment at
any of the input endpoints `0, 1, 3, 7, 9, 10`. The other examples have a dominated segment,
two identical segments of equal score, and a segment covered twice by higher scores.
-/

@[expose] public section

namespace MathlibExtTest.Algorithms.DominatedIntervalFilter

open MathlibExt.Algorithms.DominatedIntervalFilter

def pageExample : Fin 3 → Segment ℕ :=
  ![⟨1, 9, 1, by decide⟩, ⟨0, 3, 2, by decide⟩, ⟨7, 10, 2, by decide⟩]

def dominated : Fin 3 → Segment ℕ :=
  ![⟨0, 5, 1, by decide⟩, ⟨0, 2, 3, by decide⟩, ⟨3, 5, 2, by decide⟩]

def partlyCovered : Fin 2 → Segment ℕ :=
  ![⟨0, 5, 1, by decide⟩, ⟨0, 2, 3, by decide⟩]

def twins : Fin 2 → Segment ℕ :=
  ![⟨0, 4, 2, by decide⟩, ⟨0, 4, 2, by decide⟩]

def doublyCovered : Fin 4 → Segment ℕ :=
  ![⟨0, 3, 1, by decide⟩, ⟨0, 3, 2, by decide⟩, ⟨0, 3, 3, by decide⟩, ⟨2, 3, 4, by decide⟩]

/-! ### Coverage, redundancy and good segments -/

/-- `Segment.Covers` includes both endpoints and nothing outside them. -/
example : (pageExample 1).Covers 0 ∧ (pageExample 1).Covers 3 ∧ ¬ (pageExample 1).Covers 4 ∧
    ¬ (pageExample 1).Covers (-1) := by
  decide

/-- A segment covered at `0, 1, 2` by score `3` and at `3, 4, 5` by score `2` is redundant; the
two covering segments are not. -/
example : IsRedundant dominated 0 ∧ ¬ IsRedundant dominated 1 ∧ ¬ IsRedundant dominated 2 := by
  decide

/-- A segment with an uncovered position is not redundant. -/
example : ¬ IsRedundant partlyCovered 0 ∧ ¬ IsRedundant partlyCovered 1 := by decide

/-- Equal scores do not dominate: both identical segments are good. -/
example : ¬ IsRedundant twins 0 ∧ ¬ IsRedundant twins 1 := by decide

/-- On the page example the first segment is good, being the only one covering `4, 5, 6`. -/
example : ¬ IsRedundant pageExample 0 := by decide

/-- `goodSet` on the three test families. -/
example : goodSet pageExample = Finset.univ := by decide

example : goodSet dominated = {1, 2} := by decide

example : goodSet twins = Finset.univ := by decide

/-! ### Events, active sets and top segments -/

/-- The start events `1, 0, 7` and end events `10, 4, 11` of the page example. -/
example : eventCoords pageExample = {0, 1, 4, 7, 10, 11} := by decide

/-- `eventPoint` enumerates the event coordinates from the smallest one. -/
example : eventPoint pageExample ⟨0, by decide⟩ = 0 := by
  simp only [eventPoint]
  rw [Finset.orderEmbOfFin_zero]
  decide

example : eventPoint pageExample ⟨(eventCoords pageExample).card - 1, by decide⟩ = 11 := by
  simp only [eventPoint]
  rw [Finset.orderEmbOfFin_last rfl (by decide : 0 < (eventCoords pageExample).card)]
  decide

/-- The active set changes at `4`, the end event of `[0, 3]`, and is empty at the last event. -/
example : active pageExample 3 = {0, 1} ∧ active pageExample 4 = {0} ∧
    active pageExample 11 = ∅ := by
  decide

/-- `IsTopAt`: the first segment of the page example is a top segment at `5` but not at `3`,
where `[0, 3]` has a larger score; `[0, 3]` is a top segment at `3`. -/
example : IsTopAt pageExample 5 0 ∧ ¬ IsTopAt pageExample 3 0 ∧ IsTopAt pageExample 3 1 := by
  decide

/-- Testing only at the input endpoints is not enough: the first segment is a top segment at
none of `0, 1, 3, 7, 9, 10`, yet it is good. -/
example : (∀ x ∈ ({0, 1, 3, 7, 9, 10} : Finset ℤ), ¬ IsTopAt pageExample x 0) ∧
    ¬ IsRedundant pageExample 0 := by
  decide

/-- `IsCoveredByHigher`: the first segment of `doublyCovered` has two higher-scoring segments at
each of its positions, but not three at `0`. -/
example : IsCoveredByHigher 2 doublyCovered 0 ∧ ¬ IsCoveredByHigher 3 doublyCovered 0 := by
  decide

/-- `IsCoveredByHigher 1` agrees with redundancy on the dominated family. -/
example : IsCoveredByHigher 1 dominated 0 ∧ ¬ IsCoveredByHigher 1 dominated 2 := by decide

/-! ### The sweep-line order -/

/-- `Precedes` compares scores first and then starts. -/
example : Precedes pageExample 0 1 ∧ Precedes pageExample 1 2 ∧ ¬ Precedes pageExample 2 1 := by
  unfold Precedes
  decide

/-- Identical segments are not ordered by `Precedes`; `key` orders them by index. -/
example : ¬ Precedes twins 0 1 ∧ ¬ Precedes twins 1 0 ∧ key twins 0 < key twins 1 := by
  unfold Precedes
  decide

/-- `key` orders by score first: the first segment starts later than `[0, 3]` but scores less;
among the score-`2` segments the later start is larger. -/
example : key pageExample 0 < key pageExample 1 ∧ key pageExample 1 < key pageExample 2 := by
  decide

/-- `maxByKey` picks the later start among equal maximum scores. -/
example : maxByKey pageExample Finset.univ ⟨0, by decide⟩ = 2 ∧
    maxByKey pageExample {0, 1} ⟨0, by decide⟩ = 1 := by
  decide

/-- `byKeyDesc` lists by decreasing key and stops when its fuel runs out. -/
example : byKeyDesc pageExample 3 Finset.univ = [2, 1, 0] ∧
    byKeyDesc pageExample 1 Finset.univ = [2] := by
  decide

/-- `sortAsc` lists by increasing value and stops when its fuel runs out. -/
example : sortAsc 6 {11, 0, 7, 1, 10, 4} = [0, 1, 4, 7, 10, 11] ∧
    sortAsc 2 {11, 0, 7, 1, 10, 4} = [0, 1] := by
  decide

/-! ### The marking walk and the sweep -/

/-- The walk marks the two score-`2` segments and stops at the score-`1` one, after three
visits. -/
example : markWalk pageExample 2 [2, 1, 0] ∅ = ({1, 2}, 3) := by decide

/-- The walk stops at the first already-marked segment, after two visits. -/
example : markWalk pageExample 2 [2, 1, 0] {1} = ({1, 2}, 2) := by decide

/-- On the empty list the walk visits nothing. -/
example : markWalk pageExample 2 [] {1} = ({1}, 0) := by decide

/-- One step at coordinate `0` inserts `[0, 3]` and, when walking, marks it. -/
example :
    (sweepStep pageExample 0 true ⟨∅, ∅, 0, 0, 0⟩).tree = {1} ∧
    (sweepStep pageExample 0 true ⟨∅, ∅, 0, 0, 0⟩).marked = {1} ∧
    (sweepStep pageExample 0 true ⟨∅, ∅, 0, 0, 0⟩).inserts = 1 ∧
    (sweepStep pageExample 0 true ⟨∅, ∅, 0, 0, 0⟩).deletes = 0 ∧
    (sweepStep pageExample 0 true ⟨∅, ∅, 0, 0, 0⟩).visits = 1 := by
  decide

/-- Without walking, a step only updates the tree and the two update counters. -/
example :
    (sweepStep pageExample 0 false ⟨∅, ∅, 0, 0, 0⟩).marked = ∅ ∧
    (sweepStep pageExample 0 false ⟨∅, ∅, 0, 0, 0⟩).visits = 0 := by
  decide

/-- A step at `4` deletes `[0, 3]`, whose end event is `4`. -/
example :
    (sweepStep pageExample 4 true ⟨{0, 1}, {1}, 2, 0, 2⟩).tree = {0} ∧
    (sweepStep pageExample 4 true ⟨{0, 1}, {1}, 2, 0, 2⟩).marked = {0, 1} ∧
    (sweepStep pageExample 4 true ⟨{0, 1}, {1}, 2, 0, 2⟩).deletes = 1 := by
  decide

/-- `sweepRun` walks at every coordinate but the last. -/
example :
    (sweepRun pageExample [0, 1] ⟨∅, ∅, 0, 0, 0⟩).tree = {0, 1} ∧
    (sweepRun pageExample [0, 1] ⟨∅, ∅, 0, 0, 0⟩).marked = {1} ∧
    (sweepRun pageExample [0, 1] ⟨∅, ∅, 0, 0, 0⟩).visits = 1 := by
  decide

/-- The full sweep of the page example: all three segments are marked with `3` insertions,
`3` deletions and `6` walk visits. -/
example : (sweep pageExample).marked = Finset.univ ∧ (sweep pageExample).inserts = 3 ∧
    (sweep pageExample).deletes = 3 ∧ (sweep pageExample).visits = 6 ∧
    (sweep pageExample).tree = ∅ := by
  decide

/-- The sweep of the dominated family does not mark the dominated segment. -/
example : (sweep dominated).marked = {1, 2} ∧ (sweep dominated).visits = 4 := by decide

/-- The sweep keeps both identical segments. -/
example : (sweep twins).marked = Finset.univ := by decide

/-- The cost of the page example is `(3 + 3 + 6) * (Nat.log 2 3 + 1) = 24`, within the bound
`5 * 3 * 2 = 30`. -/
example : sweepCost pageExample = 24 := by decide

example : sweepCost pageExample ≤ 5 * 3 * (Nat.log 2 3 + 1) := sweepCost_le

end MathlibExtTest.Algorithms.DominatedIntervalFilter
