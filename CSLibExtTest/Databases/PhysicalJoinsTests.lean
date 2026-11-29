/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.PhysicalJoins
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests for physical join operators

Attributes are `0, 1, 2 : Fin 3` (think `A`, `B`, `C`) and values are natural numbers.
`R(A, B)` is a list with a duplicate join value `B = 2` and a repeated tuple; `S(B, C)` is a
list with a duplicate join value `B = 2`; the join key is the value of `B`.

* The natural join of `R` and `S` is the expected five tuples.
* `nestedLoopJoin`, `blockNestedLoopJoin` under two different block partitions, and `hashJoin`
  with two partitions and with a single partition compute that set, checked by evaluation.
* `mergeJoin` on the same relations pre-sorted by key computes that set, checked by
  evaluation; on the unsorted inputs it misses tuples, so the sortedness hypotheses are needed.
* `sortMergeJoin` on the unsorted inputs via `sortMergeJoin_toFinset`, and one use each of
  `sortMergeJoin_toFinset_of_isOver` and `hashJoin_toFinset_of_isOver`.
* A non-compatible pair in the same hash partition produces no output tuple.
* The join-key hypothesis cannot be dropped: with an over-discriminating key, `hkey` fails and
  `hashJoin` returns the empty set.
-/

@[expose] public section

namespace Cslib.Databases.PhysicalJoinsTests

open Cslib.Databases

/-- The tuple with values `a`, `b`, `c` on the attributes `0`, `1`, `2`. -/
def tup (a b c : Option ℕ) : Tuple (Fin 3) ℕ := ![a, b, c]

/-- `R(A, B)` as a list: duplicate join value `B = 2` and a repeated tuple. -/
def R : List (Tuple (Fin 3) ℕ) :=
  [tup (some 1) (some 2) none, tup (some 2) (some 3) none, tup (some 4) (some 2) none,
    tup (some 1) (some 2) none]

/-- `S(B, C)` as a list. -/
def S : List (Tuple (Fin 3) ℕ) :=
  [tup none (some 2) (some 5), tup none (some 3) (some 6), tup none (some 2) (some 7),
    tup none (some 4) (some 8)]

/-- The expected natural join of `R` and `S`. -/
def J : Finset (Tuple (Fin 3) ℕ) :=
  {tup (some 1) (some 2) (some 5), tup (some 1) (some 2) (some 7),
    tup (some 4) (some 2) (some 5), tup (some 4) (some 2) (some 7),
    tup (some 2) (some 3) (some 6)}

/-- The join key: the value of `B`. -/
def key (t : Tuple (Fin 3) ℕ) : ℕ := (t 1).getD 0

example : join R.toFinset S.toFinset = J := by
  decide

example : (nestedLoopJoin R S).toFinset = J := by
  decide

/-- List-level duplicate witness: seven raw output tuples. -/
example : (nestedLoopJoin R S).length = 7 := by
  decide

/-- First half of `R`. -/
def R1 : List (Tuple (Fin 3) ℕ) := [tup (some 1) (some 2) none, tup (some 2) (some 3) none]

/-- Second half of `R`. -/
def R2 : List (Tuple (Fin 3) ℕ) := [tup (some 4) (some 2) none, tup (some 1) (some 2) none]

/-- First half of `S`. -/
def S1 : List (Tuple (Fin 3) ℕ) := [tup none (some 2) (some 5), tup none (some 3) (some 6)]

/-- Second half of `S`. -/
def S2 : List (Tuple (Fin 3) ℕ) := [tup none (some 2) (some 7), tup none (some 4) (some 8)]

example : (blockNestedLoopJoin [R1, R2] [S1, S2]).toFinset = J := by
  decide

example : (blockNestedLoopJoin [R] [S]).toFinset = J := by
  decide

example : (hashJoin key (fun k => (⟨k % 2, by omega⟩ : Fin 2)) R S).toFinset = J := by
  decide

example : (hashJoin key (fun _ => (0 : Fin 1)) R S).toFinset = J := by
  decide

/-- `R` pre-sorted by the join key. -/
def Rsorted : List (Tuple (Fin 3) ℕ) :=
  [tup (some 1) (some 2) none, tup (some 4) (some 2) none, tup (some 1) (some 2) none,
    tup (some 2) (some 3) none]

/-- `S` pre-sorted by the join key. -/
def Ssorted : List (Tuple (Fin 3) ℕ) :=
  [tup none (some 2) (some 5), tup none (some 2) (some 7), tup none (some 3) (some 6),
    tup none (some 4) (some 8)]

example : (mergeJoin key Rsorted Ssorted).toFinset = J := by
  decide

/-- On unsorted inputs merge join misses tuples: the sortedness hypotheses are needed. -/
example : (mergeJoin key R S).toFinset ≠ join R.toFinset S.toFinset := by
  decide

example : (sortMergeJoin key R S).toFinset = J :=
  (sortMergeJoin_toFinset (key := key) (r := R) (s := S) (by decide)).trans (by decide)

/-- `R` is a relation over `{0, 1}`. -/
theorem R_over : IsOver {0, 1} R.toFinset := by
  unfold IsOver Tuple.IsOver
  decide

/-- `S` is a relation over `{1, 2}`. -/
theorem S_over : IsOver {1, 2} S.toFinset := by
  unfold IsOver Tuple.IsOver
  decide

example : (sortMergeJoin (fun t => ((t.restrict ({0, 1} ∩ {1, 2})) 1).getD 0) R S).toFinset =
    J :=
  (sortMergeJoin_toFinset_of_isOver (S := {0, 1}) (S' := {1, 2}) (fun t => (t 1).getD 0)
    (r := R) (s := S) R_over S_over).trans (by decide)

example : (hashJoin (fun t => ((t.restrict ({0, 1} ∩ {1, 2})) 1).getD 0)
    (fun k => (⟨k % 2, by omega⟩ : Fin 2)) R S).toFinset = J :=
  (hashJoin_toFinset_of_isOver (S := {0, 1}) (S' := {1, 2}) (fun t => (t 1).getD 0)
    (fun k => (⟨k % 2, by omega⟩ : Fin 2)) (r := R) (s := S) R_over S_over).trans (by decide)

/-- A non-compatible pair in the same hash partition produces no output tuple. -/
example : (hashJoin key (fun _ => (0 : Fin 1)) [tup (some 1) (some 2) none]
    [tup none (some 3) (some 6)]).toFinset = ∅ := by
  decide

/-- An over-discriminating key: it reads non-shared attributes, so compatible tuples can get
different keys. -/
def keyBad (t : Tuple (Fin 3) ℕ) : ℕ :=
  100 * (t 0).getD 0 + 10 * (t 1).getD 0 + (t 2).getD 0

/-- The join-key hypothesis fails for the over-discriminating key. -/
example : ¬ ∀ t ∈ R, ∀ u ∈ S, Tuple.Compatible t u → keyBad t = keyBad u := by
  decide

/-- Hash join with the over-discriminating key returns the empty set. -/
example : (hashJoin keyBad (fun k => (if k < 50 then 0 else 1 : Fin 2)) R S).toFinset = ∅ := by
  decide

end Cslib.Databases.PhysicalJoinsTests
