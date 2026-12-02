/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.PhysicalJoinMultiplicities
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests for physical join multiplicities

Attributes are `0, 1, 2 : Fin 3` (think `A`, `B`, `C`) and values are natural numbers. `R(A, B)`
lists the tuple `(1, 2)` twice, so the joined tuple `(1, 2, 5)` has multiplicity two; `S(B, C)`
has the duplicate join value `B = 2`; the join key is the value of `B`.

* Multiplicities of `occurrenceJoin`, `nestedLoopJoin`, `blockNestedLoopJoin` and `hashJoin`
  (two partitions and one partition) on the fixture, checked by evaluation.
* `nestedLoopJoin` and `mergeJoin` on pre-sorted inputs equal `occurrenceJoin` as multisets;
  `mergeJoin` on unsorted inputs does not, so the sortedness hypotheses are needed.
* Deduplicating the output keeps the set of tuples but changes a multiplicity, so the
  set-semantics theorems do not determine the bag semantics.
* One use each of `count_sortMergeJoin_of_isOver` and `count_hashJoin_of_isOver`.
-/

@[expose] public section

namespace Cslib.Databases.PhysicalJoinMultiplicitiesTests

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

/-- The join key: the value of `B`. -/
def key (t : Tuple (Fin 3) ℕ) : ℕ := (t 1).getD 0

/-- The tuple `(1, 2, 5)`: its restriction `(1, 2)` occurs twice in `R`. -/
def w125 : Tuple (Fin 3) ℕ := tup (some 1) (some 2) (some 5)

/-- The tuple `(4, 2, 7)`: each restriction occurs once. -/
def w427 : Tuple (Fin 3) ℕ := tup (some 4) (some 2) (some 7)

example : (occurrenceJoin (R : Multiset (Tuple (Fin 3) ℕ)) S).count w125 = 2 := by
  decide

example : (nestedLoopJoin R S).count w125 = 2 ∧ (nestedLoopJoin R S).count w427 = 1 := by
  decide

example : (nestedLoopJoin R S : Multiset (Tuple (Fin 3) ℕ)) = occurrenceJoin R S := by
  decide

example : (blockNestedLoopJoin [R.take 2, R.drop 2] [S.take 1, S.drop 1]).count w125 = 2 := by
  decide

example : (hashJoin key (fun k => (⟨k % 2, by omega⟩ : Fin 2)) R S).count w125 = 2 ∧
    (hashJoin key (fun _ => (0 : Fin 1)) R S).count w125 = 2 := by
  decide

/-- `R` pre-sorted by the join key. -/
def Rsorted : List (Tuple (Fin 3) ℕ) :=
  [tup (some 1) (some 2) none, tup (some 4) (some 2) none, tup (some 1) (some 2) none,
    tup (some 2) (some 3) none]

/-- `S` pre-sorted by the join key. -/
def Ssorted : List (Tuple (Fin 3) ℕ) :=
  [tup none (some 2) (some 5), tup none (some 2) (some 7), tup none (some 3) (some 6),
    tup none (some 4) (some 8)]

example : (mergeJoin key Rsorted Ssorted : Multiset (Tuple (Fin 3) ℕ)) =
    occurrenceJoin R S := by
  decide

/-- On unsorted inputs merge join loses output occurrences: the sortedness hypotheses are
needed. -/
example : (mergeJoin key R S : Multiset (Tuple (Fin 3) ℕ)) ≠ occurrenceJoin R S := by
  decide

/-- Deduplicating the output keeps the set but loses multiplicities: set equality does not
determine the bag semantics. -/
example : (nestedLoopJoin R S).dedup.toFinset = (nestedLoopJoin R S).toFinset ∧
    (nestedLoopJoin R S).dedup.count w125 = 1 := by
  decide

/-- `R` is a relation over `{0, 1}`. -/
theorem R_over : IsOver {0, 1} R.toFinset := by
  unfold IsOver Tuple.IsOver
  decide

/-- `S` is a relation over `{1, 2}`. -/
theorem S_over : IsOver {1, 2} S.toFinset := by
  unfold IsOver Tuple.IsOver
  decide

/-- `w125` is over `{0, 1} ∪ {1, 2}`. -/
theorem w125_over : w125.IsOver ({0, 1} ∪ {1, 2}) := by
  unfold Tuple.IsOver
  decide

example : (sortMergeJoin (fun t => ((t.restrict ({0, 1} ∩ {1, 2})) 1).getD 0) R S).count w125 =
    2 :=
  (count_sortMergeJoin_of_isOver (S := {0, 1}) (S' := {1, 2}) (fun t => (t 1).getD 0)
    R_over S_over w125_over).trans (by decide)

example : (hashJoin (fun t => ((t.restrict ({0, 1} ∩ {1, 2})) 1).getD 0)
    (fun k => (⟨k % 2, by omega⟩ : Fin 2)) R S).count w125 = 2 :=
  (count_hashJoin_of_isOver (S := {0, 1}) (S' := {1, 2}) (fun t => (t 1).getD 0)
    (fun k => (⟨k % 2, by omega⟩ : Fin 2)) R_over S_over w125_over).trans (by decide)

/-- The tuple `(9, 9, 9)`: over `{0, 1} ∪ {1, 2}` but matched by no input tuple. -/
def w999 : Tuple (Fin 3) ℕ := tup (some 9) (some 9) (some 9)

/-- An unmatched tuple over the union schema has multiplicity zero. -/
example : (occurrenceJoin (R : Multiset (Tuple (Fin 3) ℕ)) S).count w999 = 0 ∧
    (nestedLoopJoin R S).count w999 = 0 := by
  decide

/-- A tuple off the union schema has multiplicity zero. -/
example : (occurrenceJoin (R : Multiset (Tuple (Fin 3) ℕ)) S).count (tup none none none) = 0 :=
  count_occurrenceJoin_of_not_isOver (S := {0, 1}) (S' := {1, 2})
    (fun t ht => R_over t (List.mem_toFinset.mpr (Multiset.mem_coe.mp ht)))
    (fun u hu => S_over u (List.mem_toFinset.mpr (Multiset.mem_coe.mp hu)))
    (by unfold Tuple.IsOver; decide)

/-- `S` with `(2, 5)` doubled, so `(1, 2, 5)` has multiplicity `2 * 2 = 4`. -/
def S2 : List (Tuple (Fin 3) ℕ) :=
  [tup none (some 2) (some 5), tup none (some 2) (some 5)]

/-- `S2` is a relation over `{1, 2}`. -/
theorem S2_over : IsOver {1, 2} S2.toFinset := by
  unfold IsOver Tuple.IsOver
  decide

/-- Multiplicity four from the exact-schema product law: both factors exceed one. -/
example : (occurrenceJoin (R : Multiset (Tuple (Fin 3) ℕ)) S2).count w125 = 4 :=
  (count_occurrenceJoin_of_isOver (S := {0, 1}) (S' := {1, 2})
    (fun t ht => R_over t (List.mem_toFinset.mpr (Multiset.mem_coe.mp ht)))
    (fun u hu => S2_over u (List.mem_toFinset.mpr (Multiset.mem_coe.mp hu)))
    w125_over).trans (by decide)

/-- `blockNestedLoopJoin` computes `occurrenceJoin` on the fixture blocks. -/
example : (blockNestedLoopJoin [R.take 2, R.drop 2] [S.take 1, S.drop 1] :
    Multiset (Tuple (Fin 3) ℕ)) =
    occurrenceJoin ([R.take 2, R.drop 2].flatten) ([S.take 1, S.drop 1].flatten) :=
  coe_blockNestedLoopJoin _ _

/-- `sortMergeJoin` computes `occurrenceJoin` on the fixtures. -/
example : (sortMergeJoin key R S : Multiset (Tuple (Fin 3) ℕ)) = occurrenceJoin R S :=
  coe_sortMergeJoin (by decide)

/-- `hashJoin` computes `occurrenceJoin` on the fixtures. -/
example : (hashJoin key (fun k => (⟨k % 2, by omega⟩ : Fin 2)) R S :
    Multiset (Tuple (Fin 3) ℕ)) = occurrenceJoin R S :=
  coe_hashJoin _ (by decide)

end Cslib.Databases.PhysicalJoinMultiplicitiesTests
