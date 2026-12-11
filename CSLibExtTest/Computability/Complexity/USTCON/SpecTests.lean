/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Spec
public meta import CSLibExt.Computability.Complexity.USTCON.Spec
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding

/-! Tests for the USTCON problem statement and the dart graph. -/

namespace Cslib.Complexity.USTCON.Tests

-- The instance `n = 4`, `E = [(0, 1), (1, 2), (5, 0), (1, 3)]`: darts `0, …, 7` have values
-- `0, 1, 1, 2, 5, 0, 1, 3`; darts `4` and `5` (the edge `(5, 0)`) are invalid.
#guard (List.range 8).map (dartValue [(0, 1), (1, 2), (5, 0), (1, 3)]) = [0, 1, 1, 2, 5, 0, 1, 3]
#guard (List.range 9).map (dartValid 4 [(0, 1), (1, 2), (5, 0), (1, 3)]) =
  [true, true, true, true, false, false, true, true, false]
-- The darts of value `1` are `1, 2, 6`, joined in this order.
#guard nextDart 4 [(0, 1), (1, 2), (5, 0), (1, 3)] 1 = some 2
#guard nextDart 4 [(0, 1), (1, 2), (5, 0), (1, 3)] 2 = some 6
#guard nextDart 4 [(0, 1), (1, 2), (5, 0), (1, 3)] 6 = none
#guard prevDart 4 [(0, 1), (1, 2), (5, 0), (1, 3)] 6 = some 2
#guard prevDart 4 [(0, 1), (1, 2), (5, 0), (1, 3)] 1 = none
-- The valid dart `0` of value `0` comes before the invalid dart `5` of value `0`.
#guard nextDart 4 [(0, 1), (1, 2), (5, 0), (1, 3)] 0 = none
#guard firstDart 4 [(0, 1), (1, 2), (5, 0), (1, 3)] 1 = some 1
#guard firstDart 4 [(0, 1), (1, 2), (5, 0), (1, 3)] 5 = none
-- Steps with the labels `(0, 0)` (partner), `(0, 1)` (next), `(1, 0)` (previous), `(1, 1)` (loop).
#guard dartStep 4 [(0, 1), (1, 2), (5, 0), (1, 3)] (0 : Fin 2) 1 6 (0, 0) = (7, (0, 0))
#guard dartStep 4 [(0, 1), (1, 2), (5, 0), (1, 3)] (0 : Fin 2) 1 2 (0, 1) = (6, (1, 0))
#guard dartStep 4 [(0, 1), (1, 2), (5, 0), (1, 3)] (0 : Fin 2) 1 2 (1, 0) = (1, (0, 1))
#guard dartStep 4 [(0, 1), (1, 2), (5, 0), (1, 3)] (0 : Fin 2) 1 2 (1, 1) = (2, (1, 1))
#guard dartStep 4 [(0, 1), (1, 2), (5, 0), (1, 3)] (0 : Fin 2) 1 4 (0, 0) = (4, (0, 0))
-- The step is an involution on every dart and label of the instance.
#guard (List.range 8).all fun k =>
  ((List.finRange 2).flatMap fun i => (List.finRange 2).map fun j => (i, j)).all fun l =>
  let r := dartStep 4 [(0, 1), (1, 2), (5, 0), (1, 3)] (0 : Fin 2) 1 k l
  dartStep 4 [(0, 1), (1, 2), (5, 0), (1, 3)] (0 : Fin 2) 1 r.1 r.2 == (k, l)

/-- The labels `0 ≠ 1` of `Fin 2` give the dart graph its loop label `(1, 1)`. -/
example (n : ℕ) (E : List (ℕ × ℕ)) (v : Fin (2 * E.length)) :
    (dartGraph n E (0 : Fin 2) 1).rot (v, (1, 1)) = (v, (1, 1)) :=
  dartGraph_rot_loop (by decide) v

open Classical in
/-- A verbatim copy of the decision problem of undirected `s`-`t` connectivity (the module that
states it may not be imported here), to check that `ustconSpec` is its decoded body. -/
noncomputable def ustconDecCopy :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x with
  | some i => decide (i.2.2.1 < i.1 ∧ i.2.2.2 < i.1 ∧
      ∃ path : List ℕ, path.Nodup ∧
      path.getD 0 0 = i.2.2.1 ∧
      path.getD (path.length - 1) 0 = i.2.2.2 ∧
      (∀ v ∈ path, v < i.1) ∧
      ∀ j, j + 1 < path.length →
        ((path.getD j 0, path.getD (j + 1) 0) ∈ i.2.1 ∨
          (path.getD (j + 1) 0, path.getD j 0) ∈ i.2.1))
  | none => false

open Classical in
/-- The decision problem decides `ustconSpec` on a decoded instance. -/
theorem ustconDecCopy_eq (x : List Bool) :
    ustconDecCopy x =
      match MetaMathlibExt.BitstringEncoding.bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x with
      | some i => decide (ustconSpec i)
      | none => false := by
  unfold ustconDecCopy
  split
  · exact decide_eq_decide.2 Iff.rfl
  · rfl

#print axioms ustconDecCopy_eq

-- The upward search fails exactly when nothing in its range is a hit.
#guard findUp (· == 7) 2 5 = none
#guard findUp (· == 6) 2 5 = some 6
example : findUp (· == 7) 2 5 = none :=
  findUp_eq_none_iff.2 fun i _ hi => by simp; omega

end Cslib.Complexity.USTCON.Tests
