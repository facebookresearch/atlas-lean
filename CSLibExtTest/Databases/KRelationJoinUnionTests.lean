/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.KRelation
import Mathlib.Data.Fin.VecNotation

/-! # Right distributivity of K-relation join over union -/

namespace Cslib.Databases.KRelationJoinUnionTests

open KRelation

example {A D K : Type*} [DecidableEq A] [CommSemiring K] {S T : Finset A}
    (r : KRelation D K S) (s t : KRelation D K T) :
    (positiveAlgebra A D K).join r ((positiveAlgebra A D K).union s t) =
      (positiveAlgebra A D K).union ((positiveAlgebra A D K).join r s)
        ((positiveAlgebra A D K).join r t) :=
  join_union_right r s t

private abbrev Name := Fin 3
private abbrev lhs : Finset Name := {0, 1}
private abbrev rhs : Finset Name := {1, 2}
private abbrev Row (S : Finset Name) := Subtype (Tuple.IsOver (D := ℕ) S)
private def row (S : Finset Name) (v : Name → ℕ) : Row S :=
  ⟨fun i => if i ∈ S then some (v i) else none, fun i => by
    by_cases hi : i ∈ S <;> simp [hi]⟩

private abbrev leftRow := row lhs ![4, 7, 0]
private abbrev rightRow := row rhs ![0, 7, 9]
private abbrev joined := row (lhs ∪ rhs) ![4, 7, 9]
private noncomputable abbrev ops := positiveAlgebra Name ℕ ℕ

-- Both right alternatives annotate the same compatible tuple and must contribute.
example : (ops.join (Finsupp.single leftRow 2)
    (ops.union (Finsupp.single rightRow 3) (Finsupp.single rightRow 5))) joined = 16 := by
  have hl : onSubheading (Finset.subset_union_left (s₂ := rhs)) joined = leftRow :=
    by decide
  have hr : onSubheading (Finset.subset_union_right (s₁ := lhs)) joined = rightRow :=
    by decide
  have h := congrArg (fun q : KRelation ℕ ℕ (lhs ∪ rhs) => q joined)
    (join_union_right (Finsupp.single leftRow (2 : ℕ)) (Finsupp.single rightRow 3)
      (Finsupp.single rightRow 5))
  refine h.trans ?_
  calc
    _ = (2 : ℕ) * 3 + 2 * 5 := by
      simp only [union_apply, join_apply, hl, hr, Finsupp.single_eq_same]
    _ = 16 := by decide

example {A D K : Type*} [DecidableEq A] [CommSemiring K] {S : Finset A}
    (p : Subtype (Tuple.IsOver (D := D) S) → Prop) (r s : KRelation D K S) :
    (positiveAlgebra A D K).select p ((positiveAlgebra A D K).union r s) =
      (positiveAlgebra A D K).union ((positiveAlgebra A D K).select p r)
        ((positiveAlgebra A D K).select p s) :=
  KRelation.select_union p r s

private def accepts (q : Row rhs) : Prop := q.val 1 = some 7
private def rejects (q : Row rhs) : Prop := q.val 1 = some 8

-- Both nonzero annotations contribute when the shared predicate holds.
example : (ops.select accepts
    (ops.union (Finsupp.single rightRow 3) (Finsupp.single rightRow 5))) rightRow = 8 := by
  have hp : accepts rightRow := (show rightRow.val 1 = some 7 from by decide)
  classical
  have h := congrArg (fun q : KRelation ℕ ℕ rhs => q rightRow)
    (KRelation.select_union accepts (Finsupp.single rightRow (3 : ℕ)) (Finsupp.single rightRow 5))
  refine h.trans ?_
  calc
    _ = (3 : ℕ) + 5 := by
      simp only [union_apply, select_apply, ite_eq_left hp, Finsupp.single_eq_same]
    _ = 8 := by decide

-- The same input contributes nothing when the predicate rejects the tuple.
example : (ops.select rejects
    (ops.union (Finsupp.single rightRow 3) (Finsupp.single rightRow 5))) rightRow = 0 := by
  have hp : ¬ rejects rightRow := (show ¬ rightRow.val 1 = some 8 from by decide)
  classical
  have h := congrArg (fun q : KRelation ℕ ℕ rhs => q rightRow)
    (KRelation.select_union rejects (Finsupp.single rightRow (3 : ℕ)) (Finsupp.single rightRow 5))
  refine h.trans ?_
  simp only [union_apply, select_apply, ite_eq_right hp, add_zero]

example {A D K : Type*} [DecidableEq A] [CommSemiring K] {S T : Finset A}
    (h : T ⊆ S) (r s : KRelation D K S) :
    (positiveAlgebra A D K).project h ((positiveAlgebra A D K).union r s) =
      (positiveAlgebra A D K).union ((positiveAlgebra A D K).project h r)
        ((positiveAlgebra A D K).project h s) :=
  KRelation.project_union h r s

example {A D K : Type*} [DecidableEq A] [CommSemiring K] {S T : Finset A}
    (r : KRelation D K S) (s : KRelation D K T) :
    (positiveAlgebra A D K).join r s =
      (positiveAlgebra A D K).rename (headingEquiv (Finset.union_comm T S))
        ((positiveAlgebra A D K).join s r) :=
  KRelation.join_comm r s

example {A D K : Type*} [DecidableEq A] [CommSemiring K] {S T U : Finset A}
    (r : KRelation D K S) (s : KRelation D K T) (t : KRelation D K U) :
    (positiveAlgebra A D K).rename (headingEquiv (Finset.union_assoc S T U))
      ((positiveAlgebra A D K).join ((positiveAlgebra A D K).join r s) t) =
        (positiveAlgebra A D K).join r ((positiveAlgebra A D K).join s t) :=
  KRelation.join_assoc r s t

end Cslib.Databases.KRelationJoinUnionTests
