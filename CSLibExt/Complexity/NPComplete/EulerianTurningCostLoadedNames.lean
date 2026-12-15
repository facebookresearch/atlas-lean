/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostPrepareClauseMachine

/-!
# The loaded state for preparing a short clause

Reading and filling leave three canonical shifted names on the named stacks. All other work
stacks are still empty. These invariants let the comparison and emission contracts use one
common bound on the word lengths, derived from the encoded input clause.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open ClausePreparation StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

omit [DecidableEq K] in
private theorem nameReg_injective (l : Fin 6 ↪ K) : Function.Injective (nameLocation l) := by
  intro a b h
  have he := congrArg (fun i : Fin 6 => i.val) (l.injective h)
  exact Fin.ext (Nat.add_left_cancel he)

/-- Filling absent names only touches the name registers. -/
theorem fillNamesResult_frame (l : Fin 6 ↪ K) (signs : Fin 3 → Option Bool)
    (is : List (Fin 3)) (S : Store K) {k : K} (hk : ∀ i, k ≠ nameLocation l i) :
    fillNamesResult l signs is S k = S k := by
  induction is generalizing S with
  | nil => rfl
  | cons i is ih =>
    rw [fillNamesResult, ih]
    split
    · rfl
    · exact update_of_ne (hk i) _ _

/-- In a duplicate-free scan, a requested absent slot gets one copy of the shifted default. -/
theorem fillNamesResult_at (l : Fin 6 ↪ K) (signs : Fin 3 → Option Bool)
    (is : List (Fin 3)) (S : Store K) (hnd : is.Nodup) (j : Fin 3) :
    fillNamesResult l signs is S (nameLocation l j) =
      if j ∈ is ∧ signs j = none then encodeNat 3 ++ S (nameLocation l j)
      else S (nameLocation l j) := by
  induction is generalizing S with
  | nil => simp [fillNamesResult]
  | cons i is ih =>
    have nd := List.nodup_cons.mp hnd
    rw [fillNamesResult, ih _ nd.2]
    by_cases he : j = i
    · subst j
      cases hi : signs i <;> simp [nd.1]
    · have hne : nameLocation l j ≠ nameLocation l i := fun h => he (nameReg_injective l h)
      cases hi : signs i <;> simp [he, hne]

/-- The clause scan and finite fill provide the canonical bit word for every named slot,
including the shifted default in the unused positions. -/
theorem loadedName (l : Fin 6 ↪ K) (cs : List (ℕ × Bool)) (S : Store K)
    (hw : cs.length ≤ 3) (hfresh : ∀ i, S (nameLocation l i) = []) (i : Fin 3) :
    fillNamesResult l (clauseSigns cs) (List.finRange 3)
      (shortClauseResult l cs S).2 (nameLocation l i) = encodeNat (clauseNames cs i + 3) := by
  rw [fillNamesResult_at _ _ _ _ (List.nodup_finRange 3), shortClauseResult_name _ _ _ hw]
  cases hs : clauseSigns cs i
  · have hv : clauseNames cs i = 0 := by
      cases he : cs[i.val]? with
      | none => simp [clauseNames, he]
      | some v => simp [clauseSigns, he] at hs
    simp [hv, hfresh i]
  · simp

/-- The length used to bound all comparisons is the input clause's length plus three. -/
theorem loadedName_length_le (cs : List (ℕ × Bool)) (i : Fin 3) :
    (encodeNat (clauseNames cs i + 3)).length ≤ (bitEncode cs).length + 3 :=
  (reserveName_length_le (clauseNames cs i)).trans
    (Nat.add_le_add_right (clauseNameWord_length_le cs i) 3)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
