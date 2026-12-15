/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostShortClauseSpec
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostClauseCompare
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostTemplateFormulaEmit
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostClauseTemplateBounds

/-!
# The finite-control short-clause preparation program

Read the three name words, fill the unused slots with the encoded shifted default, and compare
the words. This finite result selects a template for the prepared rows. Emit the canonical
frames, clear the name registers and turn the whole prepared word forward. The original name
values remain on stacks and never become finite-control labels or numeric loop bounds.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open ClausePreparation StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Embed a consecutive run of registers into a larger compiled layout. -/
def shiftedLayout {n : ℕ} (l : Fin n ↪ K) (offset width : ℕ) (h : offset + width ≤ n) :
    Fin width ↪ K :=
  ⟨fun i => l ⟨offset + i.val, by have := i.isLt; omega⟩, fun _ _ he =>
    Fin.ext (Nat.add_left_cancel (congrArg (fun i : Fin n => i.val) (l.injective he)))⟩

/-- For an absent sign, give its empty name slot the canonical word for the shifted default 3. -/
def fillNameAt (l : Fin 6 ↪ K) (signs : Fin 3 → Option Bool) (i : Fin 3) : Program K Unit :=
  if (signs i).isSome then pure () else pushWord (nameLocation l i) (encodeNat 3)

/-- Fill the unused entries of a given finite set of name slots. -/
noncomputable def fillNames (l : Fin 6 ↪ K) (signs : Fin 3 → Option Bool) :
    List (Fin 3) → Program K Unit
  | [] => pure ()
  | i :: is => bind (fillNameAt l signs i) (fun _ => fillNames l signs is)

/-- The exact stack changes made by filling the absent name slots. -/
def fillNamesResult (l : Fin 6 ↪ K) (signs : Fin 3 → Option Bool) :
    List (Fin 3) → Store K → Store K
  | [], S => S
  | i :: is, S => fillNamesResult l signs is
      (if (signs i).isSome then S
        else update S (nameLocation l i) (encodeNat 3 ++ S (nameLocation l i)))

/-- Filling is a finite sequence with one machine step per slot and one final return. -/
theorem fillNames_run (l : Fin 6 ↪ K) (signs : Fin 3 → Option Bool) (is : List (Fin 3))
    (S : Store K) : Works (fillNames l signs is) (is.length + 1) S
      (some ((), fillNamesResult l signs is S)) := by
  induction is generalizing S with
  | nil => exact pure_run () S
  | cons i is ih =>
    let U := if (signs i).isSome then S
      else update S (nameLocation l i) (encodeNat 3 ++ S (nameLocation l i))
    have h : Works (fillNameAt l signs i) 1 S (some ((), U)) := by
      unfold fillNameAt U
      split
      · exact pure_run () S
      · exact pushWord_run _ _ _
    have hr := bind_some (q := fun _ => fillNames l signs is) h (ih U)
    simpa only [fillNames, fillNamesResult, List.length_cons, Nat.add_left_comm 1] using hr

/-- Clear the names and put the prepared formula word back in the clause field. -/
noncomputable def finishClause (l : Fin 12 ↪ K) : Program K Unit :=
  bind (clear (l 3)) fun _ => bind (clear (l 4)) fun _ =>
    bind (clear (l 5)) fun _ => move (l 11) (l 0)

/-- Read a canonical short clause and install every shifted name, returning its signs. -/
noncomputable def readAndFillClause (l : Fin 12 ↪ K) : Program K (Fin 3 → Option Bool) :=
  let reader := shiftedLayout l 0 6 (by decide)
  bind (readShortClause reader) fun signs =>
    bind (fillNames reader signs (List.finRange 3)) fun _ => pure signs

/-- Emit the template selected by the signs and name comparisons, without clearing the names. -/
noncomputable def renderClause (l : Fin 12 ↪ K) (signs : Fin 3 → Option Bool) : Program K Unit :=
  bind (compareThreeNames (shiftedLayout l 3 5 (by decide))) fun table =>
    emitTemplateFormula (shiftedLayout l 3 9 (by decide))
      (clauseTemplate (nameEqualityTable table) (slotsOfSigns signs))

/-- Use one clause field and eleven reusable work stacks. On successful canonical short input,
replace that field with the canonical preparation and empty the work stacks again. -/
noncomputable def prepareClauseProgram (l : Fin 12 ↪ K) : Program K Unit :=
  bind (readAndFillClause l) fun signs => bind (renderClause l signs) fun _ => finishClause l

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
