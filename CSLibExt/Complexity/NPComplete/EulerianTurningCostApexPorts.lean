/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostClauseConnections
import Mathlib.Data.Fintype.Fin

/-!
# Listing the terminals used by the apex

Each used variable has two clause slots per occurrence. Its other slots are attached to apex
wires. The ordered list of apex ports lets the reduction give each wire a distinct small index,
with an even number of wires for the pairing at the far end.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

variable {n : ℕ} (φ : TriangleFormula n)

/-- Enumerate only variables with at least one occurrence. -/
def usedVariables : List φ.UsedVariable := (List.finRange n).filterMap fun v =>
  match h : φ.occurrences v with
  | [] => none
  | q :: _ => some ⟨v, ⟨q, by rw [h]; simp⟩⟩

/-- Each used variable appears in its enumeration. -/
theorem mem_usedVariables (v : φ.UsedVariable) : v ∈ φ.usedVariables := by
  unfold usedVariables
  apply List.mem_filterMap.mpr
  refine ⟨v.val, List.mem_finRange _, ?_⟩
  split
  · rename_i he
    obtain ⟨q, hq⟩ := v.prop
    rw [he] at hq
    exact (List.not_mem_nil hq).elim
  · rfl

/-- The sign of a literal in the local occurrence order. -/
def occurrenceSign (v : φ.UsedVariable) (i : Fin (φ.occurrenceCount v)) : Bool :=
  (φ.literalAt ((φ.occurrences v.val).get i)).2

/-- The slots already used by clause half-edges at a variable. -/
def clauseSlots (v : φ.UsedVariable) : List (Fin (4 * φ.occurrenceCount v + 2)) :=
  ((List.finRange (φ.occurrenceCount v)).product (List.finRange 2)).map
    (fun p => occurrencePort p.1 (φ.occurrenceSign v p.1) p.2)

/-- The two clause slots per occurrence are all distinct. -/
theorem clauseSlots_nodup (v : φ.UsedVariable) : (φ.clauseSlots v).Nodup :=
  ((List.nodup_finRange _).product (List.nodup_finRange _)).map
    (occurrencePort_injective (φ.occurrenceSign v))

/-- There are exactly two clause slots per occurrence. -/
theorem clauseSlots_length (v : φ.UsedVariable) :
    (φ.clauseSlots v).length = 2 * φ.occurrenceCount v := by
  unfold clauseSlots
  rw [List.length_map]
  change ((List.finRange (φ.occurrenceCount v)) ×ˢ (List.finRange 2)).length = _
  simp only [List.length_product, List.length_finRange, Nat.mul_comm]

/-- List the remaining slots in increasing order; these are exactly the apex slots. -/
def apexSlots (v : φ.UsedVariable) : List (Fin (4 * φ.occurrenceCount v + 2)) :=
  (List.finRange (4 * φ.occurrenceCount v + 2)).filter fun p => !(φ.clauseSlots v).contains p

/-- An apex slot is a slot that is not already used by a clause half-edge. -/
@[simp]
theorem mem_apexSlots (v : φ.UsedVariable) (p : Fin (4 * φ.occurrenceCount v + 2)) :
    p ∈ φ.apexSlots v ↔ p ∉ φ.clauseSlots v := by
  simp [apexSlots]

/-- Each variable contributes an even number of apex slots, including two additional slots. -/
theorem apexSlots_length (v : φ.UsedVariable) :
    (φ.apexSlots v).length = 2 * (φ.occurrenceCount v + 1) := by
  classical
  have hnd : (φ.apexSlots v).Nodup := (List.nodup_finRange _).filter _
  have hcomp : (φ.apexSlots v).toFinset = (φ.clauseSlots v).toFinsetᶜ := by
    ext p
    simp
  rw [← List.toFinset_card_of_nodup hnd, hcomp, Finset.card_compl, Fintype.card_fin,
    List.toFinset_card_of_nodup (φ.clauseSlots_nodup v), φ.clauseSlots_length]
  omega

/-- An apex port is indexed by its variable and its position in that variable's apex list. -/
abbrev ApexPort := Σ v : φ.UsedVariable, Fin (φ.apexSlots v).length

/-- The apex terminal of a variable ring for this port. -/
def apexTerminal (p : φ.ApexPort) : φ.VariableVertex :=
  let slot := (φ.apexSlots p.1).get p.2
  ⟨p.1, .inr (junctionRingPort (φ.ringSize p.1) (slot.cast (φ.ringSize_slots_eq p.1)))⟩

/-- The ordered enumeration of all apex ports, grouping those belonging to the same variable. -/
def apexPorts : List φ.ApexPort := φ.usedVariables.flatMap fun v =>
  (List.finRange (φ.apexSlots v).length).map fun i => ⟨v, i⟩

/-- The apex-port list has even length, as required to pair the output wires. -/
theorem apexPorts_length_even : Even φ.apexPorts.length := by
  have hsum (vs : List φ.UsedVariable) :
      (vs.flatMap (fun v => (List.finRange (φ.apexSlots v).length).map
        (fun i => (⟨v, i⟩ : φ.ApexPort)))).length =
          2 * (vs.map fun v => φ.occurrenceCount v + 1).sum := by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      simp only [List.flatMap_cons, List.map_cons, List.length_append, List.length_map,
        List.length_finRange, List.sum_cons, φ.apexSlots_length, ih, Nat.mul_add]
  exact ⟨(φ.usedVariables.map fun v => φ.occurrenceCount v + 1).sum,
    (hsum φ.usedVariables).trans (two_mul _)⟩

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
