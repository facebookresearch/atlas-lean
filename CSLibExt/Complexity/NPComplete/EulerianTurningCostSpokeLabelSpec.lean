/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostClauseBlockSpec
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostApexNumbering

/-!
# Spoke labels from the complement of the clause-terminal stream

The already generated clause labels can serve as a read-only membership table. Visit each
ring's cyclic slots, not its dense terminal labels in numerical order. Exactly the unoccupied
slots give the apex ports. Their list positions determine the other endpoints of the spokes.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program

variable {n : ℕ} (φ : TriangleFormula n)

/-- The numeric label of a ring terminal addressed by its cyclic slot. -/
def slotLabel (s : φ.TerminalSlot) : ℕ :=
  (φ.reductionVertices.numbering (.inl (φ.terminalVertex s))).val

/-- The two clauses fields are retained as read-only unary words. -/
def clauseTerminalPayloads : List (List Bool) := φ.corners.flatMap fun q =>
  (List.finRange 2).map (fun i => cnt true (φ.slotLabel (φ.cornerSlot q i)))

/-- The earlier literal traversal writes this exact membership table. -/
theorem clauseTerminalPayloads_word : φ.clauseTerminalPayloads.flatMap delimit =
    (φ.corners.map φ.numberedCornerWord).flatten := by
  change (φ.corners.flatMap _).flatMap delimit = φ.corners.flatMap φ.numberedCornerWord
  rw [List.flatMap_assoc]
  apply List.flatMap_congr
  intro q _
  let a := delimit (cnt true (φ.slotLabel (φ.cornerSlot q 0)))
  let b := delimit (cnt true (φ.slotLabel (φ.cornerSlot q 1)))
  change a ++ (b ++ []) = a ++ b
  rw [List.append_nil]

/-- A label occurs in the table exactly when its slot is attached to a clause half-edge. -/
theorem slotLabel_mem_clauseTerminalPayloads (v : φ.UsedVariable)
    (s : Fin (4 * φ.occurrenceCount v + 2)) :
    cnt true (φ.slotLabel ⟨v, s⟩) ∈ φ.clauseTerminalPayloads ↔ s ∈ φ.clauseSlots v := by
  let p : φ.TerminalSlot := ⟨v, s⟩
  have hSlots {a b : φ.TerminalSlot} (h : φ.slotLabel a = φ.slotLabel b) : a = b :=
    φ.terminalVertex_injective (Sum.inl.inj (φ.reductionVertices.numbering.injective (Fin.ext h)))
  constructor
  · intro h
    obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp h
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hq
    have hlen := congrArg List.length hi
    simp only [cnt, List.length_replicate] at hlen
    have h : φ.cornerSlot q i = p := hSlots hlen
    change p.2 ∈ φ.clauseSlots p.1
    rw [← h]
    exact φ.cornerSlot_mem_clauseSlots q i
  · intro hs
    rcases φ.terminalVertex_clause_or_apex p with ⟨q, i, h⟩ | ⟨a, h⟩
    · have he : φ.cornerSlot q i = p := φ.terminalVertex_injective h
      have hq : q ∈ φ.corners := List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩
      exact List.mem_flatMap.mpr ⟨q, hq,
        List.mem_map.mpr ⟨i, List.mem_finRange i, by rw [he]⟩⟩
    · have he : φ.apexSlot a = p := φ.terminalVertex_injective h
      have hm : (φ.apexSlot a).2 ∈ φ.apexSlots (φ.apexSlot a).1 := List.get_mem _ _
      rw [he] at hm
      exact ((φ.mem_apexSlots v s).mp hm hs).elim

/-- The wire count is the sum of each ring size plus one per used variable. -/
theorem apexPorts_length_eq_ringSum : φ.apexPorts.length =
    (φ.usedVariables.map φ.ringSize).sum + φ.usedVariables.length := by
  have h (vs : List φ.UsedVariable) :
      (vs.flatMap (fun v => (List.finRange (φ.apexSlots v).length).map
        (fun i => (⟨v, i⟩ : φ.ApexPort)))).length = (vs.map φ.ringSize).sum + vs.length := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
        List.map_cons, List.sum_cons, List.length_cons, ih, φ.apexSlots_length, ringSize]
      omega
  exact h φ.usedVariables

/-- The numbered spoke uses the slot selected by the ordered complement and its exact index. -/
theorem printedSpoke_eq (i : Fin φ.apexPorts.length) :
    φ.printedEdge (.inr (.inr (.inr (.inl i)))) =
      (φ.slotLabel (φ.apexSlot (φ.apexPorts.get i)), φ.ringVertexCount + i.val) := by
  change ((φ.reductionVertices.numbering (.inl (φ.apexTerminal (φ.apexPorts.get i)))).val,
    (φ.reductionVertices.numbering (.inr (.inl i))).val) = _
  rw [φ.reductionInput_numbering]
  rfl

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
