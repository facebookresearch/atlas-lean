/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostSpokeListMachine

/-!
# The entire spoke sweep is the graph's ordered spoke sublist

Each ring's available labels equal the indexed terminals in that variable's apex ports.
The input endpoints follow the same order, starting immediately after all ring vertices.
The complete machine thus preserves the graph's canonical edge numbers.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

open Machine

variable {n : ℕ} (φ : TriangleFormula n)

private theorem allSpokeLabels_suffix (pre rest : List φ.UsedVariable)
    (h : φ.usedVariables = pre ++ rest) :
    allSpokeLabels φ.clauseTerminalPayloads (3 * (pre.map φ.ringSize).sum) (rest.map φ.ringSize) =
      rest.flatMap φ.numberedRingSpokeLabels := by
  induction rest generalizing pre with
  | nil => rfl
  | cons v vs ih =>
    have hPrefix : φ.usedVariables = (pre ++ [v]) ++ vs := by simpa using h
    have hTail := ih (pre ++ [v]) hPrefix
    have hShift : 3 * ((pre ++ [v]).map φ.ringSize).sum =
        3 * (pre.map φ.ringSize).sum + 3 * φ.ringSize v := by
      simp [List.map_append, List.sum_append, Nat.mul_add]
    rw [hShift] at hTail
    simp only [List.map_cons, allSpokeLabels, List.flatMap_cons, hTail]
    rw [← φ.ringOffset_append pre vs v h, φ.spokeRingFree_numbered_eq]

private theorem map_get_finRange {α : Type*} (xs : List α) :
    (List.finRange xs.length).map xs.get = xs := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp

-- Whole-pass order, including the exact position of each terminal.
theorem allSpokeLabels_eq_apexLabels :
    allSpokeLabels φ.clauseTerminalPayloads 0 (φ.usedVariables.map φ.ringSize) =
      φ.apexPorts.map (fun p => φ.slotLabel (φ.apexSlot p)) := by
  have h := φ.allSpokeLabels_suffix [] φ.usedVariables rfl
  rw [List.map_nil, List.sum_nil, Nat.mul_zero] at h
  rw [h, apexPorts, List.map_flatMap]
  apply List.flatMap_congr
  intro v _
  rw [List.map_map]
  change (φ.apexSlots v).map (fun s => φ.slotLabel ⟨v, s⟩) =
    (List.finRange (φ.apexSlots v).length).map
      ((fun s => φ.slotLabel ⟨v, s⟩) ∘ (φ.apexSlots v).get)
  rw [← List.map_map, map_get_finRange]

-- The graph orders spoke rows by the same index that numbers input vertices.
def numberedSpokeRows : List (ℕ × ℕ) :=
  (List.finRange φ.apexPorts.length).map (fun i => φ.printedEdge (.inr (.inr (.inr (.inl i)))))

private theorem spokeRowsFrom_eq_map (b j : ℕ) (xs : List ℕ) :
    spokeRowsFrom b j xs =
      (List.finRange xs.length).map (fun i => (xs.get i, b + (j + i.val))) := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    simp only [spokeRowsFrom, List.length_cons, List.finRange_succ, List.map_cons, List.map_map, ih]
    congr 1
    apply List.map_congr_left
    intro i _
    have h : j + 1 + i.val = j + (i.val + 1) := by omega
    simp [Function.comp_apply, h]

-- The emitted canonical spoke block is the target's exact sublist.
theorem allSpokeRows_numbered_eq :
    spokeRowsFrom φ.ringVertexCount 0
      (allSpokeLabels φ.clauseTerminalPayloads 0 (φ.usedVariables.map φ.ringSize)) =
      φ.numberedSpokeRows := by
  rw [φ.allSpokeLabels_eq_apexLabels, spokeRowsFrom_eq_map]
  unfold numberedSpokeRows
  apply List.ext_getElem
  · simp
  · intro i ha hb
    have hi : i < φ.apexPorts.length := by
      simpa only [List.length_map, List.length_finRange] using hb
    let k : Fin φ.apexPorts.length := ⟨i, hi⟩
    let f (p : φ.ApexPort) := φ.slotLabel (φ.apexSlot p)
    have hi' : i < (φ.apexPorts.map f).length := by simpa only [List.length_map] using hi
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_map, Nat.zero_add]
    change ((φ.apexPorts.map f)[i]'hi', φ.ringVertexCount + i) =
      φ.printedEdge (.inr (.inr (.inr (.inl k))))
    rw [List.getElem_map]
    exact (φ.printedSpoke_eq k).symm

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords
open ClausePreparation

variable {K : Type} [DecidableEq K]

-- The initialized pass produces the numbered rows and the exact apex width.
theorem emitAllSpokeRows_run (l : Fin 20 ↪ K) (S : Store K) {n : ℕ} (φ : TriangleFormula n)
    (N L W : ℕ) (hN : φ.ringVertexCount ≤ N)
    (hr : SpokeListReady l S φ.clauseTerminalPayloads (φ.usedVariables.map φ.ringSize)
      0 φ.ringVertexCount 0 L W) :
    ∃ T, Works (emitSpokeList l) ((φ.usedVariables.length + 1) * spokeListStepBound N L W) S
        (some ((), T)) ∧ T (l 2) = cnt true φ.ringVertexCount ∧ T (l 19) = [] ∧
      T (l 4) = cnt true φ.apexPorts.length ∧
      T (l 6) = (bitEncode φ.numberedSpokeRows).reverse ++ S (l 6) ∧
      (∀ k, SpokeListOutside l k → T k = S k) := by
  have hb : 3 * (φ.usedVariables.map φ.ringSize).sum ≤ N := hN
  obtain ⟨T, hRun, hBase, hEnd, hCount, hRows, hFrame⟩ :=
    emitSpokeList_run l S _ _ 0 φ.ringVertexCount 0 N L W hr (by omega) hN (by omega)
  refine ⟨T, ?_, ?_, hEnd, ?_, ?_, hFrame⟩
  · simpa only [List.length_map] using hRun
  · simpa only [Nat.zero_add, TriangleFormula.ringVertexCount] using hBase
  · simpa only [φ.allSpokeLabels_eq_apexLabels, List.length_map, Nat.zero_add] using hCount
  · simpa only [φ.allSpokeRows_numbered_eq] using hRows

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
