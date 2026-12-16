/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostGraphEmitter
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostLoopBounds
import Mathlib.Tactic.GCongr

/-!
# Bounds on the generated graph words

All numerical indices are positions in finite enumerations. The encoded edge and cost lists
therefore have polynomial bit lengths. These bounds pay for the final reversals and framing;
the machine's earlier stages have their own actual step bounds.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

open Computability MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding.StackWords Machine

-- Sum a uniform bound on every fragment, including its delimiters.
theorem flatMap_length_le_uniform {α β : Type*} (xs : List α) (f : α → List β) (B : ℕ)
    (h : ∀ x ∈ xs, (f x).length ≤ B) : (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

-- The two scoped unary fields of each switch record are bounded by the wire count.
theorem switchRecordsWord_length_le {q : ℕ} (ps : List (Fin q × Fin q)) :
    (switchRecordsWord ps).length ≤ ps.length * (4 * q + 2) := by
  apply flatMap_length_le_uniform
  intro p _
  have h₁ := p.1.isLt
  have h₂ := p.2.isLt
  simp only [switchPairWord, List.length_append, length_delimit, cnt, List.length_replicate]
  omega

namespace ClausePreparation.TriangleFormula

variable {n : ℕ} (φ : TriangleFormula n)

-- The three original corners of every triangle are retained in the enumeration.
theorem corners_length : φ.corners.length = φ.length * 3 := by
  change ((List.finRange φ.length) ×ˢ List.finRange 3).length = _
  rw [List.length_product, List.length_finRange, List.length_finRange]

-- The clause membership word has two complete unary labels per corner.
theorem clauseTerminalWord_length_le (G : ℕ) (hG : φ.reductionVertices.entries.length ≤ G) :
    (φ.clauseTerminalPayloads.flatMap delimit).length ≤ φ.length * (6 * (2 * G + 1)) := by
  have hCount : φ.clauseTerminalPayloads.length = φ.length * 3 * 2 := by
    have h (qs : List φ.Corner) : (qs.flatMap (fun q => (List.finRange 2).map
        (fun i => cnt true (φ.slotLabel (φ.cornerSlot q i))))).length = qs.length * 2 := by
      induction qs with
      | nil => rfl
      | cons q qs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
          List.length_cons, Nat.succ_mul, ih]
        omega
    rw [clauseTerminalPayloads, h, φ.corners_length]
  have h := flatMap_length_le_uniform φ.clauseTerminalPayloads delimit (2 * G + 1) (by
    intro w hw
    obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
    have hs : φ.slotLabel (φ.cornerSlot q i) ≤ G :=
      (φ.reductionVertices.numbering (.inl (φ.terminalVertex (φ.cornerSlot q i)))).isLt.le.trans hG
    simp only [length_delimit, cnt, List.length_replicate]
    omega)
  rw [hCount, Nat.mul_assoc φ.length 3 2, Nat.mul_assoc] at h
  exact h

private theorem ringEdgeRows_length : φ.variableRingRows.length = 5 * φ.junctionCount := by
  have h (vs : List φ.UsedVariable) :
      (vs.flatMap (fun v => (ringEdgeEnumeration (φ.ringSize v)).entries.map
        (fun e => φ.printedEdge (φ.ringEdge v e)))).length = 5 * (vs.map φ.ringSize).sum := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, ringEdgeEnumeration_length,
        List.map_cons, List.sum_cons, Nat.mul_add, ih]
  exact h φ.usedVariables

-- The length accounts for ring, clause, wire, spoke and cap identities separately.
theorem numberedEdgeCount_eq : φ.reductionEdges.entries.length =
    5 * φ.junctionCount + φ.length * 3 +
      (φ.apexNetwork.schedule.length + 1) * φ.apexPorts.length +
      φ.apexPorts.length + φ.apexPorts.length / 2 := by
  have hLen : φ.numberedReduction.edgeRows.length = φ.reductionEdges.entries.length :=
    φ.numberedReduction.instanceData_edgeLength
  rw [← hLen, φ.edgeRows_eq_emittedBlocks, numberedClauseRows,
    φ.clauseBlocksRows_numbered_eq]
  have hWire : ((List.finRange (φ.apexNetwork.schedule.length + 1)).product
      (List.finRange φ.apexPorts.length)).length =
      (φ.apexNetwork.schedule.length + 1) * φ.apexPorts.length := by
    change ((List.finRange (φ.apexNetwork.schedule.length + 1)) ×ˢ
      List.finRange φ.apexPorts.length).length = _
    rw [List.length_product, List.length_finRange, List.length_finRange]
  simp only [List.length_append, φ.ringEdgeRows_length, List.length_map, φ.corners_length,
    numberedWireRows, hWire, List.length_finRange, numberedSpokeRows,
    numberedCapRows, capRows, List.length_range]

-- The vertex and edge indices bound the complete encoded edge-list field.
theorem edgeWord_length_le (G : ℕ) (hv : φ.reductionVertices.entries.length ≤ G)
    (he : φ.reductionEdges.entries.length ≤ G) :
    (bitEncode φ.numberedReduction.edgeRows).length ≤ G * (6 * G + 3) := by
  have hf (row : ℕ × ℕ) (hr : row ∈ φ.numberedReduction.edgeRows) :
      (delimit (bitEncode row)).length ≤ 6 * G + 3 := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    let a := (φ.numberedReduction.endpoint i).1
    let b := (φ.numberedReduction.endpoint i).2
    have ha := (encodeNat_length_le_value a.val).trans (a.isLt.le.trans hv)
    have hb := (encodeNat_length_le_value b.val).trans (b.isLt.le.trans hv)
    change (delimit (delimit (encodeNat a.val) ++ encodeNat b.val)).length ≤ _
    simp only [length_delimit, List.length_append]
    omega
  rw [enc_frames, List.flatMap_map]
  apply (flatMap_length_le_uniform _ _ _ hf).trans
  apply Nat.mul_le_mul_right
  have hLen : φ.numberedReduction.edgeRows.length = φ.reductionEdges.entries.length :=
    φ.numberedReduction.instanceData_edgeLength
  rw [hLen]
  exact he

-- The complete cost field has at most 64 candidate rows per junction, each with three labels.
theorem costWord_length_le (G : ℕ) (hv : φ.reductionVertices.entries.length ≤ G)
    (he : φ.reductionEdges.entries.length ≤ G) :
    (bitEncode φ.numberedReduction.costRows).length ≤ (φ.junctionCount * 64) * (12 * G + 15) := by
  have hFrame (a b c : ℕ) :
      (delimit (bitEncode ((a, b, c, 1, 1) : ℕ × ℕ × ℕ × ℕ × ℕ))).length =
        2 * ((2 * (encodeNat a).length + 1) + ((2 * (encodeNat b).length + 1) +
          ((2 * (encodeNat c).length + 1) +
            ((2 * (encodeNat 1).length + 1) + (encodeNat 1).length)))) + 1 := by
    have hPair {α : Type} [BitstringEncoding α] (k : ℕ) (w : α) :
        bitEncode (k, w) = delimit (encodeNat k) ++ bitEncode w := rfl
    simp only [hPair, MetaMathlibExt.BinaryNatEncoding.bitEncode_nat,
      length_delimit, List.length_append]
  have hf (row : ℕ × ℕ × ℕ × ℕ × ℕ) (hr : row ∈ φ.numberedReduction.costRows) :
      (delimit (bitEncode row)).length ≤ 12 * G + 15 := by
    unfold NumberedGraph.costRows at hr
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
    have hv' := (encodeNat_length_le_value p.1.val).trans (p.1.isLt.le.trans hv)
    have ha := (encodeNat_length_le_value p.2.1.val).trans (p.2.1.isLt.le.trans he)
    have hb := (encodeNat_length_le_value p.2.2.val).trans (p.2.2.isLt.le.trans he)
    have h1 := encodeNat_length_le_value 1
    rw [hFrame]
    omega
  rw [enc_frames, List.flatMap_map]
  apply (flatMap_length_le_uniform _ _ _ hf).trans
  exact Nat.mul_le_mul_right _ φ.reductionData_costRows_length_le

end ClausePreparation.TriangleFormula

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
