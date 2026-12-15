/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostLayerWireMachine
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRailRows

/-!
# Exact numbered labels for the wire-edge traversal

A gap increments layer and edge positions independently. Each boundary uses its own consecutive
vertex block, and each interior endpoint uses the retained rank of its layer's representative.
The resulting ordered pair points toward the outputs, matching the canonical edge orientation.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

variable {n : ℕ} (φ : TriangleFormula n)

/-- The graph label computed from one switch pair and the running layer base. -/
theorem reductionLayerWire_numbering (k : Fin φ.apexNetwork.schedule.length)
    (w : Fin φ.apexPorts.length) :
    (φ.reductionVertices.numbering (.inr (φ.apexNetwork.layer k w))).val =
      Machine.layerWireLabel (φ.ringVertexCount + φ.apexPorts.length +
        k.val * (φ.apexPorts.length - 1)) (φ.apexNetwork.schedule.get k).1.val
        (φ.apexNetwork.schedule.get k).2.val w.val := by
  let r : φ.apexNetwork.LayerVertex := ⟨(k, φ.apexNetwork.representative k w),
    φ.apexNetwork.representative_ne_second k w⟩
  change (φ.reductionVertices.numbering (.inr (.inr (.inl r)))).val = _
  rw [φ.reductionLayer_numbering]
  have hr : (φ.layerEnumeration.numbering r).val = k.val * (φ.apexPorts.length - 1) +
      retainedWireRank (φ.apexNetwork.schedule.get k).2.val
        (φ.apexNetwork.representative k w).val := φ.apexNetwork.orderedLayerVertices_numbering r
  rw [hr]
  have he : (φ.apexNetwork.representative k w).val = Machine.representativeWire
      (φ.apexNetwork.schedule.get k).1.val (φ.apexNetwork.schedule.get k).2.val w.val := by
    unfold SwitchNetwork.representative Machine.representativeWire
    by_cases h : w = (φ.apexNetwork.schedule.get k).2
    · rw [ite_eq_left h, ite_eq_left (congrArg Fin.val h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (Fin.ext h'))]
  rw [he]
  unfold Machine.layerWireLabel
  omega

/-- The numeric label on the input side of a gap. -/
def gapLeftLabel (e : φ.apexNetwork.Edge) : ℕ :=
  if h : e.1.val = 0 then φ.ringVertexCount + e.2.val else
    let k : Fin φ.apexNetwork.schedule.length := ⟨e.1.val - 1, by have := e.1.isLt; omega⟩
    Machine.layerWireLabel (φ.ringVertexCount + φ.apexPorts.length +
      k.val * (φ.apexPorts.length - 1)) (φ.apexNetwork.schedule.get k).1.val
      (φ.apexNetwork.schedule.get k).2.val e.2.val

/-- The numeric label on the output side of a gap. -/
def gapRightLabel (e : φ.apexNetwork.Edge) : ℕ :=
  if h : e.1.val < φ.apexNetwork.schedule.length then
    let k : Fin φ.apexNetwork.schedule.length := ⟨e.1.val, h⟩
    Machine.layerWireLabel (φ.ringVertexCount + φ.apexPorts.length +
      k.val * (φ.apexPorts.length - 1)) (φ.apexNetwork.schedule.get k).1.val
      (φ.apexNetwork.schedule.get k).2.val e.2.val
  else φ.apexOutputBase + e.2.val

/-- Wire rows preserve both the graph's orientation and its layer representatives. -/
theorem printedWire_eq (e : φ.apexNetwork.Edge) :
    φ.printedEdge (.inr (.inr (.inl e))) = (φ.gapLeftLabel e, φ.gapRightLabel e) := by
  change ((φ.reductionVertices.numbering (.inr (φ.apexNetwork.inputEnd e))).val,
    (φ.reductionVertices.numbering (.inr (φ.apexNetwork.outputEnd e))).val) = _
  apply Prod.ext
  · change (φ.reductionVertices.numbering (.inr (φ.apexNetwork.inputEnd e))).val = φ.gapLeftLabel e
    by_cases h : e.1.val = 0
    · simpa only [SwitchNetwork.inputEnd, gapLeftLabel, dite_eq_left h] using
        φ.reductionInput_numbering e.2
    · simpa only [SwitchNetwork.inputEnd, gapLeftLabel, dite_eq_right h] using
        φ.reductionLayerWire_numbering ⟨e.1.val - 1, by have := e.1.isLt; omega⟩ e.2
  · change (φ.reductionVertices.numbering (.inr (φ.apexNetwork.outputEnd e))).val =
      φ.gapRightLabel e
    by_cases h : e.1.val < φ.apexNetwork.schedule.length
    · simpa only [SwitchNetwork.outputEnd, gapRightLabel, dite_eq_left h] using
        φ.reductionLayerWire_numbering ⟨e.1.val, h⟩ e.2
    · simpa only [SwitchNetwork.outputEnd, gapRightLabel, dite_eq_right h] using
        φ.reductionOutput_numbering e.2

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
