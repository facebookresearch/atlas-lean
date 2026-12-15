/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostWireChainRows

/-!
# Matching the full wire traversal to the numbered reduction

The recursive gap scan visits the exact gap-then-wire edge order. The first and last
addresses are genuine input and output labels because the artificial switch is out of range.
Every interior address uses the original switch schedule and retained prefix count.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

/-- The recursive address sequence in increasing gap order. -/
theorem chainAddresses_eq_finRange {q : ℕ} (left : LayerAddress) (base stride : ℕ)
    (ps : List (Fin q × Fin q)) : chainAddresses left base stride ps =
      (List.finRange (ps.length + 1)).map (fun g =>
        (chainLeftAt left base stride ps g.val, chainRightAt base stride ps g.val)) := by
  apply List.ext_getElem
  · simp
  · intro i ha hb
    simp only [List.getElem_map, List.getElem_finRange]
    exact chainAddresses_getElem left base stride ps i ha

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

open Machine

variable {n : ℕ} (φ : TriangleFormula n)

/-- The starting address at the input boundary. -/
def wireInitialLeft : LayerAddress := (φ.ringVertexCount, φ.apexPorts.length, φ.apexPorts.length)

/-- The first right base is the first vertex after the input block. -/
def wireInitialRightBase : ℕ := φ.ringVertexCount + φ.apexPorts.length

/-- Each interior layer contributes one fewer vertex than wires. -/
def wireStride : ℕ := φ.apexPorts.length - 1

/-- The final base left by the wire scan is exactly the graph's output offset. -/
theorem wireFinalBase_eq :
    φ.wireInitialRightBase + φ.apexNetwork.schedule.length * φ.wireStride = φ.apexOutputBase := rfl

/-- The address to the left of a gap computes the graph's actual input-side label. -/
theorem chainLeft_label_eq (e : φ.apexNetwork.Edge) :
    (chainLeftAt φ.wireInitialLeft φ.wireInitialRightBase φ.wireStride φ.apexNetwork.schedule
      e.1.val).label e.2.val = φ.gapLeftLabel e := by
  by_cases h : e.1.val = 0
  · rw [h, chainLeftAt]
    unfold LayerAddress.label wireInitialLeft
    simpa only [gapLeftLabel, dite_eq_left h] using
      layerWireLabel_boundary φ.ringVertexCount e.2.isLt
  · let j := e.1.val - 1
    have hj : j < φ.apexNetwork.schedule.length := by
      have := e.1.isLt
      dsimp [j]
      omega
    have he : e.1.val = j + 1 := by dsimp only [j]; omega
    have hAddr : chainLeftAt φ.wireInitialLeft φ.wireInitialRightBase φ.wireStride
        φ.apexNetwork.schedule e.1.val =
        (φ.wireInitialRightBase + j * φ.wireStride,
          (φ.apexNetwork.schedule.get ⟨j, hj⟩).1.val,
          (φ.apexNetwork.schedule.get ⟨j, hj⟩).2.val) := by
      rw [he, chainLeftAt, chainRightAt, List.getElem?_eq_getElem hj]
      rfl
    rw [hAddr, gapLeftLabel, dite_eq_right h]
    rfl

/-- The address to the right of a gap computes the graph's actual output-side label. -/
theorem chainRight_label_eq (e : φ.apexNetwork.Edge) :
    (chainRightAt φ.wireInitialRightBase φ.wireStride φ.apexNetwork.schedule e.1.val).label
      e.2.val = φ.gapRightLabel e := by
  by_cases h : e.1.val < φ.apexNetwork.schedule.length
  · rw [chainRightAt, List.getElem?_eq_getElem h, gapRightLabel, dite_eq_left h]
    rfl
  · have hle : φ.apexNetwork.schedule.length ≤ e.1.val := Nat.le_of_not_gt h
    have he : e.1.val = φ.apexNetwork.schedule.length := by have := e.1.isLt; omega
    unfold chainRightAt
    rw [List.getElem?_eq_none hle]
    change layerWireLabel (φ.wireInitialRightBase + e.1.val * φ.wireStride)
      φ.apexPorts.length φ.apexPorts.length e.2.val = φ.gapRightLabel e
    rw [layerWireLabel_boundary _ e.2.isLt, gapRightLabel, dite_eq_right h, he,
      φ.wireFinalBase_eq]

/-- The canonical wire sublist preserves every wire and gap identity in order. -/
def numberedWireRows : List (ℕ × ℕ) :=
  ((List.finRange (φ.apexNetwork.schedule.length + 1)).product
    (List.finRange φ.apexPorts.length)).map (fun e => φ.printedEdge (.inr (.inr (.inl e))))

/-- The recursive scan emits exactly the canonical wire sublist. -/
theorem wireChainRows_numbered_eq :
    wireChainRows φ.wireInitialLeft φ.wireInitialRightBase φ.wireStride φ.apexNetwork.schedule =
      φ.numberedWireRows := by
  have hr (q : ℕ) : (List.finRange q).map Fin.val = List.range q := by
    apply List.ext_getElem
    · simp
    · intro i _ _; simp
  unfold wireChainRows
  rw [chainAddresses_eq_finRange, List.flatMap_map]
  change _ = ((List.finRange (φ.apexNetwork.schedule.length + 1)).flatMap (fun g =>
    (List.finRange φ.apexPorts.length).map (fun w => (g, w)))).map _
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro g _
  unfold gapWireRows
  rw [← hr φ.apexPorts.length, List.map_map, List.map_map]
  apply List.map_congr_left
  intro w _
  change ((chainLeftAt φ.wireInitialLeft φ.wireInitialRightBase φ.wireStride
    φ.apexNetwork.schedule g.val).label w.val,
    (chainRightAt φ.wireInitialRightBase φ.wireStride φ.apexNetwork.schedule g.val).label w.val) =
    φ.printedEdge (.inr (.inr (.inl (g, w))))
  rw [φ.printedWire_eq (g, w), ← φ.chainLeft_label_eq (g, w), ← φ.chainRight_label_eq (g, w)]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
