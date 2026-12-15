/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostGraphDataSizes
import CSLibExt.Computability.Complexity.PolynomialEncoding.StackDedupStepRun

/-!
# A common polynomial budget for graph assembly

The ring and wire counts depend only on the prepared-list and compact-name dimensions.
The vertex and edge indices are bounded by the cardinalities of their actual enumerations.
The resulting bound covers all generated words read by the component machines.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Computability MetaMathlibExt.BitstringEncoding Cslib.Logic.LegacyPL
open Cslib.Complexity.PolynomialEncoding.StackWords ClausePreparation

-- Uniform counts in the prepared list length, not the largest original variable.
def graphJunctionLimit (P : ℕ) : ℕ := P * (P * 6 + 1)
def graphWidthLimit (P : ℕ) : ℕ := P * (P * 6 + 2)
def graphLayerLimit (P : ℕ) : ℕ := graphWidthLimit P ^ 3

-- The common upper bound on both numbered index ranges.
def graphIndexLimit (P : ℕ) : ℕ :=
  5 * graphJunctionLimit P + P * 3 + (graphLayerLimit P + 3) * graphWidthLimit P + 1

-- A single bound dominates all required counts and bit-word lengths.
def graphSizeMajorant (P : ℕ) : ℕ :=
  let J := graphJunctionLimit P
  let Q := graphWidthLimit P
  let H := graphLayerLimit P
  let G := graphIndexLimit P
  P + (2 * J + P) + Q + H + G + P * (6 * (2 * G + 1)) + H * (4 * Q + 2) +
    G * (6 * G + 3) + (J * 64) * (12 * G + 15)

-- Limits for the graph blocks and their encodings.
structure GraphDataLimits {n : ℕ} (F : TriangleFormula n) (M : ℕ) : Prop where
  apex : GraphApexLimits F M M M M M M M
  ringEdges : 5 * (F.usedVariables.map F.ringSize).sum ≤ M
  edgeWord : (bitEncode F.numberedReduction.edgeRows).length ≤ M
  costWord : (bitEncode F.numberedReduction.costRows).length ≤ M

-- Bound all computed graph data from the two compact formula dimensions.
theorem graphDataLimits {n : ℕ} (F : TriangleFormula n) (P : ℕ) (hn : n ≤ P)
    (hc : F.length ≤ P) : GraphDataLimits F (graphSizeMajorant P) := by
  let J := graphJunctionLimit P
  let Q := graphWidthLimit P
  let H := graphLayerLimit P
  let G := graphIndexLimit P
  let M := graphSizeMajorant P
  have hu := F.usedVariables_length_le.trans hn
  have hJ : F.junctionCount ≤ J := F.junctionCount_le.trans
    (Nat.mul_le_mul hn (by omega))
  have hQ : F.apexPorts.length ≤ Q := F.apexPorts_length_le.trans
    (Nat.mul_le_mul hn (by omega))
  have hH : F.apexNetwork.schedule.length ≤ H := F.apexSchedule_length_le.trans
    (Nat.pow_le_pow_left hQ 3)
  have hOffsets : F.apexNetwork.schedule.length * (F.apexPorts.length - 1) ≤ H * Q :=
    Nat.mul_le_mul hH ((Nat.sub_le _ _).trans hQ)
  have hRing : F.ringVertexCount ≤ 3 * J := Nat.mul_le_mul_left 3 hJ
  have hG : F.apexOutputBase + F.apexPorts.length ≤ G := by
    change F.apexOutputBase + F.apexPorts.length ≤ 5 * J + P * 3 + (H + 3) * Q + 1
    rw [TriangleFormula.apexOutputBase, Nat.add_mul]
    omega
  have hv : F.reductionVertices.entries.length ≤ G := F.reductionVertices_length_eq.trans_le hG
  have hWire : (F.apexNetwork.schedule.length + 1) * F.apexPorts.length ≤ (H + 1) * Q :=
    Nat.mul_le_mul (Nat.add_le_add_right hH 1) hQ
  have he : F.reductionEdges.entries.length ≤ G := by
    change F.reductionEdges.entries.length ≤ 5 * J + P * 3 + (H + 3) * Q + 1
    rw [F.numberedEdgeCount_eq]
    simp only [Nat.add_mul] at hWire ⊢
    omega
  have hSizes : (ringCountsWord (F.usedVariables.map F.ringSize)).length ≤ 2 * J + P := by
    rw [ringCountsWord_length, List.length_map]
    have hSum : (F.usedVariables.map F.ringSize).sum ≤ J := hJ
    omega
  have hTerms := (F.clauseTerminalWord_length_le G hv).trans
    (Nat.mul_le_mul_right (6 * (2 * G + 1)) hc)
  have hSchedule := (switchRecordsWord_length_le F.apexNetwork.schedule).trans
    (Nat.mul_le_mul hH (show 4 * F.apexPorts.length + 2 ≤ 4 * Q + 2 by omega))
  have hEdges := F.edgeWord_length_le G hv he
  have hCosts := (F.costWord_length_le G hv he).trans
    (Nat.mul_le_mul_right (12 * G + 15) (Nat.mul_le_mul_right 64 hJ))
  have hSum : 5 * (F.usedVariables.map F.ringSize).sum ≤ 5 * J := Nat.mul_le_mul_left 5 hJ
  have hM : M = P + (2 * J + P) + Q + H + G + P * (6 * (2 * G + 1)) +
      H * (4 * Q + 2) + G * (6 * G + 3) + (J * 64) * (12 * G + 15) := rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    change _ ≤ M <;> rw [hM]
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have h : 5 * J ≤ G := by dsimp only [G, graphIndexLimit, J]; omega
    omega
  · omega
  · omega

private theorem flattenWord_length_le (ψ : CNF) :
    (bitEncode ψ.flatten).length ≤ (bitEncode ψ).length := by
  induction ψ with
  | nil => exact le_rfl
  | cons c ψ ih =>
    have h : bitEncode (c ++ ψ.flatten) = bitEncode c ++ bitEncode ψ.flatten := by
      simp only [enc_frames, List.map_append, List.flatMap_append]
    change (bitEncode (c ++ ψ.flatten)).length ≤ (delimit (bitEncode c) ++ bitEncode ψ).length
    rw [h, List.length_append, List.length_append, length_delimit]
    omega

-- Once the prepared-word length is bounded, every actual graph pass has its required bound.
theorem graphWholeLimits_of_prepared (φ : CNF) (hw : ∀ c ∈ φ, c.length ≤ 3) (P : ℕ)
    (hp : (bitEncode (prepareFormula φ)).length ≤ P) :
    GraphWholeLimits φ hw (graphSizeMajorant P) := by
  let ψ := prepareFormula φ
  let M := graphSizeMajorant P
  let F := prepareTriangles φ hw
  have hP : P ≤ M := by dsimp only [M, graphSizeMajorant]; omega
  have hOcc : (bitEncode (formulaNameList ψ)).length ≤ P := (nameWord_length_le ψ).trans hp
  have hNames : (bitEncode (occurringVars ψ)).length ≤ P := by
    have h := (dedupFrames_length_le (occurrenceWords ψ))
    rw [occurrenceWords_dedup ψ] at h
    change (((occurringVars ψ).map bitEncode).flatMap delimit).length ≤
      (((formulaNameList ψ).map bitEncode).flatMap delimit).length at h
    rw [← enc_frames, ← enc_frames] at h
    exact h.trans hOcc
  have hn : (occurringVars ψ).length ≤ P := by
    have h := frameCount_le ((occurringVars ψ).map bitEncode)
    rw [← enc_frames, List.length_map] at h
    exact h.trans hNames
  have hc : F.length ≤ P := by
    have h := frameCount_le (ψ.map bitEncode)
    rw [← enc_frames, List.length_map] at h
    rw [show F.length = ψ.length from prepareTriangles_length φ hw]
    exact h.trans hp
  have hData := graphDataLimits F P hn hc
  refine ⟨⟨hp.trans hP, ((flattenWord_length_le ψ).trans hp).trans hP, hOcc.trans hP,
    hNames.trans hP, hData.apex.sizeWord, hData.apex.clauseWord, hc.trans hP, ?_⟩,
    hData.apex, hData.ringEdges, hData.edgeWord, hData.costWord⟩
  exact F.reductionVertices_length_eq.trans_le hData.apex.vertices

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
