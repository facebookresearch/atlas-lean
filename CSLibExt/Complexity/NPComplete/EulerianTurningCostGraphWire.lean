/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostGraphFront
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostAllWireRows
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostSwitchScheduleMachine
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostWireCountMachine
import Mathlib.Tactic.GCongr

/-!
# The exact width, schedule, and wire phase

Compute the width from the ring-size frames. Generate the fixed switch word and consume it
in order, producing every numbered wire edge and the exact starting number for output vertices.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords ClausePreparation

-- Bounds on generated values, independent of the input names' numeric sizes.
structure GraphApexLimits {n : ℕ} (φ : TriangleFormula n) (P W C Q H G L : ℕ) : Prop where
  count : φ.usedVariables.length ≤ P
  sizeWord : (ringCountsWord (φ.usedVariables.map φ.ringSize)).length ≤ W
  clauseWord : (φ.clauseTerminalPayloads.flatMap delimit).length ≤ C
  width : φ.apexPorts.length ≤ Q
  layers : φ.apexNetwork.schedule.length ≤ H
  vertices : φ.apexOutputBase + φ.apexPorts.length ≤ G
  scheduleWord : (switchRecordsWord φ.apexNetwork.schedule).length ≤ L

-- Emit the size-derived width and the schedule in their reserved stacks.
noncomputable def prepareGraphSchedule : GraphCode :=
  bind (copy 17 85 88) fun _ =>
    bind (wireCountProgram graphWidthLayout) (fun _ => prepareSwitchSchedule graphScheduleLayout)

-- The upper bound charges the size-word copy, width scan, and complete schedule generation.
def graphScheduleBound (P W Q : ℕ) : ℕ := 2 * W + 2 + (P + 1) * (2 * W + 7) + switchScheduleBound Q

-- The exact schedule and width are the only persistent changes.
theorem prepareGraphSchedule_run {n : ℕ} (S : GraphStore) (φ : TriangleFormula n)
    (P W C Q H G L : ℕ) (hs : GraphFrontOutput S φ) (hb : GraphApexLimits φ P W C Q H G L) :
    Works prepareGraphSchedule (graphScheduleBound P W Q) S
      (some ((), setTwo S 21 22 (cnt true φ.apexPorts.length)
        (switchRecordsWord φ.apexNetwork.schedule))) := by
  let A := update S 85 (ringCountsWord (φ.usedVariables.map φ.ringSize))
  let B := update S 21 (cnt true φ.apexPorts.length)
  have hCopy := copy_empty_run 17 85 88 (by decide) (by decide) (by decide) S
    (hs.fresh 85 (by decide) (by decide)) (hs.fresh 88 (by decide) (by decide))
  rw [hs.sizeWord] at hCopy
  have ha0 : A (graphWidthLayout 0) = ringCountsWord (φ.usedVariables.map φ.ringSize) :=
    update_self _ _ _
  have ha1 : A (graphWidthLayout 1) = [] := by
    change A 86 = []; simp [A, hs.fresh 86 (by decide) (by decide)]
  have ha2 : A (graphWidthLayout 2) = [] := by
    change A 87 = []; simp [A, hs.fresh 87 (by decide) (by decide)]
  have ha3 : A (graphWidthLayout 3) = cnt true 0 := by
    change A 21 = []; simp [A, hs.fresh 21 (by decide) (by decide)]
  have hCount := wireCountProgram_run graphWidthLayout A (φ.usedVariables.map φ.ringSize) 0 W
    ha0 (ha0 ▸ hb.sizeWord) ha1 ha2 ha3
  have hB : setTwo A (graphWidthLayout 0) (graphWidthLayout 3) []
      (cnt true (0 + (φ.usedVariables.map φ.ringSize).sum +
        (φ.usedVariables.map φ.ringSize).length)) = B := by
    change update (update A 85 []) 21 _ = B
    simp only [A, B, update_idem, ← hs.fresh 85 (by decide) (by decide), update_eq_self,
      Nat.zero_add, List.length_map, ← φ.apexPorts_length_eq_ringSum]
  rw [hB, List.length_map] at hCount
  have hb0 : B (graphScheduleLayout 0) = cnt true φ.apexPorts.length := update_self _ _ _
  have hbWork (i : Fin 13) (hi : i ≠ 0) : B (graphScheduleLayout i) = [] := by
    have hf : ∀ i : Fin 13, i ≠ 0 → 21 ≤ (graphScheduleLayout i).val ∧
        graphScheduleLayout i ≠ 50 ∧ graphScheduleLayout i ≠ 21 := by decide
    obtain ⟨hlo, h50, h21⟩ := hf i hi
    exact (update_of_ne h21 _ _).trans (hs.fresh _ hlo h50)
  have hSchedule := prepareSwitchSchedule_run graphScheduleLayout B φ.apexPorts.length hb0 hbWork
  have hSchedWord : switchScheduleWord φ.apexPorts.length =
      switchRecordsWord φ.apexNetwork.schedule := rfl
  rw [hSchedWord] at hSchedule
  have hRun := bind_some (q := fun _ => bind (wireCountProgram graphWidthLayout)
    (fun _ => prepareSwitchSchedule graphScheduleLayout)) hCopy
      (bind_some (q := fun _ => prepareSwitchSchedule graphScheduleLayout) hCount hSchedule)
  have hCountTime := Nat.mul_le_mul_right (2 * W + 7) (Nat.add_le_add_right hb.count 1)
  have hSchTime : switchScheduleBound φ.apexPorts.length ≤ switchScheduleBound Q := by
    dsimp only [switchScheduleBound]
    have hWidth := hb.width
    gcongr
  have hSize := hb.sizeWord
  exact hRun.mono (by dsimp only [graphScheduleBound]; omega)

-- At this point the wire pass has produced the output base and appended its edge block.
structure GraphWireOutput {n : ℕ} (S : GraphStore) (φ : TriangleFormula n) : Prop where
  sizeWord : S 17 = ringCountsWord (φ.usedVariables.map φ.ringSize)
  ringCount : S 18 = cnt true φ.ringVertexCount
  edgeWord : S 19 = (bitEncode (φ.variableRingRows ++ φ.numberedClauseRows ++
    φ.numberedWireRows)).reverse
  clauseTable : S 20 = φ.clauseTerminalPayloads.flatMap delimit
  width : S 21 = cnt true φ.apexPorts.length
  outputBase : S 23 = cnt true φ.apexOutputBase
  fresh : ∀ k : GraphReg, (24 ≤ k.val ∧ k.val ≤ 28) ∨ 119 ≤ k.val → S k = []

-- Compute and consume the schedule, with the ring count copied into the wire layout.
noncomputable def emitGraphWires : GraphCode :=
  bind prepareGraphSchedule fun _ => bind (copy 18 100 118) fun _ => emitAllWireRows graphWireLayout

-- The copied ring count is bounded by the final vertex count.
def graphWiresBound (P W Q H G L : ℕ) : ℕ :=
  graphScheduleBound P W Q + 2 * G + 2 + allWireRowsBound G Q H G L

-- The entire wire phase preserves the live front values and supplies the precise numbered rows.
theorem emitGraphWires_run {n : ℕ} (S : GraphStore) (φ : TriangleFormula n)
    (P W C Q H G L : ℕ) (hs : GraphFrontOutput S φ) (hb : GraphApexLimits φ P W C Q H G L) :
    ∃ T, Works emitGraphWires (graphWiresBound P W Q H G L) S (some ((), T)) ∧
      GraphWireOutput T φ := by
  let A := setTwo S 21 22 (cnt true φ.apexPorts.length)
    (switchRecordsWord φ.apexNetwork.schedule)
  let B := update A 100 (cnt true φ.ringVertexCount)
  have hSched := prepareGraphSchedule_run S φ P W C Q H G L hs hb
  have ha (k : GraphReg) (h21 : k ≠ 21) (h22 : k ≠ 22) : A k = S k := by
    simp only [A, setTwo, update_of_ne h21, update_of_ne h22]
  have hCopy := copy_empty_run 18 100 118 (by decide) (by decide) (by decide) A
    ((ha 100 (by decide) (by decide)).trans (hs.fresh 100 (by decide) (by decide)))
    ((ha 118 (by decide) (by decide)).trans (hs.fresh 118 (by decide) (by decide)))
  have ha18 := (ha 18 (by decide) (by decide)).trans hs.ringCount
  rw [ha18] at hCopy
  have hb' (k : GraphReg) (h21 : k ≠ 21) (h22 : k ≠ 22) (h100 : k ≠ 100) : B k = S k :=
    (update_of_ne h100 _ _).trans (ha k h21 h22)
  have hIn : WireChainInput graphWireLayout B φ.ringVertexCount φ.apexNetwork.schedule := by
    refine ⟨update_self _ _ _, ?_, ?_, ?_⟩
    · change B 21 = _; simp [B, A, setTwo]
    · change B 22 = _; simp [B, A, setTwo]
    · intro i h0 h15 h19 h20
      have hf : 21 ≤ (graphWireLayout i).val ∧ graphWireLayout i ≠ 50 ∧
          graphWireLayout i ≠ 21 ∧ graphWireLayout i ≠ 22 ∧ graphWireLayout i ≠ 100 := by
        fin_cases i <;> first | contradiction | decide
      obtain ⟨hlo, h50, h21, h22, h100⟩ := hf
      exact (hb' _ h21 h22 h100).trans (hs.fresh _ hlo h50)
  have hV := hb.vertices
  have hQ := hb.width
  have hR : φ.ringVertexCount ≤ G := by
    unfold TriangleFormula.apexOutputBase at hV
    omega
  obtain ⟨T, hWire, htBase, _htEnd, _htScratch, htRows, htFrame⟩ :=
    emitAllWireRows_run graphWireLayout B φ G L hIn (by omega) (by omega)
      (hIn.scheduleWord ▸ hb.scheduleWord)
  have hRun := bind_some (q := fun _ => bind (copy 18 100 118)
    (fun _ => emitAllWireRows graphWireLayout)) hSched
      (bind_some (q := fun _ => emitAllWireRows graphWireLayout) hCopy hWire)
  have hWireTime : allWireRowsBound φ.ringVertexCount φ.apexPorts.length
      φ.apexNetwork.schedule.length G L ≤ allWireRowsBound G Q H G L := by
    unfold allWireRowsBound interiorGapBound loadedGapBound
    have := hb.layers
    gcongr
  have hSmall (k : GraphReg) (hk : k.val < 19 ∨ k = 20 ∨ k = 21 ∨
      (24 ≤ k.val ∧ k.val ≤ 28) ∨ 119 ≤ k.val) : T k = B k := by
    have hn (a : GraphReg) (ha : a.val = 19 ∨ a.val = 22 ∨ a.val = 23 ∨
        (100 ≤ a.val ∧ a.val ≤ 104) ∨ a.val = 117) : k ≠ a := by
      intro h
      have hv := congrArg Fin.val h
      rcases hk with h | rfl | rfl | h | h <;> omega
    apply htFrame k
    refine ⟨?_, hn 19 (by decide), hn 22 (by decide), hn 117 (by decide)⟩
    intro i
    apply hn
    fin_cases i <;> decide
  have hKeep (k : GraphReg) (hk : k.val < 19 ∨ k = 20) : T k = S k := by
    refine (hSmall k (hk.elim Or.inl (fun h => Or.inr (Or.inl h)))).trans ?_
    have hn (i : GraphReg) (hi : 21 ≤ i.val) : k ≠ i := fun e => by
      have hv := congrArg Fin.val e
      rcases hk with h | rfl <;> omega
    exact hb' k (hn 21 (by decide)) (hn 22 (by decide)) (hn 100 (by decide))
  refine ⟨T, hRun.mono ?_, ⟨(hKeep 17 (by decide)).trans hs.sizeWord,
    (hKeep 18 (by decide)).trans hs.ringCount, ?_, (hKeep 20 (by decide)).trans hs.clauseTable,
    (hSmall 21 (by decide)).trans hIn.widthWord, htBase, ?_⟩⟩
  · simp only [graphWiresBound, cnt, List.length_replicate]
    omega
  · change T 19 = (bitEncode φ.numberedWireRows).reverse ++ B 19 at htRows
    rw [hb' 19 (by decide) (by decide) (by decide), hs.edgeWord] at htRows
    simpa only [encodeEdgeRows_append, List.reverse_append] using htRows
  · intro k hk
    have hLo : 24 ≤ k.val := hk.elim And.left (fun h => by omega)
    have hn (i : GraphReg) (hi : i.val < 24 ∨ i.val = 50 ∨ i.val = 100) : k ≠ i := by
      intro h
      have hv := congrArg Fin.val h
      rcases hk with h | h <;> omega
    exact (hSmall k (Or.inr (Or.inr (Or.inr hk)))).trans
      ((hb' k (hn 21 (by decide)) (hn 22 (by decide)) (hn 100 (by decide))).trans
        (hs.fresh _ (by omega) (hn 50 (by decide))))

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
