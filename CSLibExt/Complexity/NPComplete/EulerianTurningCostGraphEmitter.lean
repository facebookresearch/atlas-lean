/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostGraphPack
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostBitReduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.StackDedupStepRun

/-!
# Composing the full graph encoder on the prepared input

The nonempty branch runs every bounded edge and cost pass before the canonical tuple writer.
The empty branch writes the fixed yes-instance. Both branches are actual finite-control stack
programs. The numeric limits used in the run theorem are all in generated counts or bit lengths.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Logic.LegacyPL
open StackProgram.Code.Partial StackWords ClausePreparation

-- The mathematical encoding of an exactly prepared triangle formula.
def preparedGraphWord {n : ℕ} (F : TriangleFormula n) : List Bool :=
  if F.isEmpty then bitEncode emptyFormulaData else bitEncode F.reductionData

-- All resource requirements of the graph phase, with a common generated-size bound.
structure GraphWholeLimits (φ : CNF) (hw : ∀ c ∈ φ, c.length ≤ 3) (M : ℕ) : Prop where
  front : GraphFrontLimits φ hw M M M M
  apex : GraphApexLimits (prepareTriangles φ hw) M M M M M M M
  ringEdges : 5 * ((prepareTriangles φ hw).usedVariables.map
    (prepareTriangles φ hw).ringSize).sum ≤ M
  edgeWord : (bitEncode (prepareTriangles φ hw).numberedReduction.edgeRows).length ≤ M
  costWord : (bitEncode (prepareTriangles φ hw).numberedReduction.costRows).length ≤ M

-- Full nonempty graph emission, during which no raw variable number is used as a loop count.
noncomputable def emitGraphNonempty : GraphCode :=
  bind emitGraphFront fun _ => bind emitGraphWires fun _ => bind emitGraphSpokes fun _ =>
    bind emitGraphCaps fun _ => bind emitGraphCosts (fun _ => finishGraphTuple)

-- Emptiness is tested on the canonical prepared-list word, not on a decoded variable bound.
noncomputable def emitGraph : GraphCode :=
  bind (empty 15) fun done =>
    if done then pushWord 28 (bitEncode emptyFormulaData) else emitGraphNonempty

-- Charge every actual pass and the empty-case branch.
def graphNonemptyBound (M : ℕ) : ℕ :=
  graphFrontBound M M M M + (graphWiresBound M M M M M M + (graphSpokesBound M M M M +
    (graphCapsBound M M + (graphCostsBound M M M + graphPackingBound M M M))))

-- A uniform bound for either graph branch.
def emitGraphBound (M : ℕ) : ℕ := 2 + graphNonemptyBound M

-- All components compose at their exact computed stack addresses and encodings.
theorem emitGraphNonempty_run (φ : CNF) (hw : ∀ c ∈ φ, c.length ≤ 3) (M : ℕ)
    (h : GraphWholeLimits φ hw M) :
    ∃ T, Works emitGraphNonempty (graphNonemptyBound M) (graphInputStore graphPrepLayout φ)
      (some ((), T)) ∧ T 28 = bitEncode (prepareTriangles φ hw).reductionData := by
  let F := prepareTriangles φ hw
  obtain ⟨S, hs, hsReady⟩ := emitGraphFront_run φ hw M M M M h.front
  obtain ⟨A, ha, haReady⟩ := emitGraphWires_run S F M M M M M M M hsReady h.apex
  obtain ⟨B, hb, hbReady⟩ := emitGraphSpokes_run A F M M M M M M M haReady h.apex
  obtain ⟨C, hc, hcReady⟩ := emitGraphCaps_run B F M M M M M M M hbReady h.apex
  obtain ⟨D, hd, hdReady⟩ := emitGraphCosts_run C F M M M hcReady
    h.apex.count h.apex.sizeWord h.ringEdges
  obtain ⟨T, ht, htWord⟩ := finishGraphTuple_run D F M M M hdReady
    h.apex.vertices h.edgeWord h.costWord
  refine ⟨T, ?_, htWord⟩
  unfold emitGraphNonempty graphNonemptyBound
  exact bind_some hs (bind_some ha (bind_some hb (bind_some hc (bind_some hd ht))))

-- Preparation and compactification preserve the number of triangles.
theorem prepareTriangles_length (φ : CNF) (hw : ∀ c ∈ φ, c.length ≤ 3) :
    (prepareTriangles φ hw).length = (prepareFormula φ).length := by
  simp [prepareTriangles, triangleFormula, compactFormula]

private theorem list_empty_length {α : Type} (xs : List α) :
    xs.isEmpty = decide (xs.length = 0) := by cases xs <;> rfl

private theorem encodeList_isEmpty {α : Type} [BitstringEncoding α] (xs : List α) :
    (bitEncode xs).isEmpty = xs.isEmpty := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have hPos : 0 < (bitEncode (x :: xs)).length := by
      have h := frameCount_le ((x :: xs).map bitEncode)
      rw [← enc_frames] at h
      simp only [List.length_map, List.length_cons] at h
      omega
    rw [list_empty_length (bitEncode (x :: xs))]
    simp [hPos.ne']

-- Every well-marked input, including an empty prepared formula, has the exact output.
theorem emitGraph_run (φ : CNF) (hw : ∀ c ∈ φ, c.length ≤ 3) (M : ℕ)
    (h : GraphWholeLimits φ hw M) :
    ∃ T, Works emitGraph (emitGraphBound M) (graphInputStore graphPrepLayout φ) (some ((), T)) ∧
      T 28 = preparedGraphWord (prepareTriangles φ hw) := by
  let S := graphInputStore graphPrepLayout φ
  let F := prepareTriangles φ hw
  let Q := bitEncode emptyFormulaData
  let next (done : Bool) : GraphCode := if done then pushWord 28 Q else emitGraphNonempty
  have hS : S = setTwo (update (fun _ => []) 15 (bitEncode (prepareFormula φ))) 11 12
      (bitEncode (formulaNameList (prepareFormula φ)))
      (bitEncode (occurringVars (prepareFormula φ))) := rfl
  have h15 : S 15 = bitEncode (prepareFormula φ) := by rw [hS]; simp [setTwo]
  have hEmpty : (S 15).isEmpty = F.isEmpty := by
    rw [h15, encodeList_isEmpty, list_empty_length (prepareFormula φ), list_empty_length F,
      prepareTriangles_length]
  have hCheck := empty_run 15 S
  rw [hEmpty] at hCheck
  by_cases hF : F.isEmpty = true
  · let T := update S 28 Q
    have hPush := pushWord_run 28 Q S
    have h28 : S 28 = [] := graphInputStore_empty φ 28 (by decide) (by decide) (by decide)
    rw [h28, List.append_nil] at hPush
    have hNext : Works (next F.isEmpty) 1 S (some ((), T)) := by
      simpa only [next, hF, ite_true] using hPush
    have hRun := bind_some (q := next) hCheck hNext
    refine ⟨T, hRun.mono (by dsimp only [emitGraphBound]; omega), ?_⟩
    change T 28 = preparedGraphWord F
    unfold preparedGraphWord
    rw [ite_eq_left hF]
    exact update_self _ _ _
  · obtain ⟨T, hRun, hWord⟩ := emitGraphNonempty_run φ hw M h
    have hNext : Works (next F.isEmpty) (graphNonemptyBound M) S (some ((), T)) := by
      simpa only [next, ite_eq_right hF] using hRun
    have h := bind_some (q := next) hCheck hNext
    refine ⟨T, h.mono (by dsimp only [emitGraphBound]; omega), ?_⟩
    change T 28 = preparedGraphWord F
    unfold preparedGraphWord
    rw [ite_eq_right hF]
    exact hWord

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
