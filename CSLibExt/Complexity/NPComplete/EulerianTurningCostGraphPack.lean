/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostGraphBackEdges
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostCostListSpec
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostTupleMachine

/-!
# Completing the cost word and packaging the graph

The cost phase consumes its own ring-size cursor, retaining the already emitted edge word.
The final phase computes the exact vertex count from the wire base and width. It then restores
both lists to forward order and frames all fields in the canonical turning-cost encoding.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords ClausePreparation

-- The fresh registers used by the final packing phase.
def graphPackWork : List GraphReg := [24, 26, 27, 28, 168, 169, 170]

-- The complete actual output of the edge and cost writers is ready to frame.
structure GraphPackInput {n : ℕ} (S : GraphStore) (φ : TriangleFormula n) : Prop where
  edgeWord : S 19 = (bitEncode φ.numberedReduction.edgeRows).reverse
  width : S 21 = cnt true φ.apexPorts.length
  outputBase : S 23 = cnt true φ.apexOutputBase
  costWord : S 25 = (bitEncode φ.numberedReduction.costRows).reverse
  fresh : ∀ k ∈ graphPackWork, S k = []

-- The unit numerator and denominator use the same fixed one mark.
noncomputable def emitGraphCosts : GraphCode :=
  bind (copy 17 166 167) fun _ =>
    bind (pushWord 152 [true]) (fun _ => emitCostList graphCostLayout)

-- Charge the size-word copy, initializing the unit count, and each cost visit.
def graphCostsBound (P W G : ℕ) : ℕ := 2 * W + 3 + (P + 1) * costListStepBound G W

-- The complete bounded cost run with the original numbered edge list unchanged.
theorem emitGraphCosts_run {n : ℕ} (S : GraphStore) (φ : TriangleFormula n)
    (P W G : ℕ) (hs : GraphEdgeOutput S φ) (hc : φ.usedVariables.length ≤ P)
    (hw : (ringCountsWord (φ.usedVariables.map φ.ringSize)).length ≤ W)
    (he : 5 * (φ.usedVariables.map φ.ringSize).sum ≤ G) :
    ∃ T, Works emitGraphCosts (graphCostsBound P W G) S (some ((), T)) ∧ GraphPackInput T φ := by
  let sizes := ringCountsWord (φ.usedVariables.map φ.ringSize)
  let A := update S 166 sizes
  let B := update A 152 [true]
  have hCopy := copy_empty_run 17 166 167 (by decide) (by decide) (by decide) S
    (hs.fresh 166 (by decide)) (hs.fresh 167 (by decide))
  rw [hs.sizeWord] at hCopy
  have ha152 : A 152 = [] := by simp [A, hs.fresh 152 (by decide)]
  have hOne := pushWord_run 152 [true] A
  rw [ha152, List.append_nil] at hOne
  have hb (k : GraphReg) (h152 : k ≠ 152) (h166 : k ≠ 166) : B k = S k := by
    simp only [B, A, update_of_ne h152, update_of_ne h166]
  have hb166 : B (graphCostLayout 19) = sizes := by change B 166 = _; simp [B, A]
  have hInput : CostListReady graphCostLayout B 0 0 (φ.usedVariables.map φ.ringSize) W := by
    refine ⟨?_, ?_, update_self _ _ _, hb166, hb166 ▸ hw, ?_⟩
    · change B 159 = []
      exact (hb 159 (by decide) (by decide)).trans (hs.fresh 159 (by decide))
    · change B 160 = []
      exact (hb 160 (by decide) (by decide)).trans (hs.fresh 160 (by decide))
    · intro i hi
      have hf : ∀ i : Fin 19, RingCostScratch i ∨ i = 14 ∨ i = 17 ∨ i = 18 →
          let k := graphCostLayout (Fin.castLE (by decide : 19 ≤ 20) i)
          148 ≤ k.val ∧ k ≠ 152 ∧ k ≠ 166 := by decide
      obtain ⟨hlo, h152, h166⟩ := hf i hi
      exact (hb _ h152 h166).trans (hs.fresh _ (Or.inr hlo))
  obtain ⟨T, hCosts, _hEnd, htWord, htFrame⟩ :=
    emitAllCostRows_run graphCostLayout B φ G W he hInput
  have hRun := bind_some (q := fun _ => bind (pushWord 152 [true])
    (fun _ => emitCostList graphCostLayout)) hCopy
      (bind_some (q := fun _ => emitCostList graphCostLayout) hOne hCosts)
  have hCount := Nat.mul_le_mul_right (costListStepBound G W) (Nat.add_le_add_right hc 1)
  have hSize : sizes.length ≤ W := hw
  have hKeep (k : GraphReg) (hk : CostListOutside graphCostLayout k)
      (h152 : k ≠ 152) (h166 : k ≠ 166) : T k = S k := (htFrame _ hk).trans (hb k h152 h166)
  refine ⟨T, hRun.mono (by dsimp only [graphCostsBound]; omega),
    ⟨(hKeep 19 (by decide) (by decide) (by decide)).trans hs.edgeWord,
      (hKeep 21 (by decide) (by decide) (by decide)).trans hs.width,
      (hKeep 23 (by decide) (by decide) (by decide)).trans hs.outputBase, ?_, ?_⟩⟩
  · change T 25 = (bitEncode φ.numberedReduction.costRows).reverse ++ B 25 at htWord
    rw [hb 25 (by decide) (by decide), hs.fresh 25 (by decide), List.append_nil] at htWord
    exact htWord
  · intro k hk
    have hf : ∀ k ∈ graphPackWork, CostListOutside graphCostLayout k ∧ k ≠ 152 ∧ k ≠ 166 ∧
        ((24 ≤ k.val ∧ k.val ≤ 28) ∨ 148 ≤ k.val) := by
      intro i hi
      simp only [graphPackWork, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨hF, h152, h166, hPre⟩ := hf k hk
    exact (hKeep k hF h152 h166).trans (hs.fresh k hPre)

-- Reverse the two field words and assemble the final graph tuple.
noncomputable def finishGraphTuple : GraphCode :=
  bind (copy 21 23 168) fun _ => bind (unaryToBinary graphVertexLayout) fun _ =>
    bind (move 19 26) fun _ => bind (move 25 27) (fun _ => assembleTuple graphTupleLayout)

-- The actual final field framing is charged in their bit lengths.
def graphPackingBound (G E C : ℕ) : ℕ :=
  2 * G + 2 + (G * (2 * G + 3) + G + 2) + E + 1 + C + 1 +
    3 * (G + E + C) + budgetTail.length + 8

-- The final output is exactly the source-independent canonical bit encoding.
theorem finishGraphTuple_run {n : ℕ} (S : GraphStore) (φ : TriangleFormula n)
    (G E C : ℕ) (hs : GraphPackInput S φ) (hv : φ.apexOutputBase + φ.apexPorts.length ≤ G)
    (hE : (bitEncode φ.numberedReduction.edgeRows).length ≤ E)
    (hC : (bitEncode φ.numberedReduction.costRows).length ≤ C) :
    ∃ T, Works finishGraphTuple (graphPackingBound G E C) S (some ((), T)) ∧
      T 28 = bitEncode φ.reductionData := by
  let q := φ.apexPorts.length
  let b := φ.apexOutputBase
  let v := b + q
  let es := bitEncode φ.numberedReduction.edgeRows
  let cs := bitEncode φ.numberedReduction.costRows
  let A := update S 23 (cnt true v)
  let B := update A 24 (encodeNat v)
  let D := setTwo B 19 26 [] es
  let U := setTwo D 25 27 [] cs
  have hAdd := addUnary_run 21 23 168 (by decide) (by decide) (by decide) S q b
    hs.width hs.outputBase (hs.fresh 168 (by decide))
  rw [Nat.add_comm q b] at hAdd
  have ha1 : A (graphVertexLayout 1) = [] := by
    change A 168 = []; simp [A, hs.fresh 168 (by decide)]
  have ha2 : A (graphVertexLayout 2) = [] := by change A 24 = []; simp [A, hs.fresh 24 (by decide)]
  have ha3 : A (graphVertexLayout 3) = [] := by
    change A 169 = []; simp [A, hs.fresh 169 (by decide)]
  have hVertex := unaryToBinary_run graphVertexLayout A v (update_self _ _ _) ha1 ha2 ha3
  have hb19 : B 19 = es.reverse := by simp [B, A, hs.edgeWord, es]
  have hb26 : B 26 = [] := by simp [B, A, hs.fresh 26 (by decide)]
  have hEdge := move_empty_run 19 26 (by decide) B es hb19 hb26
  have hd25 : D 25 = cs.reverse := by simp [D, B, A, setTwo, hs.costWord, cs]
  have hd27 : D 27 = [] := by simp [D, B, A, setTwo, hs.fresh 27 (by decide)]
  have hCost := move_empty_run 25 27 (by decide) D cs hd25 hd27
  have hu170 : U (graphTupleLayout 3) = [] := by
    change U 170 = []; simp [U, D, B, A, setTwo, hs.fresh 170 (by decide)]
  have hu28 : U (graphTupleLayout 4) = [] := by
    change U 28 = []; simp [U, D, B, A, setTwo, hs.fresh 28 (by decide)]
  obtain ⟨T, hPack, ht⟩ := assembleTuple_run graphTupleLayout U hu170 hu28
  have hu0 : U (graphTupleLayout 0) = encodeNat v := by change U 24 = _; simp [U, D, B, setTwo]
  have hu1 : U (graphTupleLayout 1) = es := by change U 26 = _; simp [U, D, setTwo]
  have hu2 : U (graphTupleLayout 2) = cs := update_self _ _ _
  rw [hu0, hu1, hu2] at hPack ht
  have hTail := bind_some (q := fun _ => assembleTuple graphTupleLayout) hCost hPack
  have hMid := bind_some (q := fun _ => bind (move 25 27)
    (fun _ => assembleTuple graphTupleLayout)) hEdge hTail
  have hRun := bind_some (q := fun _ => bind (unaryToBinary graphVertexLayout) fun _ =>
    bind (move 19 26) fun _ => bind (move 25 27) (fun _ => assembleTuple graphTupleLayout)) hAdd
      (bind_some (q := fun _ => bind (move 19 26) fun _ =>
        bind (move 25 27) (fun _ => assembleTuple graphTupleLayout)) hVertex hMid)
  have hv' : v ≤ G := hv
  have hq : q ≤ G := by dsimp only [v, b, q] at hv' ⊢; omega
  have hV : (encodeNat v).length ≤ G := (encodeNat_length_le_value v).trans hv'
  have hVTime := Nat.mul_le_mul hv' (show 2 * v + 3 ≤ 2 * G + 3 by omega)
  have hE' : es.length ≤ E := hE
  have hC' : cs.length ≤ C := hC
  refine ⟨T, hRun.mono (by dsimp only [graphPackingBound]; omega), ?_⟩
  rw [φ.reductionData_eq_fields, bitEncode_turningCostTuple]
  exact ht

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
