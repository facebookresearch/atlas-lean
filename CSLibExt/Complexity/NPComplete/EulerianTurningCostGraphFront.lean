/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostGraphLabels
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostMarkedProgram
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingRecordSpec
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostEdgeAssemblySpec

/-!
# The ring and clause prefix of the graph machine

The input is the verified preparation phase's exact store. Construct the ring-size table,
write the ring prefix, and label each clause half-edge. A copy of the label table is consumed
to print clauses while the original table is retained for the spoke pass.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding Cslib.Logic.LegacyPL
open StackProgram.Code.Partial StackWords ClausePreparation

-- The bit lengths needed by the already verified front passes.
structure GraphFrontLimits (φ : CNF) (hw : ∀ c ∈ φ, c.length ≤ 3) (P W C G : ℕ) : Prop where
  prepared : (bitEncode (prepareFormula φ)).length ≤ P
  flattened : (bitEncode (prepareFormula φ).flatten).length ≤ P
  occurrences : (bitEncode (formulaNameList (prepareFormula φ))).length ≤ P
  names : (bitEncode (occurringVars (prepareFormula φ))).length ≤ P
  sizes : (ringCountsWord ((prepareTriangles φ hw).usedVariables.map
    (prepareTriangles φ hw).ringSize)).length ≤ W
  terminals : ((prepareTriangles φ hw).clauseTerminalPayloads.flatMap delimit).length ≤ C
  clauses : (prepareTriangles φ hw).length ≤ P
  vertices : (prepareTriangles φ hw).reductionVertices.entries.length ≤ G

-- The exact ring/clauses prefix and all later registers are ready.
structure GraphFrontOutput {n : ℕ} (S : GraphStore) (φ : TriangleFormula n) : Prop where
  sizeWord : S 17 = ringCountsWord (φ.usedVariables.map φ.ringSize)
  ringCount : S 18 = cnt true φ.ringVertexCount
  edgeWord : S 19 = (bitEncode (φ.variableRingRows ++ φ.numberedClauseRows)).reverse
  clauseTable : S 20 = φ.clauseTerminalPayloads.flatMap delimit
  fresh : ∀ k : GraphReg, 21 ≤ k.val → k ≠ 50 → S k = []

-- The frame operations are part of the program executed by TM2.
noncomputable def emitGraphFront : GraphCode :=
  bind (emitRingPrefix graphRingLayout) fun _ =>
    bind prepareGraphLabels fun _ =>
      bind (copy 20 72 84) (fun _ => emitClauseBlocks graphClauseLayout)

-- Charge the size scan, literal labelling scan, clause copy, and every emitted row.
def graphFrontBound (P W C G : ℕ) : ℕ :=
  ringPrefixBound P + graphLabelsBound P W C + 2 * C + 2 +
    (P + 1) * (clauseBlockBound C G + 2)

-- The preparation store contains no unproved external work values.
theorem graphInputStore_empty (φ : CNF) (k : GraphReg) (h11 : k ≠ 11) (h12 : k ≠ 12)
    (h15 : k ≠ 15) : graphInputStore graphPrepLayout φ k = [] := by
  change setTwo (update (fun _ => []) 15 (bitEncode (prepareFormula φ))) 11 12
    (bitEncode (formulaNameList (prepareFormula φ)))
    (bitEncode (occurringVars (prepareFormula φ))) k = []
  simp only [setTwo, update_of_ne h11, update_of_ne h12, update_of_ne h15]

-- The exact bounded run of both front edge passes from the prepared input store.
theorem emitGraphFront_run (φ : CNF) (hw : ∀ c ∈ φ, c.length ≤ 3) (P W C G : ℕ)
    (h : GraphFrontLimits φ hw P W C G) :
    ∃ T, Works emitGraphFront (graphFrontBound P W C G) (graphInputStore graphPrepLayout φ)
      (some ((), T)) ∧ GraphFrontOutput T (prepareTriangles φ hw) := by
  let F := prepareTriangles φ hw
  let ψ := prepareFormula φ
  let rows := occurrenceWords ψ
  let keys := rows.dedup
  let sizes := F.usedVariables.map F.ringSize
  let w := F.clauseTerminalPayloads.flatMap delimit
  let S := graphInputStore graphPrepLayout φ
  let A := setTwo (update S 17 (ringCountsWord sizes)) 18 19 (cnt true F.ringVertexCount)
    (bitEncode F.variableRingRows).reverse
  have hNames : bitEncode (occurringVars ψ) = keys.flatMap delimit := by
    rw [show keys = _ from occurrenceWords_dedup ψ]
    exact enc_frames _
  have hRows : bitEncode (formulaNameList ψ) = rows.flatMap delimit := enc_frames _
  have hs (k : GraphReg) (h11 : k ≠ 11) (h12 : k ≠ 12) (h15 : k ≠ 15) : S k = [] :=
    graphInputStore_empty φ k h11 h12 h15
  have hS : S = setTwo (update (fun _ => []) 15 (bitEncode ψ)) 11 12
      (bitEncode (formulaNameList ψ)) (bitEncode (occurringVars ψ)) := rfl
  have hs11 : S 11 = rows.flatMap delimit := by rw [hS]; simp [setTwo, hRows]
  have hs12 : S 12 = keys.flatMap delimit := by rw [hS]; simp [setTwo, hNames]
  have hs15 : S 15 = bitEncode ψ := by rw [hS]; simp [setTwo]
  have hRingScratch (j : Fin 21) (hj : 2 ≤ j.val) : S (graphRingLayout j) = [] := by
    have hf : ∀ j : Fin 21, 2 ≤ j.val →
      graphRingLayout j ≠ 11 ∧ graphRingLayout j ≠ 12 ∧ graphRingLayout j ≠ 15 := by decide
    obtain ⟨h11, h12, h15⟩ := hf j hj
    exact hs _ h11 h12 h15
  have hs0Len : (S (graphRingLayout 0)).length ≤ P := by
    change (S 12).length ≤ P
    rw [hs12, ← hNames]
    exact h.names
  have hs1Len : (S (graphRingLayout 1)).length ≤ P := by
    change (S 11).length ≤ P
    rw [hs11, ← hRows]
    exact h.occurrences
  have hRing := emitRingPrefix_run graphRingLayout S rows keys P hs12 hs11 hs0Len hs1Len
    hRingScratch
  have hSizes : ringSizeValues rows keys = sizes := ringSizeValues_prepared_eq φ hw
  rw [ringSizeTable_eq_counts, hSizes, F.allRingRows_eq_variableRingRows] at hRing
  have hRingRun : Works (emitRingPrefix graphRingLayout) (ringPrefixBound P) S
      (some ((), A)) := hRing
  have ha (k : GraphReg) (h17 : k ≠ 17) (h18 : k ≠ 18) (h19 : k ≠ 19) : A k = S k := by
    simp only [A, setTwo, update_of_ne h17, update_of_ne h18, update_of_ne h19]
  have ha17 : A 17 = ringCountsWord sizes := by simp [A, setTwo]
  have ha18 : A 18 = cnt true F.ringVertexCount := by simp [A, setTwo]
  have ha19 : A 19 = (bitEncode F.variableRingRows).reverse := update_self _ _ _
  have haEmpty (k : GraphReg) (hk : 20 ≤ k.val) : A k = [] := by
    have hn (i : GraphReg) (hi : i.val < 20) : k ≠ i := fun e => by
      have hz := congrArg Fin.val e
      omega
    exact (ha k (hn 17 (by decide)) (hn 18 (by decide)) (hn 19 (by decide))).trans
      (hs k (hn 11 (by decide)) (hn 12 (by decide)) (hn 15 (by decide)))
  have hL : GraphLabelInput A ψ keys sizes P W := by
    refine ⟨(ha 15 (by decide) (by decide) (by decide)).trans hs15, h.prepared, h.flattened,
      (ha 12 (by decide) (by decide) (by decide)).trans hs12, ?_, ha17, h.sizes, ?_, ?_, ?_,
      haEmpty 20 (by decide)⟩
    · rw [← hNames]
      exact h.names
    · rw [← hSizes]
      exact List.length_map _
    · intro lit hl
      rw [show keys = _ from occurrenceWords_dedup ψ]
      exact List.mem_map_of_mem (mem_occurringVars_of_flatten hl)
    · intro k hk _
      exact haEmpty k (by omega)
  have hTable : labeledStreamWord keys sizes [] ψ.flatten = w := by
    rw [← hSizes, labeledStreamWord_eq_cornerWord φ hw]
    exact F.clauseTerminalPayloads_word.symm
  obtain ⟨B, hLabels, hb20, hbFrame⟩ := prepareGraphLabels_run A ψ keys sizes P W C hL w hTable
    h.terminals
  have hbEmpty (k : GraphReg) (hk : 21 ≤ k.val) (h50 : k ≠ 50) : B k = [] := by
    have hn (i : GraphReg) (hi : i.val < 21) : k ≠ i := fun e => by
      have hz := congrArg Fin.val e
      omega
    exact (hbFrame k ⟨hn 15 (by decide), hn 20 (by decide), h50⟩).trans (haEmpty k (by omega))
  let U := update B 72 w
  have hCopy := copy_empty_run 20 72 84 (by decide) (by decide) (by decide) B
    (hbEmpty 72 (by decide) (by decide)) (hbEmpty 84 (by decide) (by decide))
  rw [hb20] at hCopy
  have hClauseWord : w = clauseBlocksWord F.clauseNumberedBlocks := by
    rw [show w = _ from F.clauseTerminalPayloads_word, F.numberedCornerWord_eq_clauseBlocksWord]
  have hClauseBound (b : Fin 6 → ℕ) (hb : b ∈ F.clauseNumberedBlocks) (j : Fin 6) : b j ≤ G := by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
    exact (F.clauseNumberedFields_lt c j).le.trans h.vertices
  have huWork (j : Fin 13) (hj : 1 ≤ j.val) (hj' : j.val < 12) : U (graphClauseLayout j) = [] := by
    have hf : ∀ j : Fin 13, 1 ≤ j.val → j.val < 12 →
        21 ≤ (graphClauseLayout j).val ∧ graphClauseLayout j ≠ 50 ∧ graphClauseLayout j ≠ 72 := by
      decide
    obtain ⟨hi, h50, h72⟩ := hf j hj hj'
    exact (update_of_ne h72 _ _).trans (hbEmpty _ hi h50)
  have hu0 : U (graphClauseLayout 0) = clauseBlocksWord F.clauseNumberedBlocks :=
    (update_self _ _ _).trans hClauseWord
  have hCL : (U (graphClauseLayout 0)).length ≤ C := by
    rw [hu0, ← hClauseWord]
    exact h.terminals
  have hClauses := emitClauseBlocks_run graphClauseLayout U F.clauseNumberedBlocks C G
    hClauseBound hu0 hCL huWork
  have hOld : U (graphClauseLayout 12) = (bitEncode F.variableRingRows).reverse :=
    (update_of_ne (by decide : (19 : GraphReg) ≠ 72) _ _).trans
      ((hbFrame 19 (by decide)).trans ha19)
  rw [hOld] at hClauses
  let E := bitEncode (F.variableRingRows ++ F.numberedClauseRows)
  let T := update B 19 E.reverse
  have hStore : setTwo U (graphClauseLayout 0) (graphClauseLayout 12) []
      ((bitEncode (clauseBlocksRows F.clauseNumberedBlocks)).reverse ++
        (bitEncode F.variableRingRows).reverse) = T := by
    change update (update (update B 72 w) 72 []) 19 _ = _
    rw [update_idem, ← hbEmpty 72 (by decide) (by decide), update_eq_self]
    simp only [T, E, TriangleFormula.numberedClauseRows, encodeEdgeRows_append, List.reverse_append]
  rw [hStore] at hClauses
  have hRun := bind_some (q := fun _ => bind prepareGraphLabels fun _ =>
    bind (copy 20 72 84) (fun _ => emitClauseBlocks graphClauseLayout)) hRingRun
      (bind_some (q := fun _ => bind (copy 20 72 84) (fun _ => emitClauseBlocks graphClauseLayout))
        hLabels (bind_some (q := fun _ => emitClauseBlocks graphClauseLayout) hCopy hClauses))
  have hCount : F.clauseNumberedBlocks.length ≤ P := by
    have he : F.clauseNumberedBlocks.length = F.length := by
      simp only [TriangleFormula.clauseNumberedBlocks, List.length_map, List.length_finRange]
    exact he ▸ h.clauses
  have hBudget := Nat.mul_le_mul_right (clauseBlockBound C G + 2) (Nat.add_le_add_right hCount 1)
  have hTerminals : w.length ≤ C := h.terminals
  refine ⟨T, hRun.mono (by dsimp only [graphFrontBound]; omega),
    ⟨?_, ?_, update_self _ _ _, ?_, ?_⟩⟩
  · exact (update_of_ne (by decide : (17 : GraphReg) ≠ 19) _ _).trans
      ((hbFrame 17 (by decide)).trans ha17)
  · exact (update_of_ne (by decide : (18 : GraphReg) ≠ 19) _ _).trans
      ((hbFrame 18 (by decide)).trans ha18)
  · exact (update_of_ne (by decide : (20 : GraphReg) ≠ 19) _ _).trans hb20
  · intro k hk h50
    have hn : k ≠ 19 := fun e => by have hz := congrArg Fin.val e; omega
    exact (update_of_ne hn _ _).trans (hbEmpty k hk h50)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
