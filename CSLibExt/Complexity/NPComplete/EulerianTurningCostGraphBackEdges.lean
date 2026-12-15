/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostGraphWire
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryHalf

/-!
# Appending the last two edge blocks

The spoke scan uses the shared clause-label table. The cap scan uses the same exact
network width and the output offset computed by the wires. The common accumulator now
contains the reverse of the target's complete canonical edge list.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords ClausePreparation

-- The spoke pass appends its block to the existing reverse edge word.
noncomputable def emitGraphSpokes : GraphCode :=
  bind (copy 17 135 136) (fun _ => emitSpokeList graphSpokeLayout)

-- Charge the copy and all visits, including scans of the clause table.
def graphSpokesBound (P W C G : ℕ) : ℕ := 2 * W + 2 + (P + 1) * spokeListStepBound G C W

-- The remaining live words after spokes; the cap and later phases have unused scratch.
structure GraphSpokeOutput {n : ℕ} (S : GraphStore) (φ : TriangleFormula n) : Prop where
  sizeWord : S 17 = ringCountsWord (φ.usedVariables.map φ.ringSize)
  edgeWord : S 19 = (bitEncode (φ.variableRingRows ++ φ.numberedClauseRows ++
    φ.numberedWireRows ++ φ.numberedSpokeRows)).reverse
  width : S 21 = cnt true φ.apexPorts.length
  outputBase : S 23 = cnt true φ.apexOutputBase
  fresh : ∀ k : GraphReg, (24 ≤ k.val ∧ k.val ≤ 28) ∨ 137 ≤ k.val → S k = []

-- The complete bounded spoke pass and its frame on all later operations.
theorem emitGraphSpokes_run {n : ℕ} (S : GraphStore) (φ : TriangleFormula n)
    (P W C Q H G L : ℕ) (hs : GraphWireOutput S φ) (hb : GraphApexLimits φ P W C Q H G L) :
    ∃ T, Works emitGraphSpokes (graphSpokesBound P W C G) S (some ((), T)) ∧
      GraphSpokeOutput T φ := by
  let A := update S 135 (ringCountsWord (φ.usedVariables.map φ.ringSize))
  have hCopy := copy_empty_run 17 135 136 (by decide) (by decide) (by decide) S
    (hs.fresh 135 (by decide)) (hs.fresh 136 (by decide))
  rw [hs.sizeWord] at hCopy
  have hInput : SpokeListReady graphSpokeLayout A φ.clauseTerminalPayloads
      (φ.usedVariables.map φ.ringSize) 0 φ.ringVertexCount 0 C W := by
    refine ⟨?_, ?_, ?_, ?_, ?_, update_self _ _ _, ?_, ?_⟩
    · change A 121 = []; simp [A, hs.fresh 121 (by decide)]
    · change A 18 = _; simp [A, hs.ringCount]
    · change A 122 = []; simp [A, hs.fresh 122 (by decide)]
    · change A 20 = _; simp [A, hs.clauseTable]
    · change (A 20).length ≤ C
      simpa [A, hs.clauseTable] using hb.clauseWord
    · change (A 135).length ≤ W
      simpa [A] using hb.sizeWord
    · intro i hi
      have hf : ∀ i : Fin 20, SpokeListScratch i →
          119 ≤ (graphSpokeLayout i).val ∧ graphSpokeLayout i ≠ 135 := by decide
      obtain ⟨hlo, h135⟩ := hf i hi
      exact (update_of_ne h135 _ _).trans (hs.fresh _ (Or.inr hlo))
  have hV : φ.ringVertexCount ≤ G := by
    have h := hb.vertices
    unfold TriangleFormula.apexOutputBase at h
    omega
  obtain ⟨T, hSpokes, _hBase, _hEnd, _hWidth, htRows, htFrame⟩ :=
    emitAllSpokeRows_run graphSpokeLayout A φ G C W hV hInput
  have hRun := bind_some (q := fun _ => emitSpokeList graphSpokeLayout) hCopy hSpokes
  have hCount := Nat.mul_le_mul_right (spokeListStepBound G C W) (Nat.add_le_add_right hb.count 1)
  have hSize := hb.sizeWord
  have hKeep (k : GraphReg) (hk : SpokeListOutside graphSpokeLayout k) : T k = S k := by
    have h135 : k ≠ 135 := hk.2.2.2
    exact (htFrame k hk).trans (update_of_ne h135 _ _)
  refine ⟨T, hRun.mono (by dsimp only [graphSpokesBound]; omega),
    ⟨(hKeep 17 (by decide)).trans hs.sizeWord, ?_, (hKeep 21 (by decide)).trans hs.width,
      (hKeep 23 (by decide)).trans hs.outputBase, ?_⟩⟩
  · change T 19 = (bitEncode φ.numberedSpokeRows).reverse ++ A 19 at htRows
    have ha19 : A 19 = S 19 := update_of_ne (by decide : (19 : GraphReg) ≠ 135) _ _
    rw [ha19, hs.edgeWord] at htRows
    simpa only [encodeEdgeRows_append, List.reverse_append] using htRows
  · intro k hk
    have hn (i : GraphReg) (hi : i.val < 24 ∨ (29 ≤ i.val ∧ i.val < 137)) : k ≠ i := by
      intro h
      have hv := congrArg Fin.val h
      rcases hk with h | h <;> omega
    have hf : SpokeListOutside graphSpokeLayout k :=
      ⟨hn 121 (by decide), hn 122 (by decide), hn 19 (by decide), hn 135 (by decide)⟩
    have hPre : (24 ≤ k.val ∧ k.val ≤ 28) ∨ 119 ≤ k.val :=
      hk.elim Or.inl (fun h => Or.inr (by omega))
    exact (hKeep k hf).trans (hs.fresh k hPre)

-- Halve the even width on a temporary copy, then print all adjacent-output caps.
noncomputable def emitGraphCaps : GraphCode :=
  bind (copy 21 146 147) fun _ => bind (halfUnary 146 137) fun _ => emitCapRows graphCapLayout

-- The cap phase's time includes every unary mark consumed by the half-count pass.
def graphCapsBound (Q G : ℕ) : ℕ :=
  2 * Q + 2 + (7 * Q + 2) +
    (Q * (2 * (G * (2 * G + 3) + 6 * G + 5) + 6 * G + 27) + Q + 2)

-- The finished edge word is the exact numbered list, with all later work space untouched.
structure GraphEdgeOutput {n : ℕ} (S : GraphStore) (φ : TriangleFormula n) : Prop where
  sizeWord : S 17 = ringCountsWord (φ.usedVariables.map φ.ringSize)
  edgeWord : S 19 = (bitEncode φ.numberedReduction.edgeRows).reverse
  width : S 21 = cnt true φ.apexPorts.length
  outputBase : S 23 = cnt true φ.apexOutputBase
  fresh : ∀ k : GraphReg, (24 ≤ k.val ∧ k.val ≤ 28) ∨ 148 ≤ k.val → S k = []

-- The half count equals the number of caps in the target, without losing odd-slot information.
theorem emitGraphCaps_run {n : ℕ} (S : GraphStore) (φ : TriangleFormula n)
    (P W C Q H G L : ℕ) (hs : GraphSpokeOutput S φ) (hb : GraphApexLimits φ P W C Q H G L) :
    ∃ T, Works emitGraphCaps (graphCapsBound Q G) S (some ((), T)) ∧ GraphEdgeOutput T φ := by
  let q := φ.apexPorts.length
  let pairs := q / 2
  let A := update S 146 (cnt true q)
  let B := update S 137 (cnt true pairs)
  have hEven : q = 2 * pairs := by
    obtain ⟨k, hk⟩ := φ.apexPorts_length_even
    change q = _ at hk
    dsimp only [pairs]
    omega
  have hCopy := copy_empty_run 21 146 147 (by decide) (by decide) (by decide) S
    (hs.fresh 146 (by decide)) (hs.fresh 147 (by decide))
  rw [hs.width] at hCopy
  have ha146 : A 146 = cnt true (2 * pairs) := (update_self _ _ _).trans (congrArg (cnt true) hEven)
  have ha137 : A 137 = cnt true 0 := by simp [A, hs.fresh 137 (by decide)]
  have hHalf := halfUnary_run 146 137 (by decide) A pairs 0 ha146 ha137
  have hB : setTwo A 146 137 [] (cnt true (0 + pairs)) = B := by
    simp only [A, B, setTwo, update_idem, Nat.zero_add,
      ← hs.fresh 146 (by decide), update_eq_self]
  rw [hB] at hHalf
  have hbQ : φ.apexOutputBase + 2 * pairs ≤ G := by
    rw [← hEven]
    exact hb.vertices
  have hb0 : B (graphCapLayout 0) = cnt true pairs := update_self _ _ _
  have hb1 : B (graphCapLayout 1) = [] := by change B 138 = []; simp [B, hs.fresh 138 (by decide)]
  have hb2 : B (graphCapLayout 2) = cnt true φ.apexOutputBase := by
    change B 23 = _; simp [B, hs.outputBase]
  have hWork : RailWorkspace graphCapLayout B := by
    intro i hi hi'
    have hf : ∀ i : Fin 11, 3 ≤ i.val → i.val < 10 →
        137 ≤ (graphCapLayout i).val ∧ graphCapLayout i ≠ 137 := by decide
    obtain ⟨hlo, h137⟩ := hf i hi hi'
    exact (update_of_ne h137 _ _).trans (hs.fresh _ (Or.inr hlo))
  have hCaps := emitCapRows_run graphCapLayout B φ.apexOutputBase pairs G hbQ hb0 hb1 hb2 hWork
  have hb10 : B (graphCapLayout 10) = S 19 := update_of_ne (by decide : (19 : GraphReg) ≠ 137) _ _
  rw [hb10] at hCaps
  let T := update B 19 ((bitEncode φ.numberedCapRows).reverse ++ S 19)
  have hRun := bind_some (q := fun _ => bind (halfUnary 146 137)
    (fun _ => emitCapRows graphCapLayout)) hCopy
      (bind_some (q := fun _ => emitCapRows graphCapLayout) hHalf hCaps)
  have hKeep (k : GraphReg) (h19 : k ≠ 19) (h137 : k ≠ 137) : T k = S k := by
    simp only [T, B, update_of_ne h19, update_of_ne h137]
  have hQ : q ≤ Q := hb.width
  have hp : pairs ≤ Q := by omega
  have hTime := Nat.mul_le_mul_right (2 * (G * (2 * G + 3) + 6 * G + 5) + 6 * G + 27) hp
  refine ⟨T, hRun.mono ?_, ⟨(hKeep 17 (by decide) (by decide)).trans hs.sizeWord,
    ?_, (hKeep 21 (by decide) (by decide)).trans hs.width,
    (hKeep 23 (by decide) (by decide)).trans hs.outputBase, ?_⟩⟩
  · simp only [graphCapsBound, cnt, List.length_replicate]
    omega
  · simp only [T, update_self, hs.edgeWord, φ.edgeRows_eq_emittedBlocks,
      encodeEdgeRows_append, List.reverse_append, List.append_assoc]
  · intro k hk
    have hn (i : GraphReg) (hi : i.val < 24 ∨ i.val = 137) : k ≠ i := by
      intro h
      have hv := congrArg Fin.val h
      rcases hk with ha | ha <;> omega
    exact (hKeep k (hn 19 (by decide)) (hn 137 (by decide))).trans
      (hs.fresh k (hk.elim Or.inl (fun h => Or.inr (by omega))))

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
