/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostGraphLayout
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostFlattenClauses
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostOccurrenceStreamRun
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackEmptyTransfer

/-!
# Forming the shared forward table of numbered clause terminals

Flatten the prepared formula, reverse the temporary word, compute its exact paired terminal
labels, then move that reverse word to the shared forward table. Both the clause-edge writer
and the spoke filter consume this same canonical numbering.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Logic.LegacyPL
open StackProgram.Code.Partial StackWords

-- These are the only persistent changes from the terminal-label pass.
abbrev GraphLabelsOutside (k : GraphReg) := k ≠ 15 ∧ k ≠ 20 ∧ k ≠ 50

-- The shared forward table is constructed, not taken as an additional input.
noncomputable def prepareGraphLabels : GraphCode :=
  bind (flattenClauseFrames graphFlattenLayout) fun _ =>
    bind (move 71 46) fun _ =>
      bind (labelLiteralStream graphLabelLayout) (fun _ => move 49 20)

-- Include both reversals and both bounded scans.
def graphLabelsBound (P W C : ℕ) : ℕ :=
  (P + 1) * (2 * P + 7) + P + 1 + (P + 1) * labelLiteralStepBound P W + C + 1

-- Ties the exact prepared formula and tables to the bounded scanner.
structure GraphLabelInput (S : GraphStore) (ψ : CNF) (keys : List (List Bool)) (sizes : List ℕ)
    (P W : ℕ) : Prop where
  formula : S 15 = bitEncode ψ
  formulaBound : (bitEncode ψ).length ≤ P
  flatBound : (bitEncode ψ.flatten).length ≤ P
  names : S 12 = keys.flatMap delimit
  namesBound : (keys.flatMap delimit).length ≤ P
  sizeWord : S 17 = ringCountsWord sizes
  sizeBound : (ringCountsWord sizes).length ≤ W
  sizeCount : sizes.length = keys.length
  keysCover : ∀ lit ∈ ψ.flatten, Computability.encodeNat lit.1 ∈ keys
  work : ∀ k : GraphReg, 46 ≤ k.val → k.val ≤ 71 → S k = []
  dest : S 20 = []

-- Exact read-only table for the later clause and spoke phases, with all external stacks fixed.
theorem prepareGraphLabels_run (S : GraphStore) (ψ : CNF) (keys : List (List Bool))
    (sizes : List ℕ) (P W C : ℕ) (h : GraphLabelInput S ψ keys sizes P W)
    (table : List Bool) (hTable : labeledStreamWord keys sizes [] ψ.flatten = table)
    (hLen : table.length ≤ C) :
    ∃ T, Works prepareGraphLabels (graphLabelsBound P W C) S (some ((), T)) ∧
      T 20 = table ∧ (∀ k, GraphLabelsOutside k → T k = S k) := by
  let flat := bitEncode ψ.flatten
  let A := setTwo S 15 71 [] flat.reverse
  let B := setTwo S 15 46 [] flat
  have hFlat := flattenClauseFrames_run graphFlattenLayout S ψ P h.formula
    (h.formula ▸ h.formulaBound) (h.work 47 (by decide) (by decide))
    (h.work 48 (by decide) (by decide))
  have ha71 : A 71 = flat.reverse := update_self _ _ _
  have ha46 : A 46 = [] := by simp [A, setTwo, h.work 46 (by decide) (by decide)]
  have hFlatRun : Works (flattenClauseFrames graphFlattenLayout) ((P + 1) * (2 * P + 7))
      S (some ((), A)) := by
    change Works (flattenClauseFrames graphFlattenLayout) ((P + 1) * (2 * P + 7)) S
      (some ((), setTwo S 15 71 [] (flat.reverse ++ S 71))) at hFlat
    rw [h.work 71 (by decide) (by decide), List.append_nil] at hFlat
    exact hFlat
  have hMove := move_empty_run 71 46 (by decide) A flat ha71 ha46
  have hMoveStore : setTwo A 71 46 [] flat = B := by
    let S' := update S 15 []
    have h71 : S' 71 = [] := by simp [S', h.work 71 (by decide) (by decide)]
    change update (update (update S' 71 flat.reverse) 71 []) 46 flat = update S' 46 flat
    rw [update_idem, ← h71, update_eq_self]
  rw [hMoveStore] at hMove
  have hb (k : GraphReg) (h15 : k ≠ 15) (h46 : k ≠ 46) : B k = S k := by
    simp only [B, setTwo, update_of_ne h15, update_of_ne h46]
  have h0 : B (graphLabelLayout 0) = flat := update_self _ _ _
  have h4 : B (graphLabelLayout 4) = keys.flatMap delimit :=
    (hb 12 (by decide) (by decide)).trans h.names
  have h5 : B (graphLabelLayout 5) = ringCountsWord sizes :=
    (hb 17 (by decide) (by decide)).trans h.sizeWord
  have hs (k : GraphReg) (hk : 47 ≤ k.val) (hk' : k.val ≤ 71) : B k = [] := by
    have hn (i : GraphReg) (hi : i.val < 47) : k ≠ i := fun e => by
      have ht := congrArg Fin.val e
      omega
    exact (hb k (hn 15 (by decide)) (hn 46 (by decide))).trans (h.work k (by omega) hk')
  have hVal (k : Fin 27) (hk : 7 ≤ k.val) : B (graphLabelLayout k) = [] := by
    have hscope : ∀ k : Fin 27, 7 ≤ k.val →
        47 ≤ (graphLabelLayout k).val ∧ (graphLabelLayout k).val ≤ 71 := by decide
    exact hs _ (hscope k hk).1 (hscope k hk).2
  have h6 : B (graphLabelLayout 6) = [] := hs 50 (by decide) (by decide)
  have hFlatLen : (B (graphLabelLayout 0)).length + (B (graphLabelLayout 6)).length ≤ P := by
    rw [h0, h6, List.length_nil, Nat.add_zero]
    exact h.flatBound
  obtain ⟨A', hScan, ha0, ha1, ha2, ha3, _ha6, haIn, haOutside⟩ :=
    labelLiteralStream_framed_run graphLabelLayout B ψ.flatten keys [] sizes P W
      h.keysCover h.sizeCount (h0.trans (enc_frames _)) h4 h5 h6 hFlatLen
      (h4 ▸ h.namesBound) (h5 ▸ h.sizeBound) (hs 47 (by decide) (by decide))
      (hs 48 (by decide) (by decide)) hVal
  have ha49 : A' 49 = table.reverse := by
    rw [show A' 49 = _ from ha3, hTable]
    rw [show B (graphLabelLayout 3) = [] from hs 49 (by decide) (by decide), List.append_nil]
  have ha20 : A' 20 = [] := by
    apply (haOutside 20 ?_).trans ((hb 20 (by decide) (by decide)).trans h.dest)
    rintro ⟨i, hi⟩
    exact (show ∀ i : Fin 27, graphLabelLayout i ≠ 20 by decide) i hi
  let T := setTwo A' 49 20 [] table
  have hOut := move_empty_run 49 20 (by decide) A' table ha49 ha20
  have hr := bind_some (q := fun _ => bind (move 71 46) fun _ =>
    bind (labelLiteralStream graphLabelLayout) (fun _ => move 49 20)) hFlatRun
    (bind_some (q := fun _ => bind (labelLiteralStream graphLabelLayout) (fun _ => move 49 20))
      hMove (bind_some (q := fun _ => move 49 20) hScan hOut))
  refine ⟨T, hr.mono (by dsimp only [graphLabelsBound, flat]; have := h.flatBound; omega),
    update_self _ _ _, ?_⟩
  intro k hk
  obtain ⟨h15, h20, h50⟩ := hk
  by_cases h49 : k = 49
  · subst k; simp [T, setTwo, h.work 49 (by decide) (by decide)]
  simp only [T, setTwo, update_of_ne h20, update_of_ne h49]
  by_cases hl : k ∈ Set.range graphLabelLayout
  · obtain ⟨i, rfl⟩ := hl
    by_cases hi0 : i = 0
    · subst i; exact ha0.trans (h.work 46 (by decide) (by decide)).symm
    by_cases hi1 : i = 1
    · subst i; exact ha1.trans (h.work 47 (by decide) (by decide)).symm
    by_cases hi2 : i = 2
    · subst i; exact ha2.trans (h.work 48 (by decide) (by decide)).symm
    have hi3 : i ≠ 3 := fun e => h49 (e ▸ rfl)
    have hi6 : i ≠ 6 := fun e => h50 (e ▸ rfl)
    have hi4 : 4 ≤ i.val := by
      have hp : ∀ i : Fin 27, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → 4 ≤ i.val := by decide
      exact hp i hi0 hi1 hi2 hi3
    have hn : ∀ i : Fin 27, i ≠ 0 → graphLabelLayout i ≠ 46 := by decide
    exact (haIn i hi4 hi6).trans (hb _ h15 (hn i hi0))
  · have hn : k ≠ 46 := fun e => hl ⟨0, e.symm⟩
    exact (haOutside k hl).trans (hb _ h15 hn)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
