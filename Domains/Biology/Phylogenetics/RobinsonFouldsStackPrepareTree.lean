/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackPrepareEdges
public import Domains.Biology.Phylogenetics.RobinsonFouldsStackPrepareAudit
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackPrepareNatListCounts
import Mathlib.Tactic.GCongr

/-!
# Prepare one original RF graph and audit from their raw fields

Read the original label length and edge list, then validate and prepare
its root and all rank, parent and mask tables. The original label and
audit lists remain available; the compiled checker imposes no restriction
on the degrees of the original graph's vertices.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- Public data are 0–14: six raw fields, counts, key/endpoint tables and prepared audit.
def treePrepCountSlots : Fin 6 ↪ Fin 40 := ⟨![0, 6, 7, 15, 16, 17], by decide⟩

def treePrepEdgeSlots : Fin 29 ↪ Fin 40 :=
  ⟨![15, 16, 8, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32,
    6, 33, 34, 35, 36, 37, 38, 39, 1, 9], by decide⟩

def treePrepAuditSlots : Fin 16 ↪ Fin 40 :=
  ⟨![6, 7, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], by decide⟩

/-- **Prepare the complete original graph and raw-audit data.**

Source: derived here. -/
noncomputable def stackPrepareTree (k : Fin 40 ↪ K) : Program K Unit :=
  bind (prepareNatListCounts (treePrepCountSlots.trans k)) fun _ =>
    bind (stackPrepareEdges (treePrepEdgeSlots.trans k)) fun _ =>
      stackPrepareAudit (treePrepAuditSlots.trans k)

-- The exact successful store, before interpreting the prepared shape and side tests.
def preparedTreeStore (k : Fin 40 ↪ K) (S : Store K) (t : TreeCode) : Store K :=
  preparedAuditStore (treePrepAuditSlots.trans k)
    (preparedEdgesStore (treePrepEdgeSlots.trans k)
      (setTwo S (k 6) (k 7) (encodeNat t.1.length) (List.replicate t.1.length true)) t.2)
    t.1.length

/-- **A polynomial budget in a uniform raw word bound.**

Source: derived here. -/
def prepareTreeCost (B : ℕ) : ℕ := prepareNatListCountsCost B + (prepareEdgesCost B B +
  prepareAuditCost B)

open Classical in
/-- **Actual bounded preparation on every raw tree and audit header.** Acceptance of this
phase requires the exact original frames, simple edge list and in-range root.

Source: derived here. -/
theorem stackPrepareTree_run (k : Fin 40 ↪ K) (S : Store K) (B : ℕ)
    (he : ∀ i : Fin 40, 6 ≤ i.val → S (k i) = [])
    (hb : ∀ i : Fin 40, i.val < 6 → (S (k i)).length ≤ B) :
    Works (stackPrepareTree k) (prepareTreeCost B) S
      ((bitDecode (α := List ℕ) (S (k 0))).bind fun labels =>
        (bitDecode (α := List (ℕ × ℕ)) (S (k 1))).bind fun edges =>
          if SimpleEdgeList (labels, edges) ∧ decodeNat (S (k 2)) < labels.length ∧
              rawAuditFramesOK (treePrepAuditSlots.trans k) S then
            some ((), preparedTreeStore k S (labels, edges)) else none) := by
  let kc := treePrepCountSlots.trans k
  let ke := treePrepEdgeSlots.trans k
  let ka := treePrepAuditSlots.trans k
  let P := prepareNatListCounts kc
  let Q := stackPrepareEdges ke
  let R := stackPrepareAudit ka
  let tail (_ : Unit) := bind Q fun _ => R
  have hScope : ∀ i : Fin 6, i ≠ 0 → 6 ≤ (treePrepCountSlots i).val := by decide
  have hp := prepareNatListCounts_run kc S fun i hi => he _ (hScope i hi)
  have hP : Works P (prepareNatListCountsCost B) S
      ((bitDecode (α := List ℕ) (S (k 0))).map fun xs =>
        ((), setTwo S (k 6) (k 7) (encodeNat xs.length) (List.replicate xs.length true))) := by
    apply hp.mono
    change prepareNatListCountsCost (S (k 0)).length ≤ prepareNatListCountsCost B
    have hx := hb 0 (by decide)
    dsimp only [prepareNatListCountsCost]
    gcongr
  change Works (bind P tail) (prepareTreeCost B) S _
  cases hLabels : bitDecode (α := List ℕ) (S (k 0)) with
  | none =>
    rw [hLabels, Option.map_none] at hP
    exact (bind_none (q := tail) hP).mono (Nat.le_add_right _ _)
  | some labels =>
    rw [hLabels, Option.map_some] at hP
    let n := labels.length
    let T := setTwo S (k 6) (k 7) (encodeNat n) (List.replicate n true)
    have hT {i : Fin 40} (h₆ : i ≠ 6) (h₇ : i ≠ 7) : T (k i) = S (k i) := by
      simp only [T, setTwo, update_of_ne (k.injective.ne h₆), update_of_ne (k.injective.ne h₇)]
    have hT6 : T (k 6) = encodeNat n := by
      simp only [T, setTwo, update_of_ne (k.injective.ne (by decide : (6 : Fin 40) ≠ 7)),
        update_self]
    have hT1 : T (k 1) = S (k 1) := hT (by decide) (by decide)
    have hnB : n ≤ B := (decoded_list_length_le hLabels).trans (hb 0 (by decide))
    have hcB : (encodeNat n).length ≤ B := by
      rw [BinaryNatEncoding.length_encodeNat, Nat.size_le]
      exact hnB.trans_lt (Nat.lt_pow_self (by decide : 1 < 2))
    have heScope : ∀ i : Fin 29, i ≠ 19 → i ≠ 27 →
        6 ≤ (treePrepEdgeSlots i).val ∧ treePrepEdgeSlots i ≠ 6 ∧ treePrepEdgeSlots i ≠ 7 := by
      decide
    have hq := stackPrepareEdges_run ke T labels hT6 (fun i h₁ h₂ => by
      obtain ⟨hlo, h₆, h₇⟩ := heScope i h₁ h₂
      exact (hT h₆ h₇).trans (he _ hlo))
    change Works Q (prepareEdgesCost (T (k 1)).length (T (k 6)).length) T
      ((bitDecode (α := List (ℕ × ℕ)) (T (k 1))).bind fun edges =>
        if SimpleEdgeList (labels, edges) then
          some ((), preparedEdgesStore ke T edges) else none) at hq
    rw [hT1, hT6] at hq
    have hQ := hq.mono (show _ ≤ prepareEdgesCost B B by
      have h1b := hb 1 (by decide)
      dsimp only [prepareEdgesCost, simpleEdgeScanCost, edgeKeyScanCost]
      gcongr)
    cases hEdges : bitDecode (α := List (ℕ × ℕ)) (S (k 1)) with
    | none =>
      rw [hEdges, Option.bind] at hQ
      have H := bind_some (q := tail) hP (bind_none (q := fun _ : Unit => R) hQ)
      exact H.mono (by dsimp only [prepareTreeCost]; omega)
    | some edges =>
      let t : TreeCode := (labels, edges)
      let U := preparedEdgesStore ke T edges
      rw [hEdges, Option.bind] at hQ
      by_cases hSimple : SimpleEdgeList t
      · rw [ite_eq_left (show SimpleEdgeList (labels, edges) from hSimple)] at hQ
        have hU {i : Fin 40} (h₁ : i ≠ 1) (h₉ : i ≠ 9) (h₈ : i ≠ 8) : U (k i) = T (k i) := by
          change (update
            (setTwo T (k 1) (k 9) [] (bitEncode (edges.map Prod.fst ++ edges.map Prod.snd)))
            (k 8) (bitEncode (edges.map undirectedEdgeKey))) (k i) = _
          simp only [setTwo, update_of_ne (k.injective.ne h₁), update_of_ne (k.injective.ne h₉),
            update_of_ne (k.injective.ne h₈)]
        have hKeep (i : Fin 40) (h : i ≠ 1 ∧ i ≠ 9 ∧ i ≠ 8 ∧ i ≠ 6 ∧ i ≠ 7) : U (k i) = S (k i) :=
          (hU h.1 h.2.1 h.2.2.1).trans (hT h.2.2.2.1 h.2.2.2.2)
        have hU6 : U (k 6) = encodeNat n := (hU (by decide) (by decide) (by decide)).trans hT6
        have hT7 : T (k 7) = List.replicate n true := update_self _ _ _
        have hU7 : (U (k 7)).length = n := by
          rw [hU (i := 7) (by decide) (by decide) (by decide), hT7, List.length_replicate]
        have haScope : ∀ i : Fin 16, i ≠ 0 → i ≠ 1 →
            treePrepAuditSlots i ≠ 1 ∧ treePrepAuditSlots i ≠ 9 ∧
              treePrepAuditSlots i ≠ 8 ∧ treePrepAuditSlots i ≠ 6 ∧
              treePrepAuditSlots i ≠ 7 := by decide
        have hScratch (i : Fin 16) (hi : 6 ≤ i.val) : U (ka i) = [] := by
          have H : ∀ j : Fin 16, 6 ≤ j.val → 6 ≤ (treePrepAuditSlots j).val := by decide
          have hne₀ : i ≠ 0 := by intro H; rw [H] at hi; omega
          have hne₁ : i ≠ 1 := by intro H; rw [H] at hi; omega
          exact (hKeep _ (haScope i hne₀ hne₁)).trans (he _ (H i hi))
        have hB (i : Fin 16) : (U (ka i)).length ≤ B := by
          by_cases h₀ : i = 0
          · subst i
            change (U (k 6)).length ≤ B
            rwa [hU6]
          by_cases h₁ : i = 1
          · subst i
            change (U (k 7)).length ≤ B
            rwa [hU7]
          have hh := congrArg List.length (hKeep _ (haScope i h₀ h₁))
          refine hh.trans_le ?_
          by_cases h : (treePrepAuditSlots i).val < 6
          · exact hb _ h
          · rw [he _ (by omega)]
            exact Nat.zero_le _
        have hR := stackPrepareAudit_run ka U n B hU6 hU7 hScratch hB
        have hU2 : U (k 2) = S (k 2) := hKeep 2 (by decide)
        have hTables : rawAuditFramesOK ka U ↔ rawAuditFramesOK ka S := by
          have H (j : Fin 4 ↪ K) (hj : j ∈ auditTableChecks ka) : U (j 0) = S (j 0) := by
            simp only [auditTableChecks, List.mem_cons, List.not_mem_nil, or_false] at hj
            rcases hj with rfl | rfl | rfl
            · exact hKeep 3 (by decide)
            · exact hKeep 4 (by decide)
            · exact hKeep 5 (by decide)
          unfold rawAuditFramesOK
          constructor <;> intro H' j hj <;> simpa only [H j hj] using H' j hj
        change Works R (prepareAuditCost B) U
          (if decodeNat (U (k 2)) < n ∧ rawAuditFramesOK ka U then
            some ((), preparedTreeStore k S t) else none) at hR
        have H := bind_some (q := tail) hP (bind_some (q := fun _ : Unit => R) hQ hR)
        simpa only [hU2, hTables, show SimpleEdgeList (labels, edges) from hSimple, true_and,
          Option.bind, prepareTreeCost] using H
      · rw [ite_eq_right (show ¬ SimpleEdgeList (labels, edges) from hSimple)] at hQ
        have H := bind_some (q := tail) hP (bind_none (q := fun _ : Unit => R) hQ)
        have ht : 0 ≤ prepareAuditCost B := Nat.zero_le _
        have hTime : prepareNatListCountsCost B + prepareEdgesCost B B ≤ prepareTreeCost B := by
          dsimp only [prepareTreeCost]
          omega
        simpa only [Option.bind, show ¬ SimpleEdgeList (labels, edges) from hSimple,
          false_and, ite_false] using H.mono hTime

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
