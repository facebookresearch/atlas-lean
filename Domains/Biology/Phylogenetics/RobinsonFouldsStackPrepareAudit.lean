/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackAuditRoot
public import Domains.Biology.Phylogenetics.RobinsonFouldsStackMaskPreparation
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackCheckNatTables
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackKeepNatTablePadding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr

/-!
# Prepare all original raw tree-audit fields

Validate the root against the canonical vertex count and check all three raw
list frames. Keep the original tables, pad ranks and parents with default
zeros, and prepare the squared count and cubic mask padding. No compact
integer from the untrusted input controls a loop.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- The canonical vertex count is at 0 and its physical measure at 1.
def auditRootPrepSlots : Fin 8 ↪ Fin 16 := ⟨![2, 0, 11, 12, 13, 14, 15, 6], by decide⟩

def auditRankCheckSlots : Fin 4 ↪ Fin 16 := ⟨![3, 11, 12, 13], by decide⟩

def auditParentCheckSlots : Fin 4 ↪ Fin 16 := ⟨![4, 11, 12, 13], by decide⟩

def auditMaskCheckSlots : Fin 4 ↪ Fin 16 := ⟨![5, 11, 12, 13], by decide⟩

-- The checks share private scratch but otherwise preserve the store.
def auditTableChecks (k : Fin 16 ↪ K) : List (Fin 4 ↪ K) :=
  [auditRankCheckSlots.trans k, auditParentCheckSlots.trans k, auditMaskCheckSlots.trans k]

-- The raw ranks and parents are preserved, and their padded copies land on 7 and 8.
def auditRankPadSlots : Fin 5 ↪ Fin 16 := ⟨![3, 1, 7, 11, 12], by decide⟩

def auditParentPadSlots : Fin 5 ↪ Fin 16 := ⟨![4, 1, 8, 11, 12], by decide⟩

-- The padded mask lands on 10, next to the squared count on 9.
def auditMaskPadSlots : Fin 8 ↪ Fin 16 := ⟨![1, 5, 9, 11, 10, 12, 13, 14], by decide⟩

/-- **Prepare a raw audit for the original shape and edge-side machines.**

Source: derived here. -/
noncomputable def stackPrepareAudit (k : Fin 16 ↪ K) : Program K Unit :=
  bind (stackAuditRoot (auditRootPrepSlots.trans k)) fun _ =>
    bind (checkNatTables (auditTableChecks k)) fun _ =>
      bind (padNatTableKeepingFuel (auditRankPadSlots.trans k)) fun _ =>
        bind (padNatTableKeepingFuel (auditParentPadSlots.trans k)) fun _ =>
          prepareMaskTable (auditMaskPadSlots.trans k)

-- Exactly the framed raw table fields of the stock audit codec.
def rawAuditFramesOK (k : Fin 16 ↪ K) (S : Store K) : Prop :=
  ∀ j ∈ auditTableChecks k, (bitDecode (α := List ℕ) (S (j 0))).isSome = true

-- The raw root is consumed, and only the indicated prepared outputs are written.
def preparedAuditStore (k : Fin 16 ↪ K) (S : Store K) (n : ℕ) : Store K :=
  setTwo (setTwo (setTwo S (k 2) (k 6) [] (encodeNat (decodeNat (S (k 2)))))
    (k 7) (k 8) (S (k 3) ++ List.replicate n false) (S (k 4) ++ List.replicate n false))
    (k 9) (k 10) (List.replicate n (S (k 1))).flatten
    (S (k 5) ++ List.replicate (n * n * n) false)

-- The mask preparation bound in its physical and raw lengths.
def auditMaskPreparationCost (n L : ℕ) : ℕ :=
  2 * n + 2 + (n * (2 * n + 6) + 4 +
    (n * (2 * (n * n) + 6) + 4 + (3 * (n * n * n) + 2 * L + 4 + (n + 1))))

/-- **The polynomial budget for a complete raw-audit preparation.**

Source: derived here. -/
def prepareAuditCost (B : ℕ) : ℕ :=
  12 * B + 16 + ((3 * (7 * B + 5) + 1) +
    (7 * B + 6 + (7 * B + 6 + auditMaskPreparationCost B B)))

open Classical in
/-- **Actual bounded preparation with the exact root guard and raw framing checks.**
The original raw values are not strengthened; the padding implements `getD 0`.

Source: derived here. -/
theorem stackPrepareAudit_run (k : Fin 16 ↪ K) (S : Store K) (n B : ℕ)
    (h0 : S (k 0) = encodeNat n) (h1 : (S (k 1)).length = n)
    (he : ∀ i : Fin 16, 6 ≤ i.val → S (k i) = []) (hb : ∀ i : Fin 16, (S (k i)).length ≤ B) :
    Works (stackPrepareAudit k) (prepareAuditCost B) S
      (if decodeNat (S (k 2)) < n ∧ rawAuditFramesOK k S then
        some ((), preparedAuditStore k S n) else none) := by
  let root := auditRootPrepSlots.trans k
  let P := stackAuditRoot root
  let Q := checkNatTables (auditTableChecks k)
  let R := padNatTableKeepingFuel (auditRankPadSlots.trans k)
  let W := padNatTableKeepingFuel (auditParentPadSlots.trans k)
  let M := prepareMaskTable (auditMaskPadSlots.trans k)
  let cP := 12 * B + 16
  let cQ := 3 * (7 * B + 5) + 1
  let cR := 7 * B + 6
  let cM := auditMaskPreparationCost B B
  let afterParent (_ : Unit) := M
  let afterRank (_ : Unit) := bind W afterParent
  let afterCheck (_ : Unit) := bind R afterRank
  let afterRoot (_ : Unit) := bind Q afterCheck
  let T := setTwo S (k 2) (k 6) [] (encodeNat (decodeNat (S (k 2))))
  have hn : n ≤ B := h1 ▸ hb 1
  have ha : ∀ i : Fin 8, 2 ≤ i.val → 6 ≤ (auditRootPrepSlots i).val := by decide
  have hp := stackAuditRoot_run root S n h0 (fun i hi => he _ (ha i hi))
  have hP : Works P cP S (if decodeNat (S (k 2)) < n then some ((), T) else none) := by
    apply hp.mono
    change 7 * (S (k 2)).length + 5 * (S (k 0)).length + 16 ≤ cP
    have h0b := hb 0
    have h2b := hb 2
    dsimp only [cP]
    omega
  change Works (bind P afterRoot) (cP + (cQ + (cR + (cR + cM)))) S _
  by_cases hRoot : decodeNat (S (k 2)) < n
  · rw [ite_eq_left hRoot] at hP
    have hT {i : Fin 16} (h₂ : i ≠ 2) (h₆ : i ≠ 6) : T (k i) = S (k i) := by
      simp only [T, setTwo, update_of_ne (k.injective.ne h₂), update_of_ne (k.injective.ne h₆)]
    have hQscope (j : Fin 4 ↪ K) (hj : j ∈ auditTableChecks k) :
        (∀ i : Fin 4, i.val ≠ 0 → T (j i) = []) ∧ T (j 0) = S (j 0) ∧
        (T (j 0)).length ≤ B := by
      simp only [auditTableChecks, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl
      all_goals
        refine ⟨?_, ?_, ?_⟩
        · intro i hi
          fin_cases i
          · exact (hi rfl).elim
          · exact (hT (by decide) (by decide)).trans (he 11 (by decide))
          · exact (hT (by decide) (by decide)).trans (he 12 (by decide))
          · exact (hT (by decide) (by decide)).trans (he 13 (by decide))
        · exact hT (by decide) (by decide)
        · first
          | exact (congrArg List.length (hT (i := 3) (by decide) (by decide))).trans_le (hb 3)
          | exact (congrArg List.length (hT (i := 4) (by decide) (by decide))).trans_le (hb 4)
          | exact (congrArg List.length (hT (i := 5) (by decide) (by decide))).trans_le (hb 5)
    have hq := checkNatTables_run (auditTableChecks k) T B
      (fun j hj => ⟨(hQscope j hj).1 1 (by decide), (hQscope j hj).1 2 (by decide),
        (hQscope j hj).1 3 (by decide)⟩) (fun j hj => (hQscope j hj).2.2)
    have hSame : (∀ j ∈ auditTableChecks k, (bitDecode (α := List ℕ) (T (j 0))).isSome = true) ↔
        rawAuditFramesOK k S := by
      unfold rawAuditFramesOK
      constructor <;> intro H j hj <;> simpa only [(hQscope j hj).2.1] using H j hj
    have hQ : Works Q cQ T (if rawAuditFramesOK k S then some ((), T) else none) := by
      change Works Q cQ T
        (if ∀ j ∈ auditTableChecks k, (bitDecode (α := List ℕ) (T (j 0))).isSome = true then
          some ((), T) else none) at hq
      simpa only [hSame] using hq
    by_cases hFrames : rawAuditFramesOK k S
    · rw [ite_eq_left hFrames] at hQ
      have hr := padNatTableKeepingFuel_run (auditRankPadSlots.trans k) T
        ((hT (by decide) (by decide)).trans (he 7 (by decide)))
        ((hT (by decide) (by decide)).trans (he 11 (by decide)))
        ((hT (by decide) (by decide)).trans (he 12 (by decide)))
      let U := update T (k 7) (S (k 3) ++ List.replicate n false)
      change Works R (5 * (T (k 1)).length + 2 * (T (k 3)).length + 6) T
        (some ((), update T (k 7) (T (k 3) ++ List.replicate (T (k 1)).length false))) at hr
      rw [hT (i := 1) (by decide) (by decide), hT (i := 3) (by decide) (by decide), h1] at hr
      have hR : Works R cR T (some ((), U)) := by
        have h3b := hb 3
        exact hr.mono (by dsimp only [cR]; omega)
      have hU {i : Fin 16} (h₂ : i ≠ 2) (h₆ : i ≠ 6) (h₇ : i ≠ 7) : U (k i) = S (k i) :=
        (update_of_ne (k.injective.ne h₇) _ _).trans (hT h₂ h₆)
      have hw := padNatTableKeepingFuel_run (auditParentPadSlots.trans k) U
        ((hU (by decide) (by decide) (by decide)).trans (he 8 (by decide)))
        ((hU (by decide) (by decide) (by decide)).trans (he 11 (by decide)))
        ((hU (by decide) (by decide) (by decide)).trans (he 12 (by decide)))
      let V := update U (k 8) (S (k 4) ++ List.replicate n false)
      change Works W (5 * (U (k 1)).length + 2 * (U (k 4)).length + 6) U
        (some ((), update U (k 8) (U (k 4) ++ List.replicate (U (k 1)).length false))) at hw
      rw [hU (i := 1) (by decide) (by decide) (by decide),
        hU (i := 4) (by decide) (by decide) (by decide), h1] at hw
      have hW : Works W cR U (some ((), V)) := by
        have h4b := hb 4
        exact hw.mono (by dsimp only [cR]; omega)
      have hV {i : Fin 16} (h₂ : i ≠ 2) (h₆ : i ≠ 6) (h₇ : i ≠ 7) (h₈ : i ≠ 8) :
          V (k i) = S (k i) := (update_of_ne (k.injective.ne h₈) _ _).trans (hU h₂ h₆ h₇)
      have hE (i : Fin 8) (hi : 2 ≤ i.val) : V ((auditMaskPadSlots.trans k) i) = [] := by
        have hS : ∀ j : Fin 8, 2 ≤ j.val → 6 ≤ (auditMaskPadSlots j).val ∧
            auditMaskPadSlots j ≠ 2 ∧ auditMaskPadSlots j ≠ 6 ∧
            auditMaskPadSlots j ≠ 7 ∧ auditMaskPadSlots j ≠ 8 := by decide
        obtain ⟨hl, h₂, h₆, h₇, h₈⟩ := hS i hi
        exact (hV h₂ h₆ h₇ h₈).trans (he _ hl)
      have hM := prepareMaskTable_run (auditMaskPadSlots.trans k) V hE
      change Works M (auditMaskPreparationCost (V (k 1)).length (V (k 5)).length) V
        (some ((), setTwo V (k 9) (k 10) (List.replicate (V (k 1)).length (V (k 1))).flatten
          (V (k 5) ++ List.replicate ((V (k 1)).length * (V (k 1)).length * (V (k 1)).length)
            false))) at hM
      rw [hV (i := 1) (by decide) (by decide) (by decide) (by decide),
        hV (i := 5) (by decide) (by decide) (by decide) (by decide), h1] at hM
      have hM' : Works M cM V (some ((), preparedAuditStore k S n)) := by
        apply hM.mono
        have h5b := hb 5
        dsimp only [cM, auditMaskPreparationCost]
        gcongr
      rw [ite_eq_left (And.intro hRoot hFrames)]
      exact bind_some (q := afterRoot) hP (bind_some (q := afterCheck) hQ
        (bind_some (q := afterRank) hR (bind_some (q := afterParent) hW hM')))
    · rw [ite_eq_right hFrames] at hQ
      rw [ite_eq_right (show ¬ (decodeNat (S (k 2)) < n ∧ rawAuditFramesOK k S) from
        fun H => hFrames H.2)]
      have H := bind_some (q := afterRoot) hP (bind_none (q := afterCheck) hQ)
      exact H.mono (by omega)
  · rw [ite_eq_right hRoot] at hP
    rw [ite_eq_right (show ¬ (decodeNat (S (k 2)) < n ∧ rawAuditFramesOK k S) from
      fun H => hRoot H.1)]
    exact (bind_none (q := afterRoot) hP).mono (Nat.le_add_right _ _)

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
