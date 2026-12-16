/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackVerifyPreparedTree
import Mathlib.Tactic.GCongr

/-!
# Check one complete original tree and raw audit

Read the six original header words, prepare the actual graph and audit
fields, and check every shape and mask condition. All paths, including
malformed raw frames and an invalid root, are part of the exact bounded
machine specification.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type}

/-- **Raw typed interpretation of the six original tree and audit header words.**

Source: derived here. -/
def decodeOneTreeHeader (k : Fin 50 ↪ K) (S : Store K) : Option (TreeCode × RawTreeAudit) :=
  (bitDecode (α := List ℕ) (S (k 0))).bind fun labels =>
  (bitDecode (α := List (ℕ × ℕ)) (S (k 1))).bind fun edges =>
  (bitDecode (α := List ℕ) (S (k 3))).bind fun ranks =>
  (bitDecode (α := List ℕ) (S (k 4))).bind fun parents =>
  (bitDecode (α := List ℕ) (S (k 5))).map fun masks =>
    ((labels, edges), (decodeNat (S (k 2)), ranks, parents, masks))

-- The exact typed result identifies all the incoming fields of this tree.
theorem decodeOneTreeHeader_fields (k : Fin 50 ↪ K) (S : Store K) (t : TreeCode)
    (d : RawTreeAudit) (h : decodeOneTreeHeader k S = some (t, d)) :
    bitDecode (α := List ℕ) (S (k 0)) = some t.1 ∧
      bitDecode (α := List (ℕ × ℕ)) (S (k 1)) = some t.2 ∧
      decodeNat (S (k 2)) = d.1 ∧ bitDecode (α := List ℕ) (S (k 3)) = some d.2.1 ∧
      bitDecode (α := List ℕ) (S (k 4)) = some d.2.2.1 ∧
      bitDecode (α := List ℕ) (S (k 5)) = some d.2.2.2 := by
  unfold decodeOneTreeHeader at h
  obtain ⟨labels, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨edges, he, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ranks, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨parents, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨masks, hm, h⟩ := Option.map_eq_some_iff.mp h
  have ht : (labels, edges) = t := congrArg Prod.fst h
  have hd : (decodeNat (S (k 2)), ranks, parents, masks) = d := congrArg Prod.snd h
  subst t
  subst d
  exact ⟨hl, he, rfl, hr, hp, hm⟩

variable [DecidableEq K]

/-- **Prepare and validate the complete original tree with one checked machine.**

Source: derived here. -/
noncomputable def stackCheckedTree (k : Fin 50 ↪ K) : Program K Unit :=
  bind (stackPrepareTree (singleTreePrepStacks k)) fun _ => stackVerifyPreparedTree k

-- One bound for the fixed workspace, including the original audit validation.
def checkedTreeCost (B : ℕ) : ℕ :=
  let D := preparedTreeWordBound B
  prepareTreeCost B + keepAuditCheckCost D D D D

open Classical in
/-- **Actual bounded full validation of one raw original tree and audit.** On success the
store contains exactly the reusable prepared fields. Rejection follows the stock decoder or
an original simple-edge or audit condition, not a restricted tree model.

Source: derived here. -/
theorem stackCheckedTree_run (k : Fin 50 ↪ K) (S : Store K) (B : ℕ)
    (he : ∀ i : Fin 50, 6 ≤ i.val → S (k i) = []) (hb : ∀ i : Fin 50, (S (k i)).length ≤ B) :
    Works (stackCheckedTree k) (checkedTreeCost B) S
      ((decodeOneTreeHeader k S).bind fun (t, d) =>
        (decodeTreeAudit t d).bind fun a =>
          if SimpleEdgeList t ∧ a.Valid then some ((), singleTreePrepared k S t) else none) := by
  let p := singleTreePrepStacks k
  let ka := treePrepAuditSlots.trans p
  let P := stackPrepareTree p
  let Q := stackVerifyPreparedTree k
  let D := preparedTreeWordBound B
  have hp := stackPrepareTree_run p S B
    (fun i hi => he (Fin.castLE (by decide : 40 ≤ 50) i) hi)
    (fun i _ => hb (Fin.castLE (by decide : 40 ≤ 50) i))
  have hFrames : rawAuditFramesOK ka S ↔
      (bitDecode (α := List ℕ) (S (k 3))).isSome = true ∧
      (bitDecode (α := List ℕ) (S (k 4))).isSome = true ∧
      (bitDecode (α := List ℕ) (S (k 5))).isSome = true := by
    simp only [rawAuditFramesOK, auditTableChecks, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true]
    rfl
  have hP : Works P (prepareTreeCost B) S
      ((decodeOneTreeHeader k S).bind fun (t, d) =>
        if SimpleEdgeList t ∧ d.1 < t.1.length then some ((), singleTreePrepared k S t)
        else none) := by
    change Works P (prepareTreeCost B) S
      ((bitDecode (α := List ℕ) (S (k 0))).bind fun labels =>
        (bitDecode (α := List (ℕ × ℕ)) (S (k 1))).bind fun edges =>
          if SimpleEdgeList (labels, edges) ∧ decodeNat (S (k 2)) < labels.length ∧
              rawAuditFramesOK ka S then some ((), singleTreePrepared k S (labels, edges))
          else none) at hp
    rw [hFrames] at hp
    cases hl : bitDecode (α := List ℕ) (S (k 0)) <;>
      cases he' : bitDecode (α := List (ℕ × ℕ)) (S (k 1)) <;>
      cases hr : bitDecode (α := List ℕ) (S (k 3)) <;>
      cases hpa : bitDecode (α := List ℕ) (S (k 4)) <;>
      cases hm : bitDecode (α := List ℕ) (S (k 5)) <;>
      simpa [decodeOneTreeHeader, hl, he', hr, hpa, hm] using hp
  change Works (bind P (fun _ => Q)) (prepareTreeCost B + keepAuditCheckCost D D D D) S _
  cases hDecode : decodeOneTreeHeader k S with
  | none =>
    rw [hDecode] at hP
    change Works P (prepareTreeCost B) S none at hP
    exact (bind_none (q := fun _ : Unit => Q) hP).mono (Nat.le_add_right _ _)
  | some decoded =>
    obtain ⟨t, d⟩ := decoded
    rw [hDecode] at hP
    change Works P (prepareTreeCost B) S
      (if SimpleEdgeList t ∧ d.1 < t.1.length then some ((), singleTreePrepared k S t) else none)
      at hP
    change Works (bind P (fun _ => Q)) (prepareTreeCost B + keepAuditCheckCost D D D D) S
      ((decodeTreeAudit t d).bind fun a =>
        if SimpleEdgeList t ∧ a.Valid then some ((), singleTreePrepared k S t) else none)
    obtain ⟨hl, hEdges, hRoot, hRank, hParent, hMask⟩ :=
      decodeOneTreeHeader_fields k S t d hDecode
    by_cases hr : d.1 < t.1.length
    · by_cases hSimple : SimpleEdgeList t
      · rw [ite_eq_left (And.intro hSimple hr)] at hP
        have hrRaw : decodeNat (S (k 2)) < t.1.length := hRoot ▸ hr
        let a := decodedPreparedAudit t ⟨decodeNat (S (k 2)), hrRaw⟩ d.2.1 d.2.2.1 d.2.2.2
        let T := singleTreePrepared k S t
        have hA : decodeTreeAudit t d = some a := by
          rw [decodeTreeAudit, dite_eq_left hr]
          have hEq : (⟨d.1, hr⟩ : Fin t.1.length) = ⟨decodeNat (S (k 2)), hrRaw⟩ :=
            Fin.ext hRoot.symm
          exact congrArg (fun root => some (decodedPreparedAudit t root d.2.1 d.2.2.1 d.2.2.2)) hEq
        have hQ := stackVerifyPreparedTree_run k S t d.2.1 d.2.2.1 d.2.2.2 B hSimple
          hl hEdges hrRaw hRank hParent hMask he hb
        have hn : t.1.length ≤ D := by
          have h := (decoded_list_length_le hl).trans (hb 0)
          dsimp only [D, preparedTreeWordBound]
          omega
        have hLen (i : Fin 40) : (T (singleTreePrepStacks k i)).length ≤ D :=
          preparedTreeStore_length (singleTreePrepStacks k) S t B hl hEdges hrRaw
            (fun i => hb (Fin.castLE (by decide : 40 ≤ 50) i)) i
        have hQ' : Works Q (keepAuditCheckCost D D D D) T
            (if a.Valid then some ((), T) else none) := by
          apply hQ.mono
          have h14 : (T (k 14)).length ≤ D := hLen 14
          have h8 : (T (k 8)).length ≤ D := hLen 8
          change keepAuditCheckCost D t.1.length (T (k 14)).length (T (k 8)).length ≤ _
          dsimp only [keepAuditCheckCost, preparedMasksCost, scanFamilyCost, maskBoundaryCost,
            maskAgreementCost, maskAdjacencyCost, maskAtCost]
          gcongr
        have h := bind_some (q := fun _ : Unit => Q) hP hQ'
        simpa only [hA, Option.bind, hSimple, true_and] using h
      · rw [ite_eq_right (fun h => hSimple h.1)] at hP
        rw [show decodeTreeAudit t d = some
          (decodedPreparedAudit t ⟨d.1, hr⟩ d.2.1 d.2.2.1 d.2.2.2) by
            simp only [decodeTreeAudit, dite_eq_left hr, decodedPreparedAudit], Option.bind,
          ite_eq_right (fun h => hSimple h.1)]
        exact (bind_none (q := fun _ : Unit => Q) hP).mono (Nat.le_add_right _ _)
    · rw [ite_eq_right (fun h => hr h.2)] at hP
      simp only [decodeTreeAudit, dite_eq_right hr, Option.bind]
      exact (bind_none (q := fun _ : Unit => Q) hP).mono (Nat.le_add_right _ _)

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
