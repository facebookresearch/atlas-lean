/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackCheckedTree

/-!
# Validate the two original audits in disjoint workspaces

The two workspaces read the same six fields per tree as the original decoder,
without copying any of those inputs. They use distinct scratch so the right
check does not change the verified left graph and the left check does not
change any right input. Both checks leave exact prepared words for the rest
of the verifier.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- The six header fields, followed by independent empty storage in each tree.
def rfLeftTreeSlots : Fin 50 ↪ Fin 104 :=
  ⟨![5, 2, 9, 10, 11, 7, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
    30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
    50, 51, 52, 53, 54, 55, 56, 57, 58, 59], by decide⟩

def rfRightTreeSlots : Fin 50 ↪ Fin 104 :=
  ⟨![6, 3, 12, 13, 14, 8, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73,
    74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93,
    94, 95, 96, 97, 98, 99, 100, 101, 102, 103], by decide⟩

-- Filter the exact decoded record by the original single-tree conditions.
noncomputable def checkedTreeFields (k : Fin 50 ↪ K) (S : Store K) : Option TreeCode :=
  open scoped Classical in
  (decodeOneTreeHeader k S).bind fun (t, d) =>
    (decodeTreeAudit t d).bind fun a => if SimpleEdgeList t ∧ a.Valid then some t else none

private theorem checkedTreeFields_run (k : Fin 50 ↪ K) (S : Store K) (B : ℕ)
    (he : ∀ i : Fin 50, 6 ≤ i.val → S (k i) = []) (hb : ∀ i : Fin 50, (S (k i)).length ≤ B) :
    Works (stackCheckedTree k) (checkedTreeCost B) S
      ((checkedTreeFields k S).map fun t => ((), singleTreePrepared k S t)) := by
  classical
  have h := stackCheckedTree_run k S B he hb
  unfold checkedTreeFields
  cases h₁ : decodeOneTreeHeader k S with
  | none => simpa only [h₁, Option.bind, Option.map_none] using h
  | some td =>
    obtain ⟨t, d⟩ := td
    cases h₂ : decodeTreeAudit t d with
    | none => simpa only [h₁, h₂, Option.bind, Option.map_none] using h
    | some a =>
      by_cases ha : SimpleEdgeList t ∧ a.Valid
      · simpa only [h₁, h₂, ha, Option.bind, true_and, ite_true, Option.map_some] using h
      · simpa only [h₁, h₂, ha, Option.bind, ite_false, Option.map_none] using h

omit [DecidableEq K] in
private theorem decodeOneTreeHeader_congr (k : Fin 50 ↪ K) (S T : Store K)
    (h : ∀ j, S (k j) = T (k j)) : decodeOneTreeHeader k S = decodeOneTreeHeader k T := by
  simp only [decodeOneTreeHeader, h]

/-- **Run the checks of both original trees and keep their exact prepared data.**

Source: derived here. -/
noncomputable def stackCheckedTrees (k : Fin 104 ↪ K) : Program K Unit :=
  bind (stackCheckedTree (rfLeftTreeSlots.trans k)) fun _ =>
    stackCheckedTree (rfRightTreeSlots.trans k)

-- The two independent preparation stages have this exact final store.
def bothTreesPrepared (k : Fin 104 ↪ K) (S : Store K) (t s : TreeCode) : Store K :=
  singleTreePrepared (rfRightTreeSlots.trans k)
    (singleTreePrepared (rfLeftTreeSlots.trans k) S t) s

/-- **Actual bounded validation of the two original tree-audit records.** Each checker has
its own constant workspace; no loss of framing, witness defaults or original edge semantics
is needed to run the checks together.

Source: derived here. -/
theorem stackCheckedTrees_run (k : Fin 104 ↪ K) (S : Store K) (B : ℕ)
    (he : ∀ i : Fin 104, 16 ≤ i.val → S (k i) = [])
    (hb : ∀ i : Fin 104, (S (k i)).length ≤ B) :
    Works (stackCheckedTrees k) (checkedTreeCost B + checkedTreeCost B) S
      ((checkedTreeFields (rfLeftTreeSlots.trans k) S).bind fun t =>
        (checkedTreeFields (rfRightTreeSlots.trans k) S).map fun s =>
          ((), bothTreesPrepared k S t s)) := by
  let l := rfLeftTreeSlots.trans k
  let r := rfRightTreeSlots.trans k
  have hL : ∀ i : Fin 50, 6 ≤ i.val → 16 ≤ (rfLeftTreeSlots i).val := by decide
  have hR : ∀ i : Fin 50, 6 ≤ i.val → 16 ≤ (rfRightTreeSlots i).val := by decide
  have hDisj : ∀ i j : Fin 50, rfRightTreeSlots i ≠ rfLeftTreeSlots j := by decide
  have hl := checkedTreeFields_run l S B (fun i hi => he _ (hL i hi))
    (fun i => hb (rfLeftTreeSlots i))
  change Works (bind (stackCheckedTree l) (fun _ => stackCheckedTree r)) _ S _
  cases h : checkedTreeFields l S with
  | none =>
    rw [h, Option.map_none] at hl
    exact (bind_none (q := fun _ : Unit => stackCheckedTree r) hl).mono (Nat.le_add_right _ _)
  | some t =>
    let T := singleTreePrepared l S t
    have hOut (i : Fin 50) : T (r i) = S (r i) := by
      apply preparedTreeStore_preserves
      intro j
      apply k.injective.ne
      exact hDisj i (Fin.castLE (by decide : 40 ≤ 50) j)
    have hr := checkedTreeFields_run r T B
      (fun i hi => (hOut i).trans (he _ (hR i hi)))
      (fun i => (congrArg List.length (hOut i)).trans_le (hb (rfRightTreeSlots i)))
    have hDecode : checkedTreeFields r T = checkedTreeFields r S := by
      unfold checkedTreeFields
      rw [decodeOneTreeHeader_congr r T S hOut]
    rw [h, Option.map_some] at hl
    rw [hDecode] at hr
    exact bind_some (q := fun _ : Unit => stackCheckedTree r) hl hr

-- Each preparation affects only its own six raw fields and private work area.
theorem bothTreesPrepared_outside (k : Fin 104 ↪ K) (S : Store K) (t s : TreeCode) (j : K)
    (hL : ∀ i, j ≠ k (rfLeftTreeSlots i)) (hR : ∀ i, j ≠ k (rfRightTreeSlots i)) :
    bothTreesPrepared k S t s j = S j := by
  unfold bothTreesPrepared singleTreePrepared
  rw [preparedTreeStore_preserves _ _ _ _ (fun i => hR (Fin.castLE (by decide : 40 ≤ 50) i)),
    preparedTreeStore_preserves _ _ _ _ (fun i => hL (Fin.castLE (by decide : 40 ≤ 50) i))]

-- Reading a left field does not see any intervening right-tree write.
theorem bothTreesPrepared_left_at (k : Fin 104 ↪ K) (S : Store K) (t s : TreeCode) (i : Fin 40) :
    let p := singleTreePrepStacks (rfLeftTreeSlots.trans k)
    bothTreesPrepared k S t s (p i) = preparedTreeDatum p S t i := by
  let l := singleTreePrepStacks (rfLeftTreeSlots.trans k)
  let r := singleTreePrepStacks (rfRightTreeSlots.trans k)
  let L := preparedTreeStore l S t
  have hDisj : ∀ u v : Fin 50, rfLeftTreeSlots u ≠ rfRightTreeSlots v := by decide
  have h : ∀ j : Fin 40, l i ≠ r j := fun j => k.injective.ne (hDisj _ _)
  change preparedTreeStore r L s (l i) = _
  rw [preparedTreeStore_preserves r L s (l i) h]
  exact preparedTreeStore_at l S t i

-- Reading a right field sees exactly the original right raw input and its prepared result.
theorem bothTreesPrepared_right_at (k : Fin 104 ↪ K) (S : Store K) (t s : TreeCode) (i : Fin 40) :
    let p := singleTreePrepStacks (rfRightTreeSlots.trans k)
    bothTreesPrepared k S t s (p i) = preparedTreeDatum p S s i := by
  let l := singleTreePrepStacks (rfLeftTreeSlots.trans k)
  let r := singleTreePrepStacks (rfRightTreeSlots.trans k)
  let L := preparedTreeStore l S t
  have hDisj : ∀ u v : Fin 50, rfRightTreeSlots u ≠ rfLeftTreeSlots v := by decide
  have h (j : Fin 40) : L (r j) = S (r j) :=
    preparedTreeStore_preserves l S t (r j) (fun _ => k.injective.ne (hDisj _ _))
  change preparedTreeStore r L s (r i) = preparedTreeDatum r S s i
  rw [preparedTreeStore_at]
  unfold preparedTreeDatum
  split <;> simp only [h]

-- Bound the actual retained data uniformly in the raw word bound.
theorem bothTreesPrepared_bound (k : Fin 104 ↪ K) (S : Store K) (t s : TreeCode)
    (d e : RawTreeAudit) (B : ℕ)
    (hdl : decodeOneTreeHeader (rfLeftTreeSlots.trans k) S = some (t, d))
    (hdr : decodeOneTreeHeader (rfRightTreeSlots.trans k) S = some (s, e))
    (hrl : d.1 < t.1.length) (hrr : e.1 < s.1.length) (hb : ∀ j, (S j).length ≤ B) (j : K) :
    (bothTreesPrepared k S t s j).length ≤ preparedTreeWordBound B := by
  classical
  let l := singleTreePrepStacks (rfLeftTreeSlots.trans k)
  let r := singleTreePrepStacks (rfRightTreeSlots.trans k)
  obtain ⟨hll, hel, hrl', _, _, _⟩ := decodeOneTreeHeader_fields _ _ _ _ hdl
  obtain ⟨hlr, her, hrr', _, _, _⟩ := decodeOneTreeHeader_fields _ _ _ _ hdr
  by_cases hL : ∃ i : Fin 40, l i = j
  · obtain ⟨i, rfl⟩ := hL
    rw [bothTreesPrepared_left_at k S t s i, ← preparedTreeStore_at l S t i]
    exact preparedTreeStore_length l S t B hll hel (hrl' ▸ hrl) (fun i => hb (l i)) i
  by_cases hR : ∃ i : Fin 40, r i = j
  · obtain ⟨i, rfl⟩ := hR
    rw [bothTreesPrepared_right_at k S t s i, ← preparedTreeStore_at r S s i]
    exact preparedTreeStore_length r S s B hlr her (hrr' ▸ hrr) (fun i => hb (r i)) i
  have h : bothTreesPrepared k S t s j = S j := by
    unfold bothTreesPrepared singleTreePrepared
    rw [preparedTreeStore_preserves _ _ _ _ (fun i => fun hi => hR ⟨i, hi.symm⟩),
      preparedTreeStore_preserves _ _ _ _ (fun i => fun hi => hL ⟨i, hi.symm⟩)]
  rw [h, preparedTreeWordBound]
  have hj := hb j
  omega

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
