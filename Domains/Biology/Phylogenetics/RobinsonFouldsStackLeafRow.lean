/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackLeafRowIndex
public import Domains.Biology.Phylogenetics.RobinsonFouldsStackTargetLeaf
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackPrepend
import Mathlib.Tactic.GCongr

/-!
# Check and emit one original RF leaf-matching row

Non-leaf vertices do not use their row. A leaf must name a target vertex
of degree one with the same decoded label. On success its canonical target
is prepended to the output list; otherwise the row rejects.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- Input endpoint table and canonical source vertex, then scratch.
def leafSourceDegreeSlots : Fin 7 ↪ Fin 19 := ⟨![0, 1, 12, 13, 14, 15, 16], by decide⟩

-- Read from the original rows into a temporary canonical target at stack 10.
def leafRowIndexSlots : Fin 10 ↪ Fin 19 :=
  ⟨![3, 2, 11, 12, 13, 14, 4, 15, 16, 10], by decide⟩

-- Check the target's leaf and label conditions using shared scratch.
def leafRowTargetSlots : Fin 14 ↪ Fin 19 :=
  ⟨![6, 10, 11, 5, 7, 2, 8, 12, 13, 14, 15, 16, 17, 18], by decide⟩

/-- **Check a leaf row and emit the canonical target only if the source is a leaf.**

Source: derived here. -/
noncomputable def stackLeafRow (k : Fin 19 ↪ K) : Program K Unit :=
  bind (stackFramedOnce (leafSourceDegreeSlots.trans k)) fun isLeaf =>
    if isLeaf then
      bind (stackLeafRowIndex (leafRowIndexSlots.trans k)) fun _ =>
        bind (stackTargetLeaf (leafRowTargetSlots.trans k)) fun _ =>
          prependFrame (k 10) (k 9) (k 12)
    else pure ()

/-- **A uniform polynomial budget for one actual leaf row.** The bound on input words
need not bound the output accumulated from earlier rows.

Source: derived here. -/
def leafRowCost (B : ℕ) : ℕ :=
  stackFramedOnceCost B B + ((indexedLabelReadCost B B + (12 * B + 16)) +
    (targetLeafCost B B B B B B B + (3 * B + 3)))

private theorem canonLeafIndex_fit {v n : ℕ} (h : v ≤ n) : (encodeNat v).length ≤ n := by
  have h₂ : n < 2 ^ n := by
    clear h
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  rw [BinaryNatEncoding.length_encodeNat, Nat.size_le]
  exact h.trans_lt h₂

/-- **Actual checked emission on one original raw leaf-table row.** This preserves the raw
lookup, source/target graph degrees, label semantics and the behavior on nonleaves.

Source: derived here. -/
theorem stackLeafRow_run (k : Fin 19 ↪ K) (S : Store K) (t s : TreeCode) (u : Fin t.1.length)
    (ht : SimpleEdgeList t) (hs : SimpleEdgeList s) (rows : List ℕ) (j B : ℕ)
    (h0 : S (k 0) = bitEncode (t.2.map Prod.fst ++ t.2.map Prod.snd))
    (h1 : S (k 1) = encodeNat u.val) (h2 : (S (k 2)).length = u.val)
    (h3 : bitDecode (α := List ℕ) (S (k 3)) = some rows) (hrow : rows[u.val]? = some j)
    (h4 : S (k 4) = encodeNat s.1.length) (h5 : (S (k 5)).length = s.1.length)
    (h6 : S (k 6) = bitEncode (s.2.map Prod.fst ++ s.2.map Prod.snd))
    (h7 : bitDecode (α := List ℕ) (S (k 7)) = some t.1)
    (h8 : bitDecode (α := List ℕ) (S (k 8)) = some s.1)
    (he : ∀ i : Fin 19, 10 ≤ i.val → S (k i) = [])
    (hb : ∀ i : Fin 19, i ≠ 9 → (S (k i)).length ≤ B) :
    Works (stackLeafRow k) (leafRowCost B) S
      (if (graph t).degree u = 1 then
        if h : j < s.1.length then
          let v : Fin s.1.length := ⟨j, h⟩
          if (graph s).degree v = 1 ∧ t.1.get u = s.1.get v then
            some ((), update S (k 9) (delimit (encodeNat j) ++ S (k 9))) else none
        else none
      else some ((), S)) := by
  let kd := leafSourceDegreeSlots.trans k
  let ki := leafRowIndexSlots.trans k
  let kq := leafRowTargetSlots.trans k
  let D := stackFramedOnce kd
  let P := stackLeafRowIndex ki
  let Q := stackTargetLeaf kq
  let R := prependFrame (k 10) (k 9) (k 12)
  let C (b : Bool) := if b then bind P (fun _ => bind Q (fun _ => R)) else pure ()
  let dCost := stackFramedOnceCost B B
  let iCost := indexedLabelReadCost B B + (12 * B + 16)
  let qCost := targetLeafCost B B B B B B B
  let emitCost := 3 * B + 3
  have hu : u.val ≤ B := by rw [← h2]; exact hb 2 (by decide)
  have hn : s.1.length ≤ B := by rw [← h5]; exact hb 5 (by decide)
  have hds : ∀ i : Fin 7, 2 ≤ i.val → 10 ≤ (leafSourceDegreeSlots i).val := by decide
  have hD := stackLeafDegree_run kd S t ht u h0 h1 (fun i hi => he _ (hds i hi))
  have hD' : Works D dCost S (some (decide ((graph t).degree u = 1), S)) := by
    apply hD.mono
    have h0b := hb 0 (by decide)
    have h1b := hb 1 (by decide)
    change stackFramedOnceCost (S (k 0)).length (S (k 1)).length ≤ dCost
    dsimp only [dCost, stackFramedOnceCost]
    gcongr
  change Works (bind D C) (dCost + (iCost + (qCost + emitCost))) S _
  by_cases hLeaf : (graph t).degree u = 1
  · rw [decide_eq_true hLeaf] at hD'
    rw [ite_eq_left hLeaf]
    have his : ∀ i : Fin 10, 2 ≤ i.val → i ≠ 6 → 10 ≤ (leafRowIndexSlots i).val := by decide
    have hP := stackLeafRowIndex_run ki S rows u.val j s.1.length h3 h2 hrow h4
      (fun i hlo hne => he _ (his i hlo hne))
    let T := update S (k 10) (encodeNat j)
    change Works P (indexedLabelReadCost (S (k 3)).length u.val +
      (7 * (S (k 3)).length + 5 * (S (k 4)).length + 16)) S
      (if j < s.1.length then some ((), T) else none) at hP
    have hP' := hP.mono (show _ ≤ iCost by
      have h3b := hb 3 (by decide)
      have h4b := hb 4 (by decide)
      dsimp only [iCost, indexedLabelReadCost]
      rw [show 12 * B = 7 * B + 5 * B by omega]
      gcongr)
    by_cases hV : j < s.1.length
    · rw [ite_eq_left hV] at hP'
      rw [dite_eq_left hV]
      let v : Fin s.1.length := ⟨j, hV⟩
      have hT (i : Fin 19) (hi : i ≠ 10) : T (k i) = S (k i) :=
        update_of_ne (k.injective.ne hi) _ _
      have hT10 : T (k 10) = encodeNat j := update_self _ _ _
      have hqS : ∀ i : Fin 14, 7 ≤ i.val →
          10 ≤ (leafRowTargetSlots i).val ∧ leafRowTargetSlots i ≠ 10 := by decide
      have hQ := stackTargetLeaf_run kq T t s hs u v
        ((hT 6 (by decide)).trans h6) hT10 ((hT 11 (by decide)).trans (he 11 (by decide)))
        ((congrArg List.length (hT 5 (by decide))).trans h5)
        (by rwa [show T (kq 4) = S (k 7) from hT 7 (by decide)])
        ((congrArg List.length (hT 2 (by decide))).trans h2)
        (by rwa [show T (kq 6) = S (k 8) from hT 8 (by decide)])
        (fun i hi => (hT _ (hqS i hi).2).trans (he _ (hqS i hi).1))
      have hJ : j ≤ B := hV.le.trans hn
      have hCanon := (canonLeafIndex_fit hV.le).trans hn
      have hQ' : Works Q qCost T
          (if (graph s).degree v = 1 ∧ t.1.get u = s.1.get v then some ((), T) else none) := by
        apply hQ.mono
        change targetLeafCost (T (k 6)).length (T (k 10)).length s.1.length
          (T (k 7)).length (T (k 8)).length u.val j ≤ qCost
        rw [hT 6 (by decide), hT10, hT 7 (by decide), hT 8 (by decide)]
        have h6b := hb 6 (by decide)
        have h7b := hb 7 (by decide)
        have h8b := hb 8 (by decide)
        dsimp only [qCost, targetLeafCost, stackFramedOnceCost, indexedLabelReadCost]
        gcongr
      by_cases hGood : (graph s).degree v = 1 ∧ t.1.get u = s.1.get v
      · rw [ite_eq_left hGood] at hQ'
        have hEmit := prependFrame_run (k 10) (k 9) (k 12) (k.injective.ne (by decide))
          (k.injective.ne (by decide)) (k.injective.ne (by decide)) T
          ((hT 12 (by decide)).trans (he 12 (by decide)))
        have hStore : setTwo T (k 10) (k 9) [] (delimit (T (k 10)) ++ T (k 9)) =
            update S (k 9) (delimit (encodeNat j) ++ S (k 9)) := by
          rw [hT10, hT 9 (by decide)]
          unfold T setTwo
          rw [update_idem, ← he 10 (by decide), update_eq_self]
        rw [hStore, hT10] at hEmit
        have hR : Works R emitCost T
            (some ((), update S (k 9) (delimit (encodeNat j) ++ S (k 9)))) :=
          hEmit.mono (by dsimp only [emitCost]; omega)
        have h := bind_some (q := C) hD'
          (bind_some (q := fun _ : Unit => bind Q fun _ => R) hP'
            (bind_some (q := fun _ : Unit => R) hQ' hR))
        simpa only [show (graph s).degree (⟨j, hV⟩ : Fin s.1.length) = 1 ∧
          t.1.get u = s.1.get ⟨j, hV⟩ from hGood, true_and, ite_true] using h
      · rw [ite_eq_right hGood] at hQ'
        have h := bind_some (q := C) hD'
          (bind_some (q := fun _ : Unit => bind Q fun _ => R) hP'
            (bind_none (q := fun _ : Unit => R) hQ'))
        have hTime : dCost + (iCost + qCost) ≤ dCost + (iCost + (qCost + emitCost)) := by omega
        simpa only [ite_eq_right (show ¬ ((graph s).degree (⟨j, hV⟩ : Fin s.1.length) = 1 ∧
          t.1.get u = s.1.get ⟨j, hV⟩) from hGood)] using h.mono hTime
    · rw [ite_eq_right hV] at hP'
      rw [dite_eq_right hV]
      have h := bind_some (q := C) hD' (bind_none (q := fun _ : Unit => bind Q fun _ => R) hP')
      have hTime : dCost + iCost ≤ dCost + (iCost + (qCost + emitCost)) := by omega
      exact h.mono hTime
  · rw [decide_eq_false hLeaf] at hD'
    rw [ite_eq_right hLeaf]
    have h := bind_some (q := C) hD' (pure_run () S)
    have hBudget : 1 ≤ iCost + (qCost + emitCost) := by dsimp only [emitCost]; omega
    exact h.mono (Nat.add_le_add_left hBudget dCost)

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
