/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackRawLeafMatch

/-!
# Connect both raw tree checks to the original leaf matching

Each successful tree check provides its own canonical edge and count words.
Keep the original raw labels and row table, and reserve a private group of
scratch stacks for the exact leaf-bijection verifier.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- Embed the two graph workspaces in the combined graph-and-leaf layout.
def rfTreePhaseSlots (k : Fin 117 ↪ K) : Fin 104 ↪ K where
  toFun i := k (Fin.castLE (by decide : 104 ≤ 117) i)
  inj' := fun _ _ h => Fin.ext (congrArg (fun j : Fin 117 => j.val) (k.injective h))

omit [DecidableEq K] in
private theorem rfLeafOutside_left (i : Fin 117) (hi : 104 ≤ i.val) (j : Fin 50) :
    i ≠ Fin.castLE (by decide : 104 ≤ 117) (rfLeftTreeSlots j) := by
  intro h
  rw [h] at hi
  have hj := (rfLeftTreeSlots j).isLt
  change 104 ≤ (rfLeftTreeSlots j).val at hi
  omega

omit [DecidableEq K] in
private theorem rfLeafOutside_right (i : Fin 117) (hi : 104 ≤ i.val) (j : Fin 50) :
    i ≠ Fin.castLE (by decide : 104 ≤ 117) (rfRightTreeSlots j) := by
  intro h
  rw [h] at hi
  have hj := (rfRightTreeSlots j).isLt
  change 104 ≤ (rfRightTreeSlots j).val at hi
  omega

open Classical in
/-- **Actual bounded raw leaf test on the two original prepared graphs.**

Source: derived here. -/
theorem stackRFLeafMatch_run (k : Fin 117 ↪ K) (S : Store K) (t s : TreeCode)
    (d e : RawTreeAudit) (B : ℕ) (ht : SimpleEdgeList t) (hs : SimpleEdgeList s)
    (hdl : decodeOneTreeHeader (rfLeftTreeSlots.trans (rfTreePhaseSlots k)) S = some (t, d))
    (hdr : decodeOneTreeHeader (rfRightTreeSlots.trans (rfTreePhaseSlots k)) S = some (s, e))
    (hrl : d.1 < t.1.length) (hrr : e.1 < s.1.length) (hb : ∀ j, (S j).length ≤ B)
    (he : ∀ i : Fin 117, 104 ≤ i.val → S (k i) = []) :
    let T := bothTreesPrepared (rfTreePhaseSlots k) S t s
    let l := rfLeafMatchSlots.trans k
    Works (stackPreparedLeafMatch l) (preparedLeafMatchCost (preparedTreeWordBound B)) T
      ((bitDecode (α := List ℕ) (S (k 1))).bind fun rows =>
        if IsLeafMatch t s rows then some ((), preparedLeafMatchStore l T t rows) else none) := by
  let p := rfTreePhaseSlots k
  let T := bothTreesPrepared p S t s
  let l := rfLeafMatchSlots.trans k
  have hL := bothTreesPrepared_left_at p S t s
  have hR := bothTreesPrepared_right_at p S t s
  have hKeep (i : Fin 117) (hi : 104 ≤ i.val) : T (k i) = [] := by
    apply (bothTreesPrepared_outside p S t s (k i) _ _).trans (he i hi)
    · intro j
      exact k.injective.ne (rfLeafOutside_left i hi j)
    · intro j
      exact k.injective.ne (rfLeafOutside_right i hi j)
  have h₀ : T (l 0) = bitEncode (t.2.map Prod.fst ++ t.2.map Prod.snd) := hL 9
  have h₄ : T (l 4) = encodeNat s.1.length := hR 6
  have h₅ : (T (l 5)).length = s.1.length := by
    have H : T (l 5) = List.replicate s.1.length true := hR 7
    rw [H, List.length_replicate]
  have h₆ : T (l 6) = bitEncode (s.2.map Prod.fst ++ s.2.map Prod.snd) := hR 9
  have h₇ : bitDecode (α := List ℕ) (T (l 7)) = some t.1 := by
    have H : T (l 7) = S (k 5) := hL 0
    rw [H]
    exact (decodeOneTreeHeader_fields _ _ _ _ hdl).1
  have h₈ : bitDecode (α := List ℕ) (T (l 8)) = some s.1 := by
    have H : T (l 8) = S (k 6) := hR 0
    rw [H]
    exact (decodeOneTreeHeader_fields _ _ _ _ hdr).1
  have h₁₉ : (T (l 19)).length = t.1.length := by
    have H : T (l 19) = List.replicate t.1.length true := hL 7
    rw [H, List.length_replicate]
  have h₂₁ : T (l 21) = encodeNat t.1.length := hL 6
  have hScratch (i : Fin 22) (hi : 10 ≤ i.val) (h₁ : i ≠ 19) (h₂ : i ≠ 21) : T (l i) = [] := by
    have H : ∀ j : Fin 22, 10 ≤ j.val → j ≠ 19 → j ≠ 21 →
        104 ≤ (rfLeafMatchSlots j).val := by decide
    exact hKeep _ (H i hi h₁ h₂)
  have hRow : T (l 3) = S (k 1) :=
    bothTreesPrepared_outside p S t s (p 1)
      (fun i => p.injective.ne ((by decide : ∀ j, (1 : Fin 104) ≠ rfLeftTreeSlots j) i))
      (fun i => p.injective.ne ((by decide : ∀ j, (1 : Fin 104) ≠ rfRightTreeSlots j) i))
  have h := stackPreparedLeafMatch_raw_run l T t s ht hs (preparedTreeWordBound B)
    h₀ (hKeep 104 (by decide)) (hKeep 105 (by decide)) h₄ h₅ h₆ h₇ h₈
    (hKeep 106 (by decide)) hScratch h₁₉ h₂₁
    (fun i => bothTreesPrepared_bound p S t s d e B hdl hdr hrl hrr hb (l i))
  rw [hRow] at h
  exact h

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
