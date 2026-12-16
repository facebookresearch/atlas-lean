/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackPreparedLeafMatch
public import Domains.Biology.Phylogenetics.RobinsonFouldsStackCheckedTrees
import Mathlib.Tactic.GCongr

/-!
# Exact leaf verification between the two prepared original trees

Use the original label and row payloads and the normalized endpoint lists.
The source count moves from the fold input to its final unary counter;
that final counter supplies the same physical count for split projection.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- The live raw and prepared data are shared with the two checks; counters have private storage.
def rfLeafMatchSlots : Fin 22 ↪ Fin 117 :=
  ⟨![19, 104, 105, 1, 60, 61, 63, 5, 6, 106, 107, 108, 109, 110, 111, 112, 113, 114,
    115, 17, 116, 16], by decide⟩

private theorem stackPreparedLeafMatch_badFrames (k : Fin 22 ↪ K) (S : Store K) (t : TreeCode)
    (B : ℕ) (hBad : bitDecode (α := List ℕ) (S (k 3)) = none)
    (he : ∀ i : Fin 22, 10 ≤ i.val → i ≠ 19 → i ≠ 21 → S (k i) = [])
    (hn : S (k 21) = encodeNat t.1.length) (hb : ∀ i : Fin 22, (S (k i)).length ≤ B) :
    Works (stackPreparedLeafMatch k) (preparedLeafMatchCost B) S none := by
  let l := leafMatchLengthSlots.trans k
  have hEmpty (i : Fin 8) (hi : 2 ≤ i.val) : S (l i) = [] := by
    have h : ∀ j : Fin 8, 2 ≤ j.val →
        10 ≤ (leafMatchLengthSlots j).val ∧ leafMatchLengthSlots j ≠ 19 ∧
          leafMatchLengthSlots j ≠ 21 := by decide
    exact he _ (h i hi).1 (h i hi).2.1 (h i hi).2.2
  have h := checkNatTableLength_run l S t.1.length hn hEmpty
  change Works (checkNatTableLength l) (natTableLengthCheckCost (S (k 3)).length (S (k 21)).length)
    S ((bitDecode (α := List ℕ) (S (k 3))).bind _) at h
  rw [hBad, Option.bind] at h
  have hL : Works (checkNatTableLength l) (natTableLengthCheckCost B B) S none := by
    apply h.mono
    have h₃ := hb 3
    have h₂₁ := hb 21
    unfold natTableLengthCheckCost
    gcongr
  have H := bind_none (q := fun _ : Unit =>
    bind (stackFoldLeafTargets (leafMatchFoldStacks k)) fun _ =>
      bind (stackScanTargetMultiplicity (leafMatchCoverageSlots.trans k)) fun _ => pure ()) hL
  exact H.mono (by unfold preparedLeafMatchCost; omega)

open Classical in
/-- **The exact prepared leaf check also rejects malformed original row frames.**

Source: derived here. -/
theorem stackPreparedLeafMatch_raw_run (k : Fin 22 ↪ K) (S : Store K) (t s : TreeCode)
    (ht : SimpleEdgeList t) (hs : SimpleEdgeList s) (B : ℕ)
    (h0 : S (k 0) = bitEncode (t.2.map Prod.fst ++ t.2.map Prod.snd))
    (h1 : S (k 1) = []) (h2 : S (k 2) = [])
    (h4 : S (k 4) = encodeNat s.1.length) (h5 : (S (k 5)).length = s.1.length)
    (h6 : S (k 6) = bitEncode (s.2.map Prod.fst ++ s.2.map Prod.snd))
    (h7 : bitDecode (α := List ℕ) (S (k 7)) = some t.1)
    (h8 : bitDecode (α := List ℕ) (S (k 8)) = some s.1) (h9 : S (k 9) = [])
    (he : ∀ i : Fin 22, 10 ≤ i.val → i ≠ 19 → i ≠ 21 → S (k i) = [])
    (hf : (S (k 19)).length = t.1.length) (hn : S (k 21) = encodeNat t.1.length)
    (hb : ∀ i : Fin 22, (S (k i)).length ≤ B) :
    Works (stackPreparedLeafMatch k) (preparedLeafMatchCost B) S
      ((bitDecode (α := List ℕ) (S (k 3))).bind fun rows =>
        if IsLeafMatch t s rows then some ((), preparedLeafMatchStore k S t rows) else none) := by
  cases h : bitDecode (α := List ℕ) (S (k 3)) with
  | none => exact stackPreparedLeafMatch_badFrames k S t B h he hn hb
  | some rows =>
    exact stackPreparedLeafMatch_run k S t s ht hs rows B h0 h1 h2 h h4 h5 h6 h7 h8 h9 he hf hn hb

/-- **The completed leaf fold retains the source vertex count in unary.**

Source: derived here. -/
theorem preparedLeafMatchStore_unary (k : Fin 22 ↪ K) (S : Store K) (t : TreeCode)
    (rows : List ℕ) (h : S (k 2) = []) :
    preparedLeafMatchStore k S t rows (k 2) = List.replicate t.1.length true := by
  change (update (update (setTwo S (k 19) (k 1) ((S (k 19)).drop t.1.length)
    (encodeNat (0 + t.1.length))) (k 2) (List.replicate t.1.length true ++ S (k 2)))
    (k 9) (bitEncode (leafTargets t rows).reverse)) (k 2) = _
  simp only [update_of_ne (k.injective.ne (by decide : (2 : Fin 22) ≠ 9)), update_self,
    h, List.append_nil]

/-- **The successful leaf fold preserves every stack except its counters and target word.**

Source: derived here. -/
theorem preparedLeafMatchStore_preserves (k : Fin 22 ↪ K) (S : Store K) (t : TreeCode)
    (rows : List ℕ) (j : K) (h19 : j ≠ k 19) (h1 : j ≠ k 1) (h2 : j ≠ k 2) (h9 : j ≠ k 9) :
    preparedLeafMatchStore k S t rows j = S j := by
  change (update (update (setTwo S (k 19) (k 1) ((S (k 19)).drop t.1.length)
    (encodeNat (0 + t.1.length))) (k 2) (List.replicate t.1.length true ++ S (k 2)))
    (k 9) (bitEncode (leafTargets t rows).reverse)) j = _
  simp only [setTwo, update_of_ne h19, update_of_ne h1, update_of_ne h2, update_of_ne h9]

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
