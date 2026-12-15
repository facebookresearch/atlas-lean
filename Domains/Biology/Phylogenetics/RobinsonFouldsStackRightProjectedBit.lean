/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackMappedMaskBit
import Mathlib.Tactic.GCongr

/-!
# Emit the original right-tree mask bit for a source leaf

The same degree-one source test is used for both trees. A source leaf's
verified original row names its matched vertex in the right tree. Its
mask bit is emitted at that vertex, while a nonleaf emits nothing.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- Classify the current original source vertex before looking up a right-tree index.
def rightProjectionDegreeSlots : Fin 7 ↪ Fin 20 := ⟨![0, 1, 13, 14, 15, 16, 17], by decide⟩

/-- **Emit the original matched-side bit only at a source leaf.**

Source: derived here. -/
noncomputable def stackProjectRightBit (k : Fin 20 ↪ K) : Program K Unit :=
  stackGuardedBit (stackFramedOnce (rightProjectionDegreeSlots.trans k))
    (stackMappedMaskBit k) (k 10)

/-- **Actual bounded one-vertex projection on the original right-tree mask.** The verified
original matching identifies the position precisely; no fallback position is used for a leaf.

Source: derived here. -/
theorem stackProjectRightBit_run (k : Fin 20 ↪ K) (S : Store K) (t s : TreeCode)
    (ht : SimpleEdgeList t) (i : Fin t.1.length) (u v : Fin s.1.length)
    (a : TreeAudit s) (rows : List ℕ) (hm : IsLeafMatch t s rows)
    (raw : List Bool) (masks : List ℕ) (B : ℕ)
    (hr : bitDecode (α := List ℕ) raw = some masks) (ha : a.mask = audMask masks)
    (h0 : S (k 0) = bitEncode (t.2.map Prod.fst ++ t.2.map Prod.snd))
    (h1 : S (k 1) = encodeNat i.val) (h2 : (S (k 2)).length = i.val)
    (h3 : bitDecode (α := List ℕ) (S (k 3)) = some rows)
    (h4 : S (k 4) = encodeNat s.1.length) (h5 : (S (k 5)).length = s.1.length)
    (h6 : (S (k 6)).length = u.val) (h7 : (S (k 7)).length = v.val)
    (h8 : (S (k 8)).length = s.1.length * s.1.length)
    (h9 : S (k 9) = raw ++ List.replicate (s.1.length * s.1.length * s.1.length) false)
    (he : ∀ j : Fin 20, 11 ≤ j.val → S (k j) = [])
    (hb : ∀ j : Fin 20, j ≠ 10 → (S (k j)).length ≤ B) :
    Works (stackProjectRightBit k) (stackFramedOnceCost B B + (mappedMaskBitCost B + 1)) S
      (some ((), if h : (graph t).degree i = 1 then
        update S (k 10) (a.mask (u, v) (targetVertex a rows ⟨i, h⟩) :: S (k 10)) else S)) := by
  let d := rightProjectionDegreeSlots.trans k
  let D := stackFramedOnce d
  have hScope : ∀ j : Fin 7, 2 ≤ j.val → 11 ≤ (rightProjectionDegreeSlots j).val := by decide
  have hd := stackLeafDegree_run d S t ht i h0 h1 (fun j hj => he _ (hScope j hj))
  have hD : Works D (stackFramedOnceCost B B) S (some (decide ((graph t).degree i = 1), S)) := by
    apply hd.mono
    have h0b := hb 0 (by decide)
    have h1b := hb 1 (by decide)
    change stackFramedOnceCost (S (k 0)).length (S (k 1)).length ≤ stackFramedOnceCost B B
    dsimp only [stackFramedOnceCost]
    gcongr
  by_cases hLeaf : (graph t).degree i = 1
  · obtain ⟨w, hw, _⟩ := hm.2.1 ⟨i, hLeaf⟩
    have hBit := stackMappedMaskBit_run k S u v w.val rows i.val raw masks B hr h2 h3 hw
      h4 h5 h6 h7 h8 h9 he hb
    rw [decide_eq_true hLeaf] at hD
    have h := stackGuardedBit_run D (stackMappedMaskBit k) (k 10) S true _ _ _ hD (fun _ => hBit)
    rw [dite_eq_left hLeaf, targetVertex_eq a rows hw, ha]
    exact h
  · rw [decide_eq_false hLeaf] at hD
    have h := stackGuardedBit_run D (stackMappedMaskBit k) (k 10) S false false _
      (mappedMaskBitCost B) hD (fun H => by cases H)
    rw [dite_eq_right hLeaf]
    exact h

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
