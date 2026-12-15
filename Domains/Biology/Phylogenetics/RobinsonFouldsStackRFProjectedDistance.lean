/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackRFLeafMatch
public import Domains.Biology.Phylogenetics.RobinsonFouldsStackProjectedDistance
import Mathlib.Tactic.GCongr

/-!
# Compare the exact projected RF split distance after leaf verification

The program reuses the checked source count and endpoints, the original row
word, and both padded mask tables. The two emitters have disjoint scratch
and output stacks. The final signed check reads the original threshold words.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- Keep the tree-and-leaf slots unchanged when adding the distance workspaces.
def rfLeafPhaseSlots (k : Fin 171 ↪ K) : Fin 117 ↪ K where
  toFun i := k (Fin.castLE (by decide : 117 ≤ 171) i)
  inj' := fun _ _ h => Fin.ext (congrArg (fun j : Fin 171 => j.val) (k.injective h))

-- The original input words, public prepared data and disjoint private distance scratch.
def rfLeftFrameSlots : Fin 26 ↪ Fin 171 :=
  ⟨![117, 118, 119, 105, 23, 24, 19, 120, 121, 122, 123, 124, 125, 126, 127, 128,
    129, 130, 131, 132, 18, 137, 133, 134, 135, 136], by decide⟩

def rfRightFrameSlots : Fin 31 ↪ Fin 171 :=
  ⟨![19, 138, 139, 1, 60, 61, 140, 141, 67, 68, 142, 143, 144, 145, 146, 147, 148,
    149, 150, 151, 105, 152, 153, 154, 155, 62, 160, 156, 157, 158, 159], by decide⟩

def rfDisagreementSlots : Fin 10 ↪ Fin 171 := ⟨![137, 160, 161, 162, 163, 164, 165, 166, 167, 168],
  by decide⟩

def rfThresholdSlots : Fin 5 ↪ Fin 171 := ⟨![161, 4, 0, 169, 170], by decide⟩

-- Assemble the two emitters and the exact raw signed comparison.
noncomputable def stackRFProjectedDistance (k : Fin 171 ↪ K) : Program K Bool :=
  stackCompareProjectedDistance (stackProjectLeftFrames (rfLeftFrameSlots.trans k))
    (stackProjectRightFrames (rfRightFrameSlots.trans k)) (rfDisagreementSlots.trans k)
    (rfThresholdSlots.trans k)

-- Uniform budget for both emitters followed by comparison.
def rfProjectedDistanceCost (B : ℕ) : ℕ :=
  outputFoldCost B (outputFoldCost B (leftEdgeFrameCost B)) +
    (outputFoldCost B (outputFoldCost B (rightEdgeFrameCost B)) + projectedComparisonCost B)

/-- **Actual bounded RF comparison on an accepted original leaf matching.** Its result includes
exact rejection for malformed raw threshold-sign words.

Source: derived here. -/
theorem stackRFProjectedDistance_run {t s : TreeCode} (k : Fin 171 ↪ K) (T : Store K)
    (a : TreeAudit t) (b : TreeAudit s) (rows lm rm : List ℕ) (lraw rraw : List Bool) (B : ℕ)
    (ht : SimpleEdgeList t) (hm : IsLeafMatch t s rows)
    (hLRaw : bitDecode (α := List ℕ) lraw = some lm)
    (hRRaw : bitDecode (α := List ℕ) rraw = some rm)
    (ha : a.mask = audMask lm) (hb : b.mask = audMask rm)
    (hRow : bitDecode (α := List ℕ) (T (k 1)) = some rows)
    (hLKeys : T (k 18) = bitEncode (t.2.map undirectedEdgeKey))
    (hRKeys : T (k 62) = bitEncode (s.2.map undirectedEdgeKey))
    (hEnds : T (k 19) = bitEncode (t.2.map Prod.fst ++ t.2.map Prod.snd))
    (hLCount : (T (k 105)).length = t.1.length) (hRCount : (T (k 61)).length = s.1.length)
    (hRBin : T (k 60) = encodeNat s.1.length)
    (hLSq : (T (k 23)).length = t.1.length * t.1.length)
    (hRSq : (T (k 67)).length = s.1.length * s.1.length)
    (hLM : T (k 24) = lraw ++ List.replicate (t.1.length * t.1.length * t.1.length) false)
    (hRM : T (k 68) = rraw ++ List.replicate (s.1.length * s.1.length * s.1.length) false)
    (he : ∀ i : Fin 171, 117 ≤ i.val → T (k i) = [])
    (hLen : ∀ i : Fin 171, i ≠ 17 → i ≠ 104 → i ≠ 106 → (T (k i)).length ≤ B) :
    (stackRFProjectedDistance k).Runs (rfProjectedDistanceCost B) T
      (fun ans _ => ans = (bitDecode (α := Bool) (T (k 4))).map fun sign =>
        decide ((maskDistance a b rows : ℤ) ≤
          if sign then -(decodeNat (T (k 0)) : ℤ) else (decodeNat (T (k 0)) : ℤ))) := by
  let l := rfLeftFrameSlots.trans k
  let r := rfRightFrameSlots.trans k
  let c := rfDisagreementSlots.trans k
  let h := rfThresholdSlots.trans k
  let A := outputFoldCost B (outputFoldCost B (leftEdgeFrameCost B))
  let C := outputFoldCost B (outputFoldCost B (rightEdgeFrameCost B))
  let U := update T (c 0) (projectedFrameList t a (fun v => v.val))
  let V := projectedPairStore c T a b rows
  have hLBound (j : Fin 26) : (T (l j)).length ≤ B := by
    have H : ∀ i : Fin 26, rfLeftFrameSlots i ≠ 17 ∧ rfLeftFrameSlots i ≠ 104 ∧
        rfLeftFrameSlots i ≠ 106 := by decide
    exact hLen _ (H j).1 (H j).2.1 (H j).2.2
  have hRBound (j : Fin 31) : (T (r j)).length ≤ B := by
    have H : ∀ i : Fin 31, rfRightFrameSlots i ≠ 17 ∧ rfRightFrameSlots i ≠ 104 ∧
        rfRightFrameSlots i ≠ 106 := by decide
    exact hLen _ (H j).1 (H j).2.1 (H j).2.2
  have hn : t.1.length ≤ B := by
    have H : (T (k 105)).length ≤ B := hLBound 3
    rwa [← hLCount]
  have hn' : s.1.length ≤ B := by
    have H : (T (k 61)).length ≤ B := hRBound 5
    rwa [← hRCount]
  have hL (i : Fin 26) (hi : i.val ≤ 2 ∨ (7 ≤ i.val ∧ i.val < 20) ∨ 22 ≤ i.val) :
      T (l i) = [] := by
    have H : ∀ i : Fin 26, i.val ≤ 2 ∨ (7 ≤ i.val ∧ i.val < 20) ∨ 22 ≤ i.val →
        117 ≤ (rfLeftFrameSlots i).val := by decide
    exact he _ (H i hi)
  have hU (i : Fin 31) : U (r i) = T (r i) := by
    have H : ∀ i : Fin 31, rfRightFrameSlots i ≠ rfDisagreementSlots 0 := by decide
    exact update_of_ne (k.injective.ne (H i)) _ _
  have hR (i : Fin 31) (hi : (1 ≤ i.val ∧ i.val ≤ 2) ∨ i = 6 ∨ i = 7 ∨
      (10 ≤ i.val ∧ i.val < 23 ∧ i ≠ 20) ∨ i = 23 ∨ i = 24 ∨ 27 ≤ i.val) : U (r i) = [] := by
    have H : ∀ i : Fin 31, (1 ≤ i.val ∧ i.val ≤ 2) ∨ i = 6 ∨ i = 7 ∨
        (10 ≤ i.val ∧ i.val < 23 ∧ i ≠ 20) ∨ i = 23 ∨ i = 24 ∨ 27 ≤ i.val →
        117 ≤ (rfRightFrameSlots i).val := by decide
    exact (hU i).trans (he _ (H i hi))
  have hLeft := stackProjectLeftFrames_run l T t ht a lraw lm B hLRaw ha hLCount hLSq hLM hEnds
    hLKeys hL (fun j _ => hLBound j)
  have hLeft' : Works (stackProjectLeftFrames l) A T (some ((), U)) := by
    have H : T (l 21) = [] := he 137 (by decide)
    rw [H, List.append_nil] at hLeft
    apply hLeft.mono
    dsimp only [A, outputFoldCost]
    gcongr
  have hRight := stackProjectRightFrames_run r U t s ht b rows hm rraw rm B hRRaw hb
    ((hU 0).trans hEnds) (by rw [hU 3]; exact hRow) ((hU 4).trans hRBin)
    ((congrArg List.length (hU 5)).trans hRCount) ((congrArg List.length (hU 8)).trans hRSq)
    ((hU 9).trans hRM) ((congrArg List.length (hU 20)).trans hLCount) ((hU 25).trans hRKeys)
    hR (fun i _ => (congrArg List.length (hU i)).trans_le (hRBound i))
  have hRight' : Works (stackProjectRightFrames r) C U (some ((), V)) := by
    have H : U (r 26) = [] := (hU 26).trans (he 160 (by decide))
    rw [H, List.append_nil] at hRight
    apply hRight.mono
    dsimp only [C, outputFoldCost]
    gcongr
  have hV (i : Fin 171) (h₁ : i ≠ rfDisagreementSlots 0) (h₂ : i ≠ rfDisagreementSlots 1) :
      V (k i) = T (k i) := by
    simp only [V, projectedPairStore, setTwo]
    have H₁ : k i ≠ c 0 := k.injective.ne h₁
    have H₂ : k i ≠ c 1 := k.injective.ne h₂
    rw [update_of_ne H₂, update_of_ne H₁]
  have hCompare (i : Fin 10) (hi : 2 ≤ i.val) : V (c i) = [] := by
    have H : ∀ j : Fin 10, 2 ≤ j.val → 161 ≤ (rfDisagreementSlots j).val := by decide
    have hz : i ≠ 0 := by intro e; rw [e] at hi; omega
    have ho : i ≠ 1 := by intro e; rw [e] at hi; omega
    exact (hV _ (rfDisagreementSlots.injective.ne hz) (rfDisagreementSlots.injective.ne ho)).trans
      (he _ ((by omega : ∀ n : ℕ, 161 ≤ n → 117 ≤ n) _ (H i hi)))
  have hMag : V (h 2) = T (k 0) := hV 0 (by decide) (by decide)
  have hMagLen : (V (h 2)).length ≤ B := (congrArg List.length hMag).trans_le
    (hLen 0 (by decide) (by decide) (by decide))
  have H := stackCompareProjectedDistance_raw_run _ _ c h T a b rows A C B hLeft' hRight'
    hn hn' rfl hCompare hMagLen
    ((hV 169 (by decide) (by decide)).trans (he 169 (by decide)))
    ((hV 170 (by decide) (by decide)).trans (he 170 (by decide)))
  change (stackRFProjectedDistance k).Runs (rfProjectedDistanceCost B) T
    (fun ans _ => ans = (bitDecode (α := Bool) (V (h 1))).map fun sign =>
      decide ((maskDistance a b rows : ℤ) ≤
        if sign then -(decodeNat (V (h 2)) : ℤ) else (decodeNat (V (h 2)) : ℤ))) at H
  have hSign : V (h 1) = T (k 4) := hV 4 (by decide) (by decide)
  rwa [hSign, hMag] at H

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
