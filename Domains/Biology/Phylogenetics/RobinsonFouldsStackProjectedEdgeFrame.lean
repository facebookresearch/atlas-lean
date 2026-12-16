/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackLeftProjectedWord
public import Domains.Biology.Phylogenetics.RobinsonFouldsStackRightProjectedWord
public import Domains.Biology.Phylogenetics.RobinsonFouldsStackMaskAgreement
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackGuardedFrame
import Mathlib.Tactic.GCongr

/-!
# Emit a framed projected word exactly on an original oriented edge

Check adjacency using the original canonical key table. On an edge, compute
its complete projected word into private storage and prepend its frame.
Both variants preserve their input fields and the scratch buffers.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **The exact reversed projected word for an oriented pair.**

Source: derived here. -/
def edgeProjectionWord (t : TreeCode) {s : TreeCode} (a : TreeAudit s)
    (place : Leaf t → Fin s.1.length) (u v : Fin s.1.length) : List Bool :=
  ((leafVertices t).map fun l => a.mask (u, v) (place l)).reverse

/-- **The output chunk of one original oriented pair.** Nonedges emit no frame.

Source: derived here. -/
def edgeProjectionFrame (t : TreeCode) {s : TreeCode} (a : TreeAudit s)
    (place : Leaf t → Fin s.1.length) (u v : Fin s.1.length) : List Bool :=
  if (graph s).Adj u v then delimit (edgeProjectionWord t a place u v) else []

private theorem edgeProjectionWord_length (t : TreeCode) {s : TreeCode} (a : TreeAudit s)
    (place : Leaf t → Fin s.1.length) (u v : Fin s.1.length) :
    (edgeProjectionWord t a place u v).length ≤ t.1.length := by
  simp only [edgeProjectionWord, List.length_reverse, List.length_map, leafVertices]
  exact (List.length_filterMap_le _ _).trans_eq List.length_finRange

-- The first eighteen stacks are the left word emitter, whose payload is on stack 8.
def leftEdgeWordStacks (k : Fin 22 ↪ K) : Fin 18 ↪ K where
  toFun i := k (Fin.castLE (by decide : 18 ≤ 22) i)
  inj' := fun _ _ h => Fin.ext (congrArg (fun j : Fin 22 => j.val) (k.injective h))

-- Binary coordinates 18 and 19 are used only for adjacency. Physical ones are 0 and 1.
def leftEdgeAdjacencySlots : Fin 12 ↪ Fin 22 :=
  ⟨![18, 19, 9, 10, 11, 12, 13, 14, 20, 15, 16, 17], by decide⟩

/-- **Emit the left frame for an original adjacent pair.**

Source: derived here. -/
noncomputable def stackLeftEdgeFrame (k : Fin 22 ↪ K) : Program K Unit :=
  stackGuardedFrame (stackPreservedAdjacency (leftEdgeAdjacencySlots.trans k))
    (stackProjectLeftWord (leftEdgeWordStacks k)) (k 8) (k 21) (k 9)

-- The uniform budget, independent of the already accumulated frames.
def leftEdgeFrameCost (B : ℕ) : ℕ :=
  maskAdjacencyCost B B B + (leftProjectedWordCost B B B + (3 * B + 3))

/-- **Actual bounded frame emission for the original left graph and mask.**

Source: derived here. -/
theorem stackLeftEdgeFrame_run (k : Fin 22 ↪ K) (S : Store K) (t : TreeCode)
    (ht : SimpleEdgeList t) (a : TreeAudit t) (u v : Fin t.1.length) (raw : List Bool)
    (masks : List ℕ) (B : ℕ) (hraw : bitDecode (α := List ℕ) raw = some masks)
    (ha : a.mask = audMask masks)
    (h0 : (S (k 0)).length = u.val) (h1 : (S (k 1)).length = v.val) (h2 : S (k 2) = [])
    (h3 : (S (k 3)).length = t.1.length) (h4 : (S (k 4)).length = t.1.length * t.1.length)
    (h5 : S (k 5) = raw ++ List.replicate (t.1.length * t.1.length * t.1.length) false)
    (h6 : S (k 6) = bitEncode (t.2.map Prod.fst ++ t.2.map Prod.snd))
    (h7 : S (k 7) = []) (h8 : S (k 8) = [])
    (he : ∀ i : Fin 22, 9 ≤ i.val → i.val < 18 → S (k i) = [])
    (h18 : S (k 18) = encodeNat u.val) (h19 : S (k 19) = encodeNat v.val)
    (h20 : S (k 20) = bitEncode (t.2.map undirectedEdgeKey))
    (hb : ∀ i : Fin 22, i ≠ 21 → (S (k i)).length ≤ B) :
    Works (stackLeftEdgeFrame k) (leftEdgeFrameCost B) S
      (some ((), update S (k 21) (edgeProjectionFrame t a (fun l => l.val) u v ++ S (k 21)))) := by
  let ka := leftEdgeAdjacencySlots.trans k
  let kp := leftEdgeWordStacks k
  let Q := stackPreservedAdjacency ka
  let P := stackProjectLeftWord kp
  let word := edgeProjectionWord t a (fun l => l.val) u v
  have hn : t.1.length ≤ B := h3 ▸ hb 3 (by decide)
  have hs : ∀ i : Fin 12, 2 ≤ i.val → i ≠ 8 →
      9 ≤ (leftEdgeAdjacencySlots i).val ∧ (leftEdgeAdjacencySlots i).val < 18 := by decide
  have hAdj := stackPreservedAdjacency_run ka S t u v h18 h19 h20 fun i hi hne =>
    he _ (hs i hi hne).1 (hs i hi hne).2
  have hQ : Works Q (maskAdjacencyCost B B B) S (some (decide ((graph t).Adj u v), S)) := by
    apply hAdj.mono
    change maskAdjacencyCost (S (k 20)).length (S (k 18)).length (S (k 19)).length ≤ _
    have h20b := hb 20 (by decide)
    have h18b := hb 18 (by decide)
    have h19b := hb 19 (by decide)
    dsimp only [maskAdjacencyCost]
    gcongr
  have hProject := stackProjectLeftWord_run kp S t ht a u v raw masks hraw ha
    h0 h1 h2 h3 h4 h5 h6 h7 (fun i hi => he (Fin.castLE (by decide : 18 ≤ 22) i) hi i.isLt)
  change Works P (leftProjectedWordCost t.1.length (S (k 6)).length (S (k 5)).length) S
    (some ((), update S (k 8) (word ++ S (k 8)))) at hProject
  rw [h8, List.append_nil] at hProject
  have hP : Works P (leftProjectedWordCost B B B) S (some ((), update S (k 8) word)) := by
    apply hProject.mono
    have h6b := hb 6 (by decide)
    have h5b := hb 5 (by decide)
    dsimp only [leftProjectedWordCost, outputFoldCost, stackFramedOnceCost, maskAtCost]
    gcongr
  have hLen : word.length ≤ B := (edgeProjectionWord_length t a _ u v).trans hn
  have H := stackGuardedFrame_run Q P (k 8) (k 21) (k 9) (k.injective.ne (by decide))
    (k.injective.ne (by decide)) (k.injective.ne (by decide)) S _ word _ _ B h8
    (he 9 (by decide) (by decide)) hLen hQ (fun _ => hP)
  change Works (stackLeftEdgeFrame k) (leftEdgeFrameCost B) S
    (some ((), update S (k 21)
      ((if decide ((graph t).Adj u v) then delimit word else []) ++ S (k 21)))) at H
  simpa only [edgeProjectionFrame, word, decide_eq_true_eq] using H

-- The first twenty-three stacks are the right word emitter, with its payload on stack 10.
def rightEdgeWordStacks (k : Fin 27 ↪ K) : Fin 23 ↪ K where
  toFun i := k (Fin.castLE (by decide : 23 ≤ 27) i)
  inj' := fun _ _ h => Fin.ext (congrArg (fun j : Fin 27 => j.val) (k.injective h))

-- Original canonical target coordinates and edge keys, with existing scratch.
def rightEdgeAdjacencySlots : Fin 12 ↪ Fin 27 :=
  ⟨![23, 24, 11, 12, 13, 14, 15, 16, 25, 17, 18, 19], by decide⟩

/-- **Emit the matched right frame for an original adjacent pair.**

Source: derived here. -/
noncomputable def stackRightEdgeFrame (k : Fin 27 ↪ K) : Program K Unit :=
  stackGuardedFrame (stackPreservedAdjacency (rightEdgeAdjacencySlots.trans k))
    (stackProjectRightWord (rightEdgeWordStacks k)) (k 10) (k 26) (k 11)

-- The uniform budget, including the complete source leaf projection.
def rightEdgeFrameCost (B : ℕ) : ℕ :=
  maskAdjacencyCost B B B + (rightProjectedWordCost B B + (3 * B + 3))

/-- **Actual bounded frame emission with the original right graph and matched source order.**

Source: derived here. -/
theorem stackRightEdgeFrame_run (k : Fin 27 ↪ K) (S : Store K) (t s : TreeCode)
    (ht : SimpleEdgeList t) (u v : Fin s.1.length) (a : TreeAudit s) (rows : List ℕ)
    (hm : IsLeafMatch t s rows) (raw : List Bool) (masks : List ℕ) (B : ℕ)
    (hraw : bitDecode (α := List ℕ) raw = some masks) (ha : a.mask = audMask masks)
    (h0 : S (k 0) = bitEncode (t.2.map Prod.fst ++ t.2.map Prod.snd))
    (h1 : S (k 1) = []) (h2 : S (k 2) = [])
    (h3 : bitDecode (α := List ℕ) (S (k 3)) = some rows)
    (h4 : S (k 4) = encodeNat s.1.length) (h5 : (S (k 5)).length = s.1.length)
    (h6 : (S (k 6)).length = u.val) (h7 : (S (k 7)).length = v.val)
    (h8 : (S (k 8)).length = s.1.length * s.1.length)
    (h9 : S (k 9) = raw ++ List.replicate (s.1.length * s.1.length * s.1.length) false)
    (h10 : S (k 10) = []) (hf : (S (k 20)).length = t.1.length)
    (he : ∀ j : Fin 27, 11 ≤ j.val → j.val < 23 → j ≠ 20 → S (k j) = [])
    (h23 : S (k 23) = encodeNat u.val) (h24 : S (k 24) = encodeNat v.val)
    (h25 : S (k 25) = bitEncode (s.2.map undirectedEdgeKey))
    (hb : ∀ j : Fin 27, j ≠ 26 → (S (k j)).length ≤ B) :
    Works (stackRightEdgeFrame k) (rightEdgeFrameCost B) S
      (some ((), update S (k 26)
        (edgeProjectionFrame t a (targetVertex a rows) u v ++ S (k 26)))) := by
  let ka := rightEdgeAdjacencySlots.trans k
  let kp := rightEdgeWordStacks k
  let Q := stackPreservedAdjacency ka
  let P := stackProjectRightWord kp
  let word := edgeProjectionWord t a (targetVertex a rows) u v
  have hn : t.1.length ≤ B := hf ▸ hb 20 (by decide)
  have hs : ∀ i : Fin 12, 2 ≤ i.val → i ≠ 8 → 11 ≤ (rightEdgeAdjacencySlots i).val ∧
      (rightEdgeAdjacencySlots i).val < 23 ∧ rightEdgeAdjacencySlots i ≠ 20 := by decide
  have hAdj := stackPreservedAdjacency_run ka S s u v h23 h24 h25 fun i hi hne =>
    he _ (hs i hi hne).1 (hs i hi hne).2.1 (hs i hi hne).2.2
  have hQ : Works Q (maskAdjacencyCost B B B) S (some (decide ((graph s).Adj u v), S)) := by
    apply hAdj.mono
    change maskAdjacencyCost (S (k 25)).length (S (k 23)).length (S (k 24)).length ≤ _
    have h25b := hb 25 (by decide)
    have h23b := hb 23 (by decide)
    have h24b := hb 24 (by decide)
    dsimp only [maskAdjacencyCost]
    gcongr
  have hE (i : Fin 23) (hi : 11 ≤ i.val) (h20 : i ≠ 20) : S (kp i) = [] := by
    let j : Fin 27 := Fin.castLE (by decide : 23 ≤ 27) i
    have hne : j ≠ 20 := fun H => h20 (Fin.ext (congrArg (fun x : Fin 27 => x.val) H))
    exact he j hi i.isLt hne
  have hBound (i : Fin 23) (_ : i ≠ 10) : (S (kp i)).length ≤ B := by
    let j : Fin 27 := Fin.castLE (by decide : 23 ≤ 27) i
    have hj : j.val < 23 := i.isLt
    have hne : j ≠ 26 := by intro H; rw [H] at hj; omega
    exact hb j hne
  have hProject := stackProjectRightWord_run kp S t s ht u v a rows hm raw masks B hraw ha
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 hf hE hBound
  change Works P (rightProjectedWordCost t.1.length B) S
    (some ((), update S (k 10) (word ++ S (k 10)))) at hProject
  rw [h10, List.append_nil] at hProject
  have hP : Works P (rightProjectedWordCost B B) S (some ((), update S (k 10) word)) := by
    apply hProject.mono
    dsimp only [rightProjectedWordCost, outputFoldCost]
    gcongr
  have hLen : word.length ≤ B := (edgeProjectionWord_length t a _ u v).trans hn
  have H := stackGuardedFrame_run Q P (k 10) (k 26) (k 11) (k.injective.ne (by decide))
    (k.injective.ne (by decide)) (k.injective.ne (by decide)) S _ word _ _ B h10
    (he 11 (by decide) (by decide) (by decide)) hLen hQ (fun _ => hP)
  change Works (stackRightEdgeFrame k) (rightEdgeFrameCost B) S
    (some ((), update S (k 26)
      ((if decide ((graph s).Adj u v) then delimit word else []) ++ S (k 26)))) at H
  simpa only [edgeProjectionFrame, word, decide_eq_true_eq] using H

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
