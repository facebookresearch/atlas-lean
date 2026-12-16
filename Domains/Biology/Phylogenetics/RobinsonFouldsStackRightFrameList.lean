/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsProjectedFrameListMath
import Mathlib.Tactic.FinCases

/-!
# Emit all original matched right projected split frames

Enumerate the ordered pairs of target vertices with separate physical
counters. Each original adjacent pair emits a reverse-leaf word in the
source ordering, using the checked original leaf rows for the placement.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- The local right edge row occupies the first twenty-seven stacks.
def rightFrameRowStacks (k : Fin 31 ↪ K) : Fin 27 ↪ K where
  toFun i := k (Fin.castLE (by decide : 27 ≤ 31) i)
  inj' := fun _ _ h => Fin.ext (congrArg (fun j : Fin 31 => j.val) (k.injective h))

-- Load both physical and canonical target coordinates with separate private counters.
def rightFrameOuterSlots : Fin 6 ↪ Fin 31 := ⟨![5, 27, 23, 6, 28, 26], by decide⟩

def rightFrameInnerSlots : Fin 6 ↪ Fin 31 := ⟨![5, 29, 24, 7, 30, 26], by decide⟩

/-- **Emit the entire matched right projected side list in the original reversal layout.**

Source: derived here. -/
noncomputable def stackProjectRightFrames (k : Fin 31 ↪ K) : Program K Unit :=
  foldChunkSquare (rightFrameOuterSlots.trans k) (rightFrameInnerSlots.trans k)
    (stackRightEdgeFrame (rightFrameRowStacks k))

/-- **Actual bounded right frame-list emission from the original graph and matching.**

Source: derived here. -/
theorem stackProjectRightFrames_run (k : Fin 31 ↪ K) (S : Store K) (t s : TreeCode)
    (ht : SimpleEdgeList t) (a : TreeAudit s) (rows : List ℕ) (hm : IsLeafMatch t s rows)
    (raw : List Bool) (masks : List ℕ) (B : ℕ)
    (hraw : bitDecode (α := List ℕ) raw = some masks) (ha : a.mask = audMask masks)
    (h0 : S (k 0) = bitEncode (t.2.map Prod.fst ++ t.2.map Prod.snd))
    (h3 : bitDecode (α := List ℕ) (S (k 3)) = some rows)
    (h4 : S (k 4) = encodeNat s.1.length) (h5 : (S (k 5)).length = s.1.length)
    (h8 : (S (k 8)).length = s.1.length * s.1.length)
    (h9 : S (k 9) = raw ++ List.replicate (s.1.length * s.1.length * s.1.length) false)
    (hf : (S (k 20)).length = t.1.length) (h25 : S (k 25) = bitEncode (s.2.map undirectedEdgeKey))
    (he : ∀ i : Fin 31, (1 ≤ i.val ∧ i.val ≤ 2) ∨ i = 6 ∨ i = 7 ∨
        (10 ≤ i.val ∧ i.val < 23 ∧ i ≠ 20) ∨ i = 23 ∨ i = 24 ∨ 27 ≤ i.val → S (k i) = [])
    (hb : ∀ i : Fin 31, i ≠ 26 → (S (k i)).length ≤ B) :
    Works (stackProjectRightFrames k)
      (outputFoldCost s.1.length (outputFoldCost s.1.length (rightEdgeFrameCost B))) S
      (some ((), update S (k 26)
        (projectedFrameList t a (targetVertex a rows) ++ S (k 26)))) := by
  let n := s.1.length
  let A := rightFrameOuterSlots.trans k
  let D := rightFrameInnerSlots.trans k
  let R := rightFrameRowStacks k
  let P := stackRightEdgeFrame R
  let chunks := edgeProjectionFrame t a (targetVertex a rows)
  have hnB : n ≤ B := by
    have h := hb 5 (by decide)
    rw [h5] at h
    exact h
  have lenBound (i : Fin n) : (encodeNat i.val).length ≤ B := by
    rw [BinaryNatEncoding.length_encodeNat, Nat.size_le]
    exact (i.isLt.le.trans hnB).trans_lt (Nat.lt_pow_self (by decide : 1 < 2))
  have hA (i : Fin 6) (h₀ : 1 ≤ i.val) (h₁ : i.val ≤ 4) : S (A i) = [] := by
    fin_cases i
    · exact ((by decide : ¬ 1 ≤ (0 : Fin 6).val) h₀).elim
    · exact he 27 (by decide)
    · exact he 23 (by decide)
    · exact he 6 (by decide)
    · exact he 28 (by decide)
    · exact ((by decide : ¬ (5 : Fin 6).val ≤ 4) h₁).elim
  apply foldChunkSquare_run A D P S n (rightEdgeFrameCost B) chunks rfl h5 hA
  intro u
  let outA := chunkPrefix (squareOuterChunk chunks) u.val ++ S (A 5)
  let T := outputFoldStore A S u.val outA
  have hT (i : Fin 31) (h₁ : i ≠ 27) (h₂ : i ≠ 23) (h₃ : i ≠ 6) (h₅ : i ≠ 26) :
      T (k i) = S (k i) := outputFoldStore_same A S u.val outA (k i)
    (k.injective.ne h₁) (k.injective.ne h₂) (k.injective.ne h₃) (k.injective.ne h₅)
  have hD (i : Fin 6) (h₀ : 1 ≤ i.val) (h₁ : i.val ≤ 4) : T (D i) = [] := by
    fin_cases i
    · exact ((by decide : ¬ 1 ≤ (0 : Fin 6).val) h₀).elim
    · exact (hT 29 (by decide) (by decide) (by decide) (by decide)).trans (he 29 (by decide))
    · exact (hT 24 (by decide) (by decide) (by decide) (by decide)).trans (he 24 (by decide))
    · exact (hT 7 (by decide) (by decide) (by decide) (by decide)).trans (he 7 (by decide))
    · exact (hT 30 (by decide) (by decide) (by decide) (by decide)).trans (he 30 (by decide))
    · exact ((by decide : ¬ (5 : Fin 6).val ≤ 4) h₁).elim
  refine ⟨(congrArg List.length (hT 5 (by decide) (by decide) (by decide) (by decide))).trans h5,
    hD, ?_⟩
  intro v
  let outD := chunkPrefix (chunks u) v.val ++ T (D 5)
  let U := outputFoldStore D T v.val outD
  have hU (i : Fin 31) (h₁ : i ≠ 29) (h₂ : i ≠ 24) (h₃ : i ≠ 7) (h₅ : i ≠ 26) :
      U (k i) = T (k i) := outputFoldStore_same D T v.val outD (k i)
    (k.injective.ne h₁) (k.injective.ne h₂) (k.injective.ne h₃) (k.injective.ne h₅)
  have hSame (i : Fin 31)
      (hs : i ≠ 27 ∧ i ≠ 29 ∧ i ≠ 23 ∧ i ≠ 24 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 26) :
      U (k i) = S (k i) := by
    obtain ⟨h27, h29, h23, h24, h6, h7, h26⟩ := hs
    exact (hU i h29 h24 h7 h26).trans (hT i h27 h23 h6 h26)
  have hU6 : (U (k 6)).length = u.val := by
    rw [hU 6 (by decide) (by decide) (by decide) (by decide)]
    exact outputFoldStore_unary A S u.val outA (he 6 (by decide))
  have hU7 : (U (k 7)).length = v.val :=
    outputFoldStore_unary D T v.val outD (hD 3 (by decide) (by decide))
  have hU23 : U (k 23) = encodeNat u.val :=
    (hU 23 (by decide) (by decide) (by decide) (by decide)).trans
      (outputFoldStore_binary A S u.val outA)
  have hU24 : U (k 24) = encodeNat v.val := outputFoldStore_binary D T v.val outD
  have hE (i : Fin 27) (hi : 11 ≤ i.val) (hh : i.val < 23) (h20 : i ≠ 20) : U (R i) = [] := by
    let j : Fin 31 := Fin.castLE (by decide : 27 ≤ 31) i
    have hlo : 11 ≤ j.val := hi
    have hhi : j.val < 23 := hh
    have h20' : j ≠ 20 := fun H => h20 (Fin.ext (congrArg (fun x : Fin 31 => x.val) H))
    have h27 : j ≠ 27 := by intro H; rw [H] at hhi; omega
    have h29 : j ≠ 29 := by intro H; rw [H] at hhi; omega
    have h23 : j ≠ 23 := by intro H; rw [H] at hhi; omega
    have h24 : j ≠ 24 := by intro H; rw [H] at hhi; omega
    have h6 : j ≠ 6 := by intro H; rw [H] at hlo; omega
    have h7 : j ≠ 7 := by intro H; rw [H] at hlo; omega
    have h26 : j ≠ 26 := by intro H; rw [H] at hhi; omega
    exact (hSame j ⟨h27, h29, h23, h24, h6, h7, h26⟩).trans
      (he j (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hhi, h20'⟩)))))
  have hB (i : Fin 27) (hi : i ≠ 26) : (U (R i)).length ≤ B := by
    let j : Fin 31 := Fin.castLE (by decide : 27 ≤ 31) i
    have hlt : j.val < 27 := i.isLt
    have h27 : j ≠ 27 := by intro H; rw [H] at hlt; omega
    have h29 : j ≠ 29 := by intro H; rw [H] at hlt; omega
    have h26 : j ≠ 26 := fun h => hi (Fin.ext (congrArg (fun x : Fin 31 => x.val) h))
    change (U (k j)).length ≤ B
    by_cases h6 : j = 6
    · rw [h6, hU6]
      exact u.isLt.le.trans hnB
    by_cases h7 : j = 7
    · rw [h7, hU7]
      exact v.isLt.le.trans hnB
    by_cases h23 : j = 23
    · rw [h23, hU23]
      exact lenBound u
    by_cases h24 : j = 24
    · rw [h24, hU24]
      exact lenBound v
    rw [hSame j ⟨h27, h29, h23, h24, h6, h7, h26⟩]
    exact hb j h26
  have h3' : U (R 3) = S (k 3) := hSame 3 (by decide)
  exact stackRightEdgeFrame_run R U t s ht u v a rows hm raw masks B hraw ha
    ((hSame 0 (by decide)).trans h0) ((hSame 1 (by decide)).trans (he 1 (by decide)))
    ((hSame 2 (by decide)).trans (he 2 (by decide))) (by rwa [h3'])
    ((hSame 4 (by decide)).trans h4) ((congrArg List.length (hSame 5 (by decide))).trans h5)
    hU6 hU7 ((congrArg List.length (hSame 8 (by decide))).trans h8)
    ((hSame 9 (by decide)).trans h9) ((hSame 10 (by decide)).trans (he 10 (by decide)))
    ((congrArg List.length (hSame 20 (by decide))).trans hf) hE hU23 hU24
    ((hSame 25 (by decide)).trans h25) hB

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
