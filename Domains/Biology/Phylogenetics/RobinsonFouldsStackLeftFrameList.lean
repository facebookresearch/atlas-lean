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
# Emit all original left projected split frames

The two loops expose both canonical and physical coordinates for each
ordered pair. The row tests original adjacency and emits the reverse-leaf
word if appropriate. Both physical counts and every prepared input survive.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- The local edge row occupies the first twenty-two stacks.
def leftFrameRowStacks (k : Fin 26 ↪ K) : Fin 22 ↪ K where
  toFun i := k (Fin.castLE (by decide : 22 ≤ 26) i)
  inj' := fun _ _ h => Fin.ext (congrArg (fun j : Fin 26 => j.val) (k.injective h))

-- Each coordinate uses the same physical count and the same output, but private counters.
def leftFrameOuterSlots : Fin 6 ↪ Fin 26 := ⟨![3, 22, 18, 0, 23, 21], by decide⟩

def leftFrameInnerSlots : Fin 6 ↪ Fin 26 := ⟨![3, 24, 19, 1, 25, 21], by decide⟩

/-- **Emit the entire left projected side list in the original reversal layout.**

Source: derived here. -/
noncomputable def stackProjectLeftFrames (k : Fin 26 ↪ K) : Program K Unit :=
  foldChunkSquare (leftFrameOuterSlots.trans k) (leftFrameInnerSlots.trans k)
    (stackLeftEdgeFrame (leftFrameRowStacks k))

/-- **Actual bounded left frame-list emission from the original graph and mask table.**

Source: derived here. -/
theorem stackProjectLeftFrames_run (k : Fin 26 ↪ K) (S : Store K) (t : TreeCode)
    (ht : SimpleEdgeList t) (a : TreeAudit t) (raw : List Bool) (masks : List ℕ) (B : ℕ)
    (hraw : bitDecode (α := List ℕ) raw = some masks) (ha : a.mask = audMask masks)
    (h3 : (S (k 3)).length = t.1.length) (h4 : (S (k 4)).length = t.1.length * t.1.length)
    (h5 : S (k 5) = raw ++ List.replicate (t.1.length * t.1.length * t.1.length) false)
    (h6 : S (k 6) = bitEncode (t.2.map Prod.fst ++ t.2.map Prod.snd))
    (h20 : S (k 20) = bitEncode (t.2.map undirectedEdgeKey))
    (he : ∀ i : Fin 26, i.val ≤ 2 ∨ (7 ≤ i.val ∧ i.val < 20) ∨ 22 ≤ i.val → S (k i) = [])
    (hb : ∀ j : Fin 26, j ≠ 21 → (S (k j)).length ≤ B) :
    Works (stackProjectLeftFrames k)
      (outputFoldCost t.1.length (outputFoldCost t.1.length (leftEdgeFrameCost B))) S
      (some ((), update S (k 21)
        (projectedFrameList t a (fun l => l.val) ++ S (k 21)))) := by
  let n := t.1.length
  let A := leftFrameOuterSlots.trans k
  let D := leftFrameInnerSlots.trans k
  let R := leftFrameRowStacks k
  let P := stackLeftEdgeFrame R
  let chunks := edgeProjectionFrame t a (fun l => l.val)
  have hnB : n ≤ B := by
    have h := hb 3 (by decide)
    rw [h3] at h
    exact h
  have lenBound (i : Fin n) : (encodeNat i.val).length ≤ B := by
    rw [BinaryNatEncoding.length_encodeNat, Nat.size_le]
    exact (i.isLt.le.trans hnB).trans_lt (Nat.lt_pow_self (by decide : 1 < 2))
  have hA (i : Fin 6) (h₀ : 1 ≤ i.val) (h₁ : i.val ≤ 4) : S (A i) = [] := by
    fin_cases i
    · exact ((by decide : ¬ 1 ≤ (0 : Fin 6).val) h₀).elim
    · exact he 22 (by decide)
    · exact he 18 (by decide)
    · exact he 0 (by decide)
    · exact he 23 (by decide)
    · exact ((by decide : ¬ (5 : Fin 6).val ≤ 4) h₁).elim
  apply foldChunkSquare_run A D P S n (leftEdgeFrameCost B) chunks rfl h3 hA
  intro u
  let outA := chunkPrefix (squareOuterChunk chunks) u.val ++ S (A 5)
  let T := outputFoldStore A S u.val outA
  have hT (i : Fin 26) (h₁ : i ≠ 22) (h₂ : i ≠ 18) (h₃ : i ≠ 0) (h₅ : i ≠ 21) :
      T (k i) = S (k i) := outputFoldStore_same A S u.val outA (k i)
    (k.injective.ne h₁) (k.injective.ne h₂) (k.injective.ne h₃) (k.injective.ne h₅)
  have hD (i : Fin 6) (h₀ : 1 ≤ i.val) (h₁ : i.val ≤ 4) : T (D i) = [] := by
    fin_cases i
    · exact ((by decide : ¬ 1 ≤ (0 : Fin 6).val) h₀).elim
    · exact (hT 24 (by decide) (by decide) (by decide) (by decide)).trans (he 24 (by decide))
    · exact (hT 19 (by decide) (by decide) (by decide) (by decide)).trans (he 19 (by decide))
    · exact (hT 1 (by decide) (by decide) (by decide) (by decide)).trans (he 1 (by decide))
    · exact (hT 25 (by decide) (by decide) (by decide) (by decide)).trans (he 25 (by decide))
    · exact ((by decide : ¬ (5 : Fin 6).val ≤ 4) h₁).elim
  refine ⟨(congrArg List.length (hT 3 (by decide) (by decide) (by decide) (by decide))).trans h3,
    hD, ?_⟩
  intro v
  let outD := chunkPrefix (chunks u) v.val ++ T (D 5)
  let U := outputFoldStore D T v.val outD
  have hU (i : Fin 26) (h₁ : i ≠ 24) (h₂ : i ≠ 19) (h₃ : i ≠ 1) (h₅ : i ≠ 21) :
      U (k i) = T (k i) := outputFoldStore_same D T v.val outD (k i)
    (k.injective.ne h₁) (k.injective.ne h₂) (k.injective.ne h₃) (k.injective.ne h₅)
  have hSame (i : Fin 26) (h22 : i ≠ 22) (h24 : i ≠ 24) (h18 : i ≠ 18) (h19 : i ≠ 19)
      (h0 : i ≠ 0) (h1 : i ≠ 1) (h21 : i ≠ 21) : U (k i) = S (k i) :=
    (hU i h24 h19 h1 h21).trans (hT i h22 h18 h0 h21)
  have hU0 : (U (k 0)).length = u.val := by
    rw [hU 0 (by decide) (by decide) (by decide) (by decide)]
    exact outputFoldStore_unary A S u.val outA (he 0 (by decide))
  have hU1 : (U (k 1)).length = v.val :=
    outputFoldStore_unary D T v.val outD (hD 3 (by decide) (by decide))
  have hU18 : U (k 18) = encodeNat u.val :=
    (hU 18 (by decide) (by decide) (by decide) (by decide)).trans
      (outputFoldStore_binary A S u.val outA)
  have hU19 : U (k 19) = encodeNat v.val := outputFoldStore_binary D T v.val outD
  have hE (i : Fin 22) (hi : 9 ≤ i.val) (hh : i.val < 18) : U (R i) = [] := by
    let j : Fin 26 := Fin.castLE (by decide : 22 ≤ 26) i
    have hlo : 9 ≤ j.val := hi
    have hhi : j.val < 18 := hh
    have h22 : j ≠ 22 := by intro h; rw [h] at hhi; omega
    have h24 : j ≠ 24 := by intro h; rw [h] at hhi; omega
    have h18 : j ≠ 18 := by intro h; rw [h] at hhi; omega
    have h19 : j ≠ 19 := by intro h; rw [h] at hhi; omega
    have h0 : j ≠ 0 := by intro h; rw [h] at hlo; omega
    have h1 : j ≠ 1 := by intro h; rw [h] at hlo; omega
    have h21 : j ≠ 21 := by intro h; rw [h] at hhi; omega
    exact (hSame j h22 h24 h18 h19 h0 h1 h21).trans
      (he j (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  have hB (i : Fin 22) (hi : i ≠ 21) : (U (R i)).length ≤ B := by
    let j : Fin 26 := Fin.castLE (by decide : 22 ≤ 26) i
    have hlt : j.val < 22 := i.isLt
    have h22 : j ≠ 22 := by intro H; rw [H] at hlt; omega
    have h24 : j ≠ 24 := by intro H; rw [H] at hlt; omega
    have h21 : j ≠ 21 := fun h => hi (Fin.ext (congrArg (fun j : Fin 26 => j.val) h))
    change (U (k j)).length ≤ B
    by_cases h0 : j = 0
    · rw [h0, hU0]
      exact u.isLt.le.trans hnB
    by_cases h1 : j = 1
    · rw [h1, hU1]
      exact v.isLt.le.trans hnB
    by_cases h18 : j = 18
    · rw [h18, hU18]
      exact lenBound u
    by_cases h19 : j = 19
    · rw [h19, hU19]
      exact lenBound v
    rw [hSame j h22 h24 h18 h19 h0 h1 h21]
    exact hb j h21
  have h3' : U (k 3) = S (k 3) :=
    hSame 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4' : U (k 4) = S (k 4) :=
    hSame 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact stackLeftEdgeFrame_run R U t ht a u v raw masks B hraw ha hU0 hU1
    ((hSame 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans (he 2 (by decide)))
    ((congrArg List.length h3').trans h3) ((congrArg List.length h4').trans h4)
    ((hSame 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h5)
    ((hSame 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h6)
    ((hSame 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans (he 7 (by decide)))
    ((hSame 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans (he 8 (by decide))) hE hU18 hU19
    ((hSame 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h20) hB

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
