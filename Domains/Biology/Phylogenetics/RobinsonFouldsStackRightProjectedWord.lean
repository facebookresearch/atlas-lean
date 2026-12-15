/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackRightProjectedBit
public import Domains.Biology.Phylogenetics.RobinsonFouldsProjectedBitFold
import Mathlib.Tactic.FinCases

/-!
# Emit a complete projected word from the right RF mask table

Use the original source vertex order. For each source leaf its checked raw
row names the right-tree vertex whose decoded mask bit is used. The role
of the source and target counts is separate in the machine.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- The row workspace occupies stacks 0–19.
def rightWordBitStacks (k : Fin 23 ↪ K) : Fin 20 ↪ K where
  toFun i := k (Fin.castLE (by decide : 20 ≤ 23) i)
  inj' := fun _ _ h => Fin.ext (congrArg (fun j : Fin 23 => j.val) (k.injective h))

-- The source fold uses count 20, canonical position 1, physical position 2 and output 10.
def rightWordFoldStacks (k : Fin 23 ↪ K) : Fin 6 ↪ K :=
  (⟨![20, 21, 1, 2, 22, 10], by decide⟩ : Fin 6 ↪ Fin 23).trans k

/-- **Emit the complete right projected word for one original oriented vertex pair.**

Source: derived here. -/
noncomputable def stackProjectRightWord (k : Fin 23 ↪ K) : Program K Unit :=
  foldKeepingFuel (rightWordFoldStacks k) (stackProjectRightBit (rightWordBitStacks k))

-- One physical source fold, at the uniform bit and field bound.
def rightProjectedWordCost (n B : ℕ) : ℕ :=
  outputFoldCost n (stackFramedOnceCost B B + (mappedMaskBitCost B + 1))

/-- **Actual bounded right projected-word run, in exactly the same leaf order as the left.**
The result uses the original `targetVertex` specification and leaves the initial inputs intact.

Source: derived here. -/
theorem stackProjectRightWord_run (k : Fin 23 ↪ K) (S : Store K) (t s : TreeCode)
    (ht : SimpleEdgeList t) (u v : Fin s.1.length) (a : TreeAudit s) (rows : List ℕ)
    (hm : IsLeafMatch t s rows) (raw : List Bool) (masks : List ℕ) (B : ℕ)
    (hr : bitDecode (α := List ℕ) raw = some masks) (ha : a.mask = audMask masks)
    (h0 : S (k 0) = bitEncode (t.2.map Prod.fst ++ t.2.map Prod.snd))
    (h1 : S (k 1) = []) (h2 : S (k 2) = [])
    (h3 : bitDecode (α := List ℕ) (S (k 3)) = some rows)
    (h4 : S (k 4) = encodeNat s.1.length) (h5 : (S (k 5)).length = s.1.length)
    (h6 : (S (k 6)).length = u.val) (h7 : (S (k 7)).length = v.val)
    (h8 : (S (k 8)).length = s.1.length * s.1.length)
    (h9 : S (k 9) = raw ++ List.replicate (s.1.length * s.1.length * s.1.length) false)
    (hf : (S (k 20)).length = t.1.length)
    (he : ∀ j : Fin 23, 11 ≤ j.val → j ≠ 20 → S (k j) = [])
    (hb : ∀ j : Fin 23, j ≠ 10 → (S (k j)).length ≤ B) :
    Works (stackProjectRightWord k) (rightProjectedWordCost t.1.length B) S
      (some ((), update S (k 10)
        (((leafVertices t).map fun l => a.mask (u, v) (targetVertex a rows l)).reverse ++
          S (k 10)))) := by
  let n := t.1.length
  let F := rightWordFoldStacks k
  let R := rightWordBitStacks k
  let P := stackProjectRightBit R
  let bits := projectedVertexBit t a (targetVertex a rows : Leaf t → _) (u, v)
  let C := stackFramedOnceCost B B + (mappedMaskBitCost B + 1)
  have hnB : n ≤ B := by
    have h := hb 20 (by decide)
    rw [hf] at h
    exact h
  have hInit (i : Fin 6) (hi : 1 ≤ i.val) (hh : i.val ≤ 4) : S (F i) = [] := by
    fin_cases i
    · exact ((by decide : ¬ 1 ≤ (0 : Fin 6).val) hi).elim
    · exact he 21 (by decide) (by decide)
    · exact h1
    · exact h2
    · exact he 22 (by decide) (by decide)
    · exact ((by decide : ¬ (5 : Fin 6).val ≤ 4) hh).elim
  have hRow (w : Fin n) :
      let T := outputFoldStore F S w.val (projectedBitPrefix bits w.val ++ S (F 5))
      Works P C T (some ((), match bits w with
        | none => T
        | some bit => update T (F 5) (bit :: T (F 5)))) := by
    let out := projectedBitPrefix bits w.val ++ S (F 5)
    let T := outputFoldStore F S w.val out
    have hT (i : Fin 23) (h₁ : i ≠ 21) (h₂ : i ≠ 1) (h₃ : i ≠ 2) (h₅ : i ≠ 10) :
        T (k i) = S (k i) := outputFoldStore_same F S w.val out (k i)
      (k.injective.ne h₁) (k.injective.ne h₂) (k.injective.ne h₃) (k.injective.ne h₅)
    have hBin : T (k 1) = encodeNat w.val := by
      change outputFoldStore F S w.val out (F 2) = _
      simp only [outputFoldStore_apply, ite_eq_right (F.injective.ne (by decide : (2 : Fin 6) ≠ 5)),
        ite_eq_right (F.injective.ne (by decide : (2 : Fin 6) ≠ 3)), ite_true]
    have hUnary : (T (k 2)).length = w.val := by
      change (outputFoldStore F S w.val out (F 3)).length = _
      simp only [outputFoldStore_apply, ite_eq_right (F.injective.ne (by decide : (3 : Fin 6) ≠ 5)),
        ite_true, show S (F 3) = [] from h2, List.append_nil, List.length_replicate]
    have hEt (i : Fin 20) (hi : 11 ≤ i.val) : T (R i) = [] := by
      let j : Fin 23 := Fin.castLE (by decide : 20 ≤ 23) i
      have hlo : 11 ≤ j.val := hi
      have hhi : j.val < 20 := i.isLt
      have h₂₀ : j ≠ 20 := by intro h; rw [h] at hhi; omega
      have h₁ : j ≠ 21 := by intro h; rw [h] at hhi; omega
      have h₂ : j ≠ 1 := by intro h; rw [h] at hlo; omega
      have h₃ : j ≠ 2 := by intro h; rw [h] at hlo; omega
      have h₅ : j ≠ 10 := by intro h; rw [h] at hlo; omega
      exact (hT j h₁ h₂ h₃ h₅).trans (he j hlo h₂₀)
    have hBt (i : Fin 20) (hi : i ≠ 10) : (T (R i)).length ≤ B := by
      let j : Fin 23 := Fin.castLE (by decide : 20 ≤ 23) i
      have hil : j.val < 20 := i.isLt
      have h21 : j ≠ 21 := by intro H; rw [H] at hil; omega
      have h10 : j ≠ 10 := fun H => hi (Fin.ext (congrArg (fun x : Fin 23 => x.val) H))
      change (T (k j)).length ≤ B
      by_cases h1' : j = 1
      · rw [h1', hBin]
        rw [BinaryNatEncoding.length_encodeNat, Nat.size_le]
        exact (w.isLt.le.trans hnB).trans_lt (Nat.lt_pow_self (by decide : 1 < 2))
      by_cases h2' : j = 2
      · rw [h2', hUnary]
        exact w.isLt.le.trans hnB
      rw [hT j h21 h1' h2' h10]
      exact hb j h10
    have hl (i : Fin 23) (h₁ : i ≠ 21) (h₂ : i ≠ 1) (h₃ : i ≠ 2) (h₅ : i ≠ 10) :
        (T (k i)).length = (S (k i)).length := congrArg List.length (hT i h₁ h₂ h₃ h₅)
    have h3' : bitDecode (α := List ℕ) (T (R 3)) = some rows := by
      rw [show T (R 3) = S (k 3) from hT 3 (by decide) (by decide) (by decide) (by decide)]
      exact h3
    have H := stackProjectRightBit_run R T t s ht w u v a rows hm raw masks B hr ha
      ((hT 0 (by decide) (by decide) (by decide) (by decide)).trans h0) hBin hUnary h3'
      ((hT 4 (by decide) (by decide) (by decide) (by decide)).trans h4)
      ((hl 5 (by decide) (by decide) (by decide) (by decide)).trans h5)
      ((hl 6 (by decide) (by decide) (by decide) (by decide)).trans h6)
      ((hl 7 (by decide) (by decide) (by decide) (by decide)).trans h7)
      ((hl 8 (by decide) (by decide) (by decide) (by decide)).trans h8)
      ((hT 9 (by decide) (by decide) (by decide) (by decide)).trans h9) hEt hBt
    change Works P C T (some ((), match bits w with
      | none => T
      | some bit => update T (F 5) (bit :: T (F 5))))
    by_cases hw : (graph t).degree w = 1
    · rw [dite_eq_left hw] at H
      simp only [bits, projectedVertexBit, dite_eq_left hw]
      exact H
    · rw [dite_eq_right hw] at H
      simp only [bits, projectedVertexBit, dite_eq_right hw]
      exact H
  have h := foldProjectedBits_run F P S n C bits hf hInit hRow
  change Works (stackProjectRightWord k) (rightProjectedWordCost n B) S
    (some ((), update S (k 10) (((List.finRange n).filterMap bits).reverse ++ S (k 10)))) at h
  rw [show (List.finRange n).filterMap bits =
    (leafVertices t).map (fun l => a.mask (u, v) (targetVertex a rows l))
    from projectedVertexBits_eq t a _ _] at h
  exact h

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
