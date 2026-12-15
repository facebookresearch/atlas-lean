/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackLeftProjectedBit
public import Domains.Biology.Phylogenetics.RobinsonFouldsProjectedBitFold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr

/-!
# Emit a complete projected word from the left RF mask table

Fold over the original source vertices. Every degree-one vertex contributes
its exact mask bit at its own position. The resulting bit order is reversed,
and the complete initial store is preserved except for the word that was emitted.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- The row workspace occupies stacks 0–15.
def leftWordBitStacks (k : Fin 18 ↪ K) : Fin 16 ↪ K where
  toFun i := k (Fin.castLE (by decide : 16 ≤ 18) i)
  inj' := fun _ _ h => Fin.ext (congrArg (fun j : Fin 18 => j.val) (k.injective h))

-- The loop loads binary stack 7 and physical stack 2 from the source count at 3.
def leftWordFoldStacks (k : Fin 18 ↪ K) : Fin 6 ↪ K :=
  (⟨![3, 16, 7, 2, 17, 8], by decide⟩ : Fin 6 ↪ Fin 18).trans k

/-- **Emit the complete left projected word for one oriented vertex pair.**

Source: derived here. -/
noncomputable def stackProjectLeftWord (k : Fin 18 ↪ K) : Program K Unit :=
  foldKeepingFuel (leftWordFoldStacks k) (stackProjectLeftBit (leftWordBitStacks k))

-- Charge a uniform bound on the canonical source vertex word at each row.
def leftProjectedWordCost (n ends masks : ℕ) : ℕ :=
  outputFoldCost n (stackFramedOnceCost ends n + (maskAtCost n masks + 1))

/-- **Actual polynomial projected-word run for the original left-tree mask.** Each source
leaf is used once, in the same source order used by the right-tree projection.

Source: derived here. -/
theorem stackProjectLeftWord_run (k : Fin 18 ↪ K) (S : Store K) (t : TreeCode)
    (ht : SimpleEdgeList t) (a : TreeAudit t) (u v : Fin t.1.length) (raw : List Bool)
    (masks : List ℕ) (hr : bitDecode (α := List ℕ) raw = some masks) (ha : a.mask = audMask masks)
    (h0 : (S (k 0)).length = u.val) (h1 : (S (k 1)).length = v.val) (h2 : S (k 2) = [])
    (h3 : (S (k 3)).length = t.1.length) (h4 : (S (k 4)).length = t.1.length * t.1.length)
    (h5 : S (k 5) = raw ++ List.replicate (t.1.length * t.1.length * t.1.length) false)
    (h6 : S (k 6) = bitEncode (t.2.map Prod.fst ++ t.2.map Prod.snd)) (h7 : S (k 7) = [])
    (he : ∀ i : Fin 18, 9 ≤ i.val → S (k i) = []) :
    Works (stackProjectLeftWord k)
      (leftProjectedWordCost t.1.length (S (k 6)).length (S (k 5)).length) S
      (some ((), update S (k 8)
        (((leafVertices t).map fun l => a.mask (u, v) l.val).reverse ++ S (k 8)))) := by
  let n := t.1.length
  let F := leftWordFoldStacks k
  let R := leftWordBitStacks k
  let P := stackProjectLeftBit R
  let bits := projectedVertexBit t a (fun l => l.val) (u, v)
  let C := stackFramedOnceCost (S (k 6)).length n + (maskAtCost n (S (k 5)).length + 1)
  have hInit (i : Fin 6) (hi : 1 ≤ i.val) (hh : i.val ≤ 4) : S (F i) = [] := by
    fin_cases i
    · exact ((by decide : ¬ 1 ≤ (0 : Fin 6).val) hi).elim
    · exact he 16 (by decide)
    · exact h7
    · exact h2
    · exact he 17 (by decide)
    · exact ((by decide : ¬ (5 : Fin 6).val ≤ 4) hh).elim
  have hRow (w : Fin n) :
      let T := outputFoldStore F S w.val (projectedBitPrefix bits w.val ++ S (F 5))
      Works P C T (some ((), match bits w with
        | none => T
        | some bit => update T (F 5) (bit :: T (F 5)))) := by
    let out := projectedBitPrefix bits w.val ++ S (F 5)
    let T := outputFoldStore F S w.val out
    have hT (i : Fin 18) (h₁ : i ≠ 16) (h₂ : i ≠ 7) (h₃ : i ≠ 2) (h₅ : i ≠ 8) :
        T (k i) = S (k i) := outputFoldStore_same F S w.val out (k i)
      (k.injective.ne h₁) (k.injective.ne h₂) (k.injective.ne h₃) (k.injective.ne h₅)
    have hBin : T (R 7) = encodeNat w.val := by
      change outputFoldStore F S w.val out (F 2) = _
      simp only [outputFoldStore_apply, ite_eq_right (F.injective.ne (by decide : (2 : Fin 6) ≠ 5)),
        ite_eq_right (F.injective.ne (by decide : (2 : Fin 6) ≠ 3)), ite_true]
    have hUnary : (T (R 2)).length = w.val := by
      change (outputFoldStore F S w.val out (F 3)).length = _
      simp only [outputFoldStore_apply, ite_eq_right (F.injective.ne (by decide : (3 : Fin 6) ≠ 5)),
        ite_true, show S (F 3) = [] from h2, List.append_nil, List.length_replicate]
    have hE (i : Fin 16) (hi : 9 ≤ i.val) : T (R i) = [] := by
      let j : Fin 18 := Fin.castLE (by decide : 16 ≤ 18) i
      have hlo : 9 ≤ j.val := hi
      have hhi : j.val < 16 := i.isLt
      have h₁ : j ≠ 16 := by intro h; rw [h] at hhi; omega
      have h₂ : j ≠ 7 := by intro h; rw [h] at hlo; omega
      have h₃ : j ≠ 2 := by intro h; rw [h] at hlo; omega
      have h₅ : j ≠ 8 := by intro h; rw [h] at hlo; omega
      exact (hT j h₁ h₂ h₃ h₅).trans (he j hlo)
    have hl (i : Fin 18) (h₁ : i ≠ 16) (h₂ : i ≠ 7) (h₃ : i ≠ 2) (h₅ : i ≠ 8) :
        (T (k i)).length = (S (k i)).length := congrArg List.length (hT i h₁ h₂ h₃ h₅)
    have h := stackProjectLeftBit_run R T t ht u v w raw masks hr
      ((hl 0 (by decide) (by decide) (by decide) (by decide)).trans h0)
      ((hl 1 (by decide) (by decide) (by decide) (by decide)).trans h1) hUnary
      ((hl 3 (by decide) (by decide) (by decide) (by decide)).trans h3)
      ((hl 4 (by decide) (by decide) (by decide) (by decide)).trans h4)
      ((hT 5 (by decide) (by decide) (by decide) (by decide)).trans h5)
      ((hT 6 (by decide) (by decide) (by decide) (by decide)).trans h6) hBin hE
    have hb : stackFramedOnceCost (T (R 6)).length (T (R 7)).length +
        (maskAtCost n (T (R 5)).length + 1) ≤ C := by
      rw [show T (R 6) = S (k 6) from hT 6 (by decide) (by decide) (by decide) (by decide), hBin,
        show T (R 5) = S (k 5) from hT 5 (by decide) (by decide) (by decide) (by decide)]
      have hw : (encodeNat w.val).length ≤ n := by
        rw [BinaryNatEncoding.length_encodeNat, Nat.size_le]
        exact w.isLt.le.trans_lt (Nat.lt_pow_self (by decide : 1 < 2))
      dsimp only [C, stackFramedOnceCost]
      gcongr
    have H := h.mono hb
    change Works P C T (some ((), match bits w with
      | none => T
      | some bit => update T (F 5) (bit :: T (F 5))))
    by_cases hw : (graph t).degree w = 1
    · rw [ite_eq_left hw] at H
      simp only [bits, projectedVertexBit, dite_eq_left hw, ha]
      exact H
    · rw [ite_eq_right hw] at H
      simp only [bits, projectedVertexBit, dite_eq_right hw]
      exact H
  have h := foldProjectedBits_run F P S n C bits h3 hInit hRow
  change Works (stackProjectLeftWord k)
    (leftProjectedWordCost n (S (k 6)).length (S (k 5)).length) S
    (some ((), update S (k 8) (((List.finRange n).filterMap bits).reverse ++ S (k 8)))) at h
  rw [show (List.finRange n).filterMap bits = (leafVertices t).map (fun l => a.mask (u, v) l.val)
    from projectedVertexBits_eq t a _ _] at h
  exact h

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
