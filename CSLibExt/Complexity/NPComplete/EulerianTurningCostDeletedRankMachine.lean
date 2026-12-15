/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRetainedWireRank
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnarySubtract

/-!
# Computing the single-deletion rank of a wire

Subtract the wire index from a copy of the removed position. Emptiness means the wire is not
below the removed position, so decrement the result by one. The copy and subtraction use only
generated unary wire indices and leave every other register unchanged.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The comparison uses the wire at 0, subtraction-loop scratch at 5, and the difference at 3. -/
def deletedRankCompareIndices : Fin 3 ↪ Fin 6 where
  toFun i := match i.val with
    | 0 => 0
    | 1 => 5
    | _ => 3
  inj' := by decide

/-- The wire and removed position are at 0–1 and the computed rank at 2. -/
noncomputable def deletedRankProgram (l : Fin 6 ↪ K) : Program K Unit :=
  bind (copy (l 0) (l 2) (l 4)) fun _ =>
    bind (copy (l 1) (l 3) (l 4)) fun _ =>
      bind (subtractUnary (deletedRankCompareIndices.trans l)) fun _ =>
        bind (bind (empty (l 3)) (fun high => if high then decrementUnary (l 2) else pure ()))
          (fun _ => clear (l 3))

/-- The actual unary computation implements the rank used by the retained list. -/
theorem deletedRankProgram_run (l : Fin 6 ↪ K) (S : Store K) (w m : ℕ)
    (h₀ : S (l 0) = cnt true w) (h₁ : S (l 1) = cnt true m)
    (he : ∀ i : Fin 6, 2 ≤ i.val → S (l i) = []) :
    Works (deletedRankProgram l) (6 * w + 3 * m + 10) S
      (some ((), update S (l 2) (cnt true (retainedWireRank m w)))) := by
  let p := deletedRankCompareIndices.trans l
  let T := update S (l 2) (cnt true w)
  let U := update T (l 3) (cnt true m)
  let d := m - w
  let V := update T (l 3) (cnt true d)
  let R := update S (l 2) (cnt true (retainedWireRank m w))
  let W := update R (l 3) (cnt true d)
  have ne {i j : Fin 6} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hCopy := addUnary_run (l 0) (l 2) (l 4) (ne (by decide)) (ne (by decide))
    (ne (by decide)) S w 0 h₀ (he 2 (by decide)) (he 4 (by decide))
  rw [Nat.add_zero] at hCopy
  have ht₁ : T (l 1) = cnt true m := (update_of_ne (ne (by decide)) _ _).trans h₁
  have ht₃ : T (l 3) = [] := (update_of_ne (ne (by decide)) _ _).trans (he 3 (by decide))
  have ht₄ : T (l 4) = [] := (update_of_ne (ne (by decide)) _ _).trans (he 4 (by decide))
  have hCopy₂ := addUnary_run (l 1) (l 3) (l 4) (ne (by decide)) (ne (by decide))
    (ne (by decide)) T m 0 ht₁ ht₃ ht₄
  rw [Nat.add_zero] at hCopy₂
  have hu₀ : U (p 0) = cnt true w := (update_of_ne (ne (by decide)) _ _).trans
    ((update_of_ne (ne (by decide)) _ _).trans h₀)
  have hu₁ : U (p 1) = [] := (update_of_ne (ne (by decide)) _ _).trans
    ((update_of_ne (ne (by decide)) _ _).trans (he 5 (by decide)))
  have hu₂ : U (p 2) = cnt true m := update_self _ _ _
  have hSub := subtractUnary_run p U w m hu₀ hu₁ hu₂
  have hSubStore : update U (p 2) (cnt true (m - w)) = V := by
    change update U (l 3) (cnt true d) = V
    simp only [V, U, update_idem]
  rw [hSubStore] at hSub
  have hv₃ : V (l 3) = cnt true d := update_self _ _ _
  have hv₂ : V (l 2) = cnt true w := (update_of_ne (ne (by decide)) _ _).trans (update_self _ _ _)
  have hEmpty := empty_run (l 3) V
  rw [hv₃] at hEmpty
  let branch (high : Bool) : Program K Unit := if high then decrementUnary (l 2) else pure ()
  have hDec : Works (bind (empty (l 3)) branch) 3 V (some ((), W)) := by
    by_cases h : w < m
    · have hp : d ≠ 0 := by dsimp only [d]; omega
      have hb : (cnt true d).isEmpty = false := by
        cases h' : d with
        | zero => exact (hp h').elim
        | succ d => rfl
      rw [hb] at hEmpty
      have hf : Works (branch false) 1 V (some ((), V)) := pure_run () V
      have hWV : W = V := by simp [W, R, V, T, retainedWireRank, h]
      rw [hWV]
      exact (bind_some (q := branch) hEmpty hf).mono (by decide)
    · have hz : d = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [hz] at hEmpty
      have hE : Works (empty (l 3)) 1 V (some (true, V)) := hEmpty
      have hh := decrementUnary_run (l 2) V w hv₂
      have hv : update V (l 2) (cnt true (w - 1)) = W := by
        simp only [V, T, W, R, retainedWireRank, ite_eq_right h]
        rw [update_comm (ne (show (3 : Fin 6) ≠ 2 by decide)), update_idem]
      rw [hv] at hh
      have hf : Works (branch true) 2 V (some ((), W)) := hh
      exact bind_some (q := branch) hE hf
  have hc := clear_run (l 3) W
  have hw₃ : (W (l 3)).length = d := by simp [W, cnt]
  have hReset : update W (l 3) [] = R := by
    have hR : R (l 3) = [] := (update_of_ne (ne (by decide)) _ _).trans (he 3 (by decide))
    simp only [W, update_idem, ← hR, update_eq_self]
  rw [hw₃, hReset] at hc
  have hFinish := bind_some (q := fun _ => clear (l 3)) hDec hc
  have hSuffix := bind_some (q := fun _ => bind (bind (empty (l 3)) branch)
    (fun _ => clear (l 3))) hSub hFinish
  have hMid := bind_some (q := fun _ => bind (subtractUnary p) fun _ =>
    bind (bind (empty (l 3)) branch) (fun _ => clear (l 3))) hCopy₂ hSuffix
  have h := bind_some (q := fun _ => bind (copy (l 1) (l 3) (l 4)) fun _ =>
    bind (subtractUnary p) fun _ =>
      bind (bind (empty (l 3)) branch) (fun _ => clear (l 3))) hCopy hMid
  refine h.mono ?_
  dsimp only [d]
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
