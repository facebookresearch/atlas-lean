/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnarySubtract

/-!
# Folding a terminal slot into its ring junction index

Use the unary word for `slot + 1 - size` to distinguish the two halves, including the equality
case. If it is empty, the original slot is the junction. Otherwise subtract its extra marker.
This matches the exact branching of the graph's `junctionRingPort`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Subtract the size in slot 1 from the temporary count in slot 2, using slot 4 to loop. -/
def slotSubtractIndices : Fin 3 ↪ Fin 5 where
  toFun i := match i.val with
    | 0 => 1
    | 1 => 4
    | _ => 2
  inj' := by decide

/-- Fold the raw slot at 0 relative to size at 1, placing the ring-local index at 2. -/
noncomputable def foldTerminalSlot (l : Fin 5 ↪ K) : Program K Unit :=
  bind (copy (l 0) (l 2) (l 3)) fun _ =>
    bind (pushWord (l 2) [true]) fun _ =>
      bind (subtractUnary (slotSubtractIndices.trans l)) fun _ =>
        bind (empty (l 2)) fun low =>
          if low then copy (l 0) (l 2) (l 3) else decrementUnary (l 2)

/-- The verified unary fold, with the read-only counts unchanged and the scratch restored. -/
theorem foldTerminalSlot_run (l : Fin 5 ↪ K) (S : Store K) (s m : ℕ)
    (h₀ : S (l 0) = cnt true s) (h₁ : S (l 1) = cnt true m)
    (h₂ : S (l 2) = []) (h₃ : S (l 3) = []) (h₄ : S (l 4) = []) :
    Works (foldTerminalSlot l) (4 * s + 4 * m + 8) S
      (some ((), update S (l 2) (cnt true (if s < m then s else s - m)))) := by
  let T := update S (l 2) (cnt true s)
  let U := update S (l 2) (cnt true (s + 1))
  let r := s + 1 - m
  let V := update S (l 2) (cnt true r)
  let p := slotSubtractIndices.trans l
  have ne {i j : Fin 5} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hCopy := addUnary_run (l 0) (l 2) (l 3) (ne (by decide)) (ne (by decide))
    (ne (by decide)) S s 0 h₀ h₂ h₃
  rw [Nat.add_zero] at hCopy
  have ht₂ : T (l 2) = cnt true s := update_self _ _ _
  have hp : Works (pushWord (l 2) [true]) 1 T (some ((), U)) := by
    have h := pushWord_run (l 2) [true] T
    rw [ht₂] at h
    change Works (pushWord (l 2) [true]) 1 T
      (some ((), update T (l 2) (cnt true (s + 1)))) at h
    simpa only [T, U, update_idem] using h
  have hu₀ : U (p 0) = cnt true m := (update_of_ne (ne (by decide)) _ _).trans h₁
  have hu₁ : U (p 1) = [] := (update_of_ne (ne (by decide)) _ _).trans h₄
  have hu₂ : U (p 2) = cnt true (s + 1) := update_self _ _ _
  have hs := subtractUnary_run p U m (s + 1) hu₀ hu₁ hu₂
  have hv := show update U (p 2) (cnt true r) = V by
    change update U (l 2) (cnt true r) = V
    simp only [U, V, update_idem]
  rw [hv] at hs
  have hv₂ : V (l 2) = cnt true r := update_self _ _ _
  have hEmpty := empty_run (l 2) V
  rw [hv₂] at hEmpty
  let next (low : Bool) : Program K Unit :=
    if low then copy (l 0) (l 2) (l 3) else decrementUnary (l 2)
  have hFinish : Works (bind (empty (l 2)) next) (2 * s + 3) V
      (some ((), update S (l 2) (cnt true (if s < m then s else s - m)))) := by
    by_cases h : s < m
    · have hz : r = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [hz] at hEmpty hv₂
      have he : Works (empty (l 2)) 1 V (some (true, V)) := hEmpty
      have hV₀ : V (l 0) = cnt true s := (update_of_ne (ne (by decide)) _ _).trans h₀
      have hV₃ : V (l 3) = [] := (update_of_ne (ne (by decide)) _ _).trans h₃
      have hLast : Works (next true) (2 * s + 2) V
          (some ((), update S (l 2) (cnt true s))) := by
        change Works (copy (l 0) (l 2) (l 3)) _ _ _
        simpa only [V, update_idem, Nat.add_zero] using addUnary_run (l 0) (l 2) (l 3)
          (ne (by decide)) (ne (by decide)) (ne (by decide)) V s 0 hV₀ hv₂ hV₃
      rw [ite_eq_left h]
      exact (bind_some (q := next) he hLast).mono (by omega)
    · have hn : r ≠ 0 := by dsimp only [r]; omega
      have he' : (cnt true r).isEmpty = false := by
        cases heq : r with
        | zero => exact (hn heq).elim
        | succ r => rfl
      rw [he'] at hEmpty
      have hVal : r - 1 = s - m := by dsimp only [r]; omega
      have hLast : Works (next false) 2 V (some ((), update S (l 2) (cnt true (s - m)))) := by
        change Works (decrementUnary (l 2)) _ _ _
        simpa only [V, update_idem, hVal] using decrementUnary_run (l 2) V r hv₂
      rw [ite_eq_right h]
      exact (bind_some (q := next) hEmpty hLast).mono (by omega)
  have hSuffix := bind_some (q := fun _ => bind (empty (l 2)) next) hs hFinish
  have hTail := bind_some (q := fun _ => bind (subtractUnary p) (fun _ => bind (empty (l 2)) next))
    hp hSuffix
  have h := bind_some (q := fun _ => bind (pushWord (l 2) [true]) fun _ =>
    bind (subtractUnary p) (fun _ => bind (empty (l 2)) next)) hCopy hTail
  exact h.mono (by omega)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
