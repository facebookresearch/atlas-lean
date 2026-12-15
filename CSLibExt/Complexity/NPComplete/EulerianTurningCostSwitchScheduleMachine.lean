/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostSwitchWordSpec
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackRepeatWord
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackClearWords

/-!
# Constructing the full fixed switch schedule on stacks

Build one block, reverse it to forward order, and copy it once per wire. This is a bounded
actual machine for the canonical universal switch schedule, not a runtime claim for the
wire-edge generator that will consume the schedule.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The forward block is at 11 and the complete copied schedule at 12. -/
def scheduleRepeatIndices : Fin 5 ↪ Fin 13 where
  toFun i := match i.val with
    | 0 => 11
    | 1 => 1
    | 2 => 2
    | 3 => 9
    | _ => 12
  inj' := by decide

/-- Construct the schedule from the unary wire count in slot 0. -/
noncomputable def prepareSwitchSchedule (l : Fin 13 ↪ K) : Program K Unit :=
  bind (copy (l 0) (l 1) (l 9)) fun _ =>
    bind (emitSwitchBlock ((Fin.castLEEmb (by decide : 11 ≤ 13)).trans l)) fun _ =>
      bind (move (l 10) (l 11)) fun _ =>
        bind (repeatWord (scheduleRepeatIndices.trans l)) fun _ => clearWords [l 1, l 11]

/-- The bound includes making the block, all copies, and all reclaimed words. -/
def switchScheduleBound (n : ℕ) : ℕ :=
  let W := n * n * (4 * n + 2)
  n * (n * (9 * n + 19) + 4 * n + 6) + n * (2 * W + 3) + 5 * n + 2 * W + 10

/-- The prepared schedule has the exact fixed order and leaves the original count unchanged. -/
theorem prepareSwitchSchedule_run (l : Fin 13 ↪ K) (S : Store K) (n : ℕ)
    (h₀ : S (l 0) = cnt true n) (he : ∀ j : Fin 13, j ≠ 0 → S (l j) = []) :
    Works (prepareSwitchSchedule l) (switchScheduleBound n) S
      (some ((), update S (l 12) (switchScheduleWord n))) := by
  let p := (Fin.castLEEmb (by decide : 11 ≤ 13)).trans l
  let r := scheduleRepeatIndices.trans l
  let word := switchBlockWord n
  let T := update S (l 1) (cnt true n)
  let U := update T (l 10) word.reverse
  let V := update T (l 11) word
  let W := update V (l 12) (switchScheduleWord n)
  have ne {i j : Fin 13} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hCopy := addUnary_run (l 0) (l 1) (l 9) (ne (by decide)) (ne (by decide))
    (ne (by decide)) S n 0 h₀ (he 1 (by decide)) (he 9 (by decide))
  rw [Nat.add_zero] at hCopy
  have ht (j : Fin 13) (hj : j ≠ 1) : T (l j) = S (l j) := update_of_ne (ne hj) _ _
  have tWork (j : Fin 11) (hj : 3 ≤ j.val) (_ : j.val < 10) : T (p j) = [] := by
    let k := (Fin.castLEEmb (by decide : 11 ≤ 13)) j
    have hk₁ : k ≠ 1 := fun e => by
      have h := congrArg (fun a : Fin 13 => a.val) e
      change j.val = 1 at h
      omega
    have hk₀ : k ≠ 0 := fun e => by
      have h := congrArg (fun a : Fin 13 => a.val) e
      change j.val = 0 at h
      omega
    exact (ht k hk₁).trans (he _ hk₀)
  have hBlock := emitSwitchBlock_run p T n ((ht 0 (by decide)).trans h₀)
    (update_self _ _ _) ((ht 2 (by decide)).trans (he 2 (by decide))) tWork
  have ht₁₀ : T (p 10) = [] := (ht 10 (by decide)).trans (he 10 (by decide))
  rw [ht₁₀, List.append_nil] at hBlock
  have hu₁₀ : U (l 10) = word.reverse := update_self _ _ _
  have hu₁₁ : U (l 11) = [] := (update_of_ne (ne (by decide)) _ _).trans
    ((ht 11 (by decide)).trans (he 11 (by decide)))
  have hMove := move_run (l 10) (l 11) (ne (by decide)) U
  have hV : setTwo U (l 10) (l 11) [] word = V := by
    have hT : T (l 10) = [] := ht₁₀
    simp only [setTwo, U, V, update_idem, ← hT, update_eq_self]
  rw [hu₁₀, hu₁₁, List.reverse_reverse, List.length_reverse, List.append_nil, hV] at hMove
  have hv (j : Fin 13) (hj : j ≠ 11) (h : j ≠ 1) : V (l j) = S (l j) :=
    (update_of_ne (ne hj) _ _).trans (ht j h)
  have hv₁ : V (r 1) = cnt true n :=
    (update_of_ne (ne (by decide)) _ _).trans (update_self _ _ _)
  have hRepeat := repeatWord_run r V word n (update_self _ _ _) hv₁
    ((hv 2 (by decide) (by decide)).trans (he 2 (by decide)))
    ((hv 9 (by decide) (by decide)).trans (he 9 (by decide)))
  have hv₁₂ : V (r 4) = [] := (hv 12 (by decide) (by decide)).trans (he 12 (by decide))
  rw [hv₁₂, List.append_nil, ← switchScheduleWord_eq n] at hRepeat
  have hClear := clearWords_run [l 1, l 11] W
  have hw₁ : W (l 1) = cnt true n := (update_of_ne (ne (by decide)) _ _).trans hv₁
  have hw₁₁ : W (l 11) = word := (update_of_ne (ne (by decide)) _ _).trans (update_self _ _ _)
  have hCl : clearWordsBound [l 1, l 11] W = n + word.length + 3 := by
    simp [clearWordsBound, hw₁, hw₁₁, cnt]
    omega
  have hStore : clearWordsStore [l 1, l 11] W = update S (l 12) (switchScheduleWord n) := by
    funext k
    by_cases h1 : k = l 1
    · subst k; simp [clearWordsStore, he 1 (by decide)]
    by_cases h11 : k = l 11
    · subst k; simp [clearWordsStore, he 11 (by decide)]
    by_cases h12 : k = l 12
    · subst k; simp [clearWordsStore, W]
    simp [clearWordsStore, W, V, T, h1, h11, h12]
  rw [hCl, hStore] at hClear
  have hLast := bind_some (q := fun _ => clearWords [l 1, l 11]) hRepeat hClear
  have hTail := bind_some (q := fun _ => bind (repeatWord r) (fun _ => clearWords [l 1, l 11]))
    hMove hLast
  have hMid := bind_some (q := fun _ => bind (move (l 10) (l 11)) fun _ =>
    bind (repeatWord r) (fun _ => clearWords [l 1, l 11])) hBlock hTail
  have h := bind_some (q := fun _ => bind (emitSwitchBlock p) fun _ => bind (move (l 10) (l 11))
    fun _ => bind (repeatWord r) (fun _ => clearWords [l 1, l 11])) hCopy hMid
  refine h.mono ?_
  let L := n * n * (4 * n + 2)
  have hw : word.length ≤ L := (switchBlockWord_length_le n).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n (Nat.sub_le _ _)))
  have hr := Nat.mul_le_mul_left n (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hw) 3)
  change _ ≤ n * (n * (9 * n + 19) + 4 * n + 6) + n * (2 * L + 3) + 5 * n + 2 * L + 10
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
