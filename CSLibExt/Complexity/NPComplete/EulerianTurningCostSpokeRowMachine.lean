/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostEdgeClearMachine
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostGapRotateMachine
import Mathlib.Tactic.FinCases

/-!
# Printing an available spoke and advancing its wire index

A free terminal's label is already loaded. The matching input vertex is the total ring vertex
count plus the number of earlier free terminals. Write the canonical row, reset the two
label registers, and advance that shared count, not the terminal-slot counter.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Compute the right endpoint into slot 8 from the ring total and current wire index. -/
def spokeRightIndices : Fin 8 ↪ Fin 16 where
  toFun i := match i.val with
    | 0 => 3
    | 1 => 0
    | 2 => 1
    | 3 => 8
    | 4 => 2
    | 5 => 5
    | 6 => 4
    | _ => 9
  inj' := by decide

/-- The label slots are 7–8; share four temporary registers and write edges to slot 6. -/
def spokeRowIndices : Fin 7 ↪ Fin 16 where
  toFun i := if i = 6 then 6 else ⟨7 + i.val, by have := i.isLt; omega⟩
  inj' := by decide

/-- Print one free terminal's spoke and advance the next wire index. -/
noncomputable def printAvailableSpoke (l : Fin 16 ↪ K) : Program K Unit :=
  bind (advanceRightBase (spokeRightIndices.trans l)) fun _ =>
    bind (emitEdgeAndClear (spokeRowIndices.trans l)) (fun _ => pushWord (l 4) [true])

/-- The charged cost of one spoke write, including both label lengths. -/
def availableSpokeBound (N M : ℕ) : ℕ :=
  2 * (M * (2 * M + 3) + 6 * M + 5) + 4 * N + 2 * M + 11

/-- The actual row writer moves the index once and leaves all other stacks unchanged. -/
theorem printAvailableSpoke_run (l : Fin 16 ↪ K) (S : Store K) (v b j N M : ℕ)
    (hb : b ≤ N) (hj : j ≤ N) (hv : v ≤ M) (hR : b + j ≤ M)
    (h₃ : S (l 3) = cnt true b) (h₄ : S (l 4) = cnt true j)
    (he : ∀ i : Fin 16, 7 ≤ i.val → i.val < 13 → S (l i) = []) :
    Works (printAvailableSpoke l) (availableSpokeBound N M) (update S (l 7) (cnt true v))
      (some ((), setTwo S (l 6) (l 4)
        ((delimit (bitEncode (v, b + j))).reverse ++ S (l 6)) (cnt true (j + 1)))) := by
  let p := spokeRightIndices.trans l
  let q := spokeRowIndices.trans l
  let A := update S (l 7) (cnt true v)
  let T := setTwo S (l 7) (l 8) (cnt true v) (cnt true (b + j))
  let word := (delimit (bitEncode (v, b + j))).reverse ++ S (l 6)
  let U := update S (l 6) word
  have ne {i j : Fin 16} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hA (i : Fin 16) (hi : i ≠ 7) : A (l i) = S (l i) := update_of_ne (ne hi) _ _
  have hRight := advanceRightBase_run p A b j ((hA 3 (by decide)).trans h₃)
    ((hA 8 (by decide)).trans (he 8 (by decide) (by decide))) ((hA 4 (by decide)).trans h₄)
    ((hA 9 (by decide)).trans (he 9 (by decide) (by decide)))
  have ht₀ : T (q 0) = cnt true v := by change T (l 7) = _; simp [T, setTwo]
  have ht₁ : T (q 1) = cnt true (b + j) := update_self _ _ _
  have htWork (i : Fin 4) : T (edgeRowWork q i) = [] := by
    fin_cases i
    · change T (l 9) = _; simp [T, setTwo, he 9 (by decide) (by decide)]
    · change T (l 10) = _; simp [T, setTwo, he 10 (by decide) (by decide)]
    · change T (l 11) = _; simp [T, setTwo, he 11 (by decide) (by decide)]
    · change T (l 12) = _; simp [T, setTwo, he 12 (by decide) (by decide)]
  have hPrint := emitEdgeAndClear_run q T v (b + j) M hv hR ht₀ ht₁ htWork
  have ht₆ : T (q 6) = S (l 6) := by change T (l 6) = _; simp [T, setTwo]
  rw [ht₆] at hPrint
  have hStore : update (setTwo T (q 0) (q 1) [] []) (q 6) word = U := by
    change update (setTwo T (l 7) (l 8) [] []) (l 6) word = _
    funext k
    by_cases h7 : k = l 7
    · subst k; simp [U, setTwo, he 7 (by decide) (by decide)]
    by_cases h8 : k = l 8
    · subst k; simp [U, setTwo, he 8 (by decide) (by decide)]
    by_cases h6 : k = l 6
    · subst k; simp [U]
    simp only [T, U, setTwo, update_of_ne h6, update_of_ne h7, update_of_ne h8]
  change Works (emitEdgeAndClear q) _ T (some ((), update (setTwo T (q 0) (q 1) [] []) (q 6)
    word)) at hPrint
  rw [hStore] at hPrint
  have hp := pushWord_run (l 4) [true] U
  have hu₄ : U (l 4) = cnt true j := (update_of_ne (ne (by decide)) _ _).trans h₄
  have hCount : [true] ++ cnt true j = cnt true (j + 1) := rfl
  rw [hu₄, hCount] at hp
  have hRun := bind_some (q := fun _ => bind (emitEdgeAndClear q) (fun _ => pushWord (l 4) [true]))
    hRight (bind_some (q := fun _ => pushWord (l 4) [true]) hPrint hp)
  refine hRun.mono ?_
  dsimp only [availableSpokeBound]
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
