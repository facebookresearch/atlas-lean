/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostSpokeRowMachine
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostTerminalLabelMachine
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackMemberFrame

/-!
# The conditional spoke at one original terminal slot

Compute the correct folded label using the original slot parity, query the already generated
clause-terminal word, and emit a spoke only for an unused slot. The untouched slots keep their
counter and the output order. The test reads and restores the entire clause membership table.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The terminal calculation uses the slot, ring size and ring base at 0–2. -/
def spokeTerminalIndices : Fin 7 ↪ Fin 16 where
  toFun i := match i.val with
    | 0 => 0
    | 1 => 1
    | 2 => 9
    | 3 => 10
    | 4 => 11
    | 5 => 2
    | _ => 7
  inj' := by decide

/-- The membership table is at 5 and the computed query is at 7. -/
def spokeMembershipIndices : Fin 9 ↪ Fin 16 where
  toFun i := match i.val with
    | 0 => 9
    | 1 => 10
    | 2 => 11
    | 3 => 12
    | 4 => 7
    | 5 => 13
    | 6 => 14
    | 7 => 5
    | _ => 15
  inj' := by decide

/-- An available terminal uses the next wire; an occupied one writes no bits. -/
def spokeSlotFragment (rows : List (List Bool)) (b j v : ℕ) : List Bool :=
  if cnt true v ∈ rows then [] else delimit (bitEncode (v, b + j))

/-- Only an available terminal advances the wire index. -/
def spokeSlotNext (rows : List (List Bool)) (j v : ℕ) : ℕ :=
  if cnt true v ∈ rows then j else j + 1

/-- Print a spoke if and only if the candidate is not occupied by a clause. -/
noncomputable def emitSpokeSlot (l : Fin 16 ↪ K) (evenSlot : Bool) : Program K Unit :=
  bind (terminalLabelProgram (spokeTerminalIndices.trans l) evenSlot) fun _ =>
    bind (memberFramedWord (spokeMembershipIndices.trans l)) fun taken =>
      if taken then clear (l 7) else printAvailableSpoke l

/-- This bound includes the actual membership scan and the largest possible row write. -/
def spokeSlotBound (N L : ℕ) : ℕ :=
  let M := 4 * N + 1
  17 * N + 22 + ((L + 1) * (5 * L + 12) + 3 * L + 5) + availableSpokeBound N M + M + 1

/-- A complete candidate visit preserves the ring, slot, clause table and all scratch. -/
theorem emitSpokeSlot_run (l : Fin 16 ↪ K) (S : Store K) (rows : List (List Bool))
    (s m start b j N L : ℕ) (evenSlot : Bool)
    (hs : s ≤ N) (hm : m ≤ N) (hStart : start ≤ N) (hb : b ≤ N) (hj : j ≤ N)
    (h₀ : S (l 0) = cnt true s) (h₁ : S (l 1) = cnt true m) (h₂ : S (l 2) = cnt true start)
    (h₃ : S (l 3) = cnt true b) (h₄ : S (l 4) = cnt true j)
    (h₅ : S (l 5) = rows.flatMap delimit) (hTab : (S (l 5)).length ≤ L)
    (he : ∀ i : Fin 16, 7 ≤ i.val → S (l i) = []) :
    let v := terminalLabel start m s evenSlot
    Works (emitSpokeSlot l evenSlot) (spokeSlotBound N L) S
      (some ((), setTwo S (l 6) (l 4) ((spokeSlotFragment rows b j v).reverse ++ S (l 6))
        (cnt true (spokeSlotNext rows j v)))) := by
  let p := spokeTerminalIndices.trans l
  let q := spokeMembershipIndices.trans l
  let M := 4 * N + 1
  let v := terminalLabel start m s evenSlot
  let T := update S (l 7) (cnt true v)
  let U := setTwo S (l 6) (l 4) ((spokeSlotFragment rows b j v).reverse ++ S (l 6))
    (cnt true (spokeSlotNext rows j v))
  have ne {i k : Fin 16} (h : i ≠ k) : l i ≠ l k := fun e => h (l.injective e)
  have hTerm := terminalLabelProgram_run p S s m start evenSlot h₀ h₁ h₂
    (he 9 (by decide)) (he 10 (by decide)) (he 11 (by decide)) (he 7 (by decide))
  have hV : v ≤ M := by
    have hBool : evenSlot.toNat ≤ 1 := by cases evenSlot <;> decide
    dsimp only [v, terminalLabel, M]
    split <;> omega
  have ht (i : Fin 16) (hi : i ≠ 7) : T (l i) = S (l i) := update_of_ne (ne hi) _ _
  have hWork (i : Fin 9) (hi : i ≠ 4) (hi' : i ≠ 7) : T (q i) = [] := by
    have h : ∀ i : Fin 9, i ≠ 4 → i ≠ 7 → 8 ≤ (spokeMembershipIndices i).val := by decide
    have hv := h i hi hi'
    have hne : spokeMembershipIndices i ≠ 7 := fun e => by
      have he := congrArg Fin.val e
      change (spokeMembershipIndices i).val = 7 at he
      omega
    exact (ht _ hne).trans (he _ (by omega))
  have ht₇ : T (q 4) = cnt true v := update_self _ _ _
  have ht₅ : T (q 7) = S (l 5) := ht 5 (by decide)
  have hMem := memberFramedWord_run q T rows (cnt true v) L ht₇ (ht₅.trans h₅)
    (ht₅ ▸ hTab) hWork
  let next (taken : Bool) : Program K Unit := if taken then clear (l 7) else printAvailableSpoke l
  have hNext : Works (next (decide (cnt true v ∈ rows)))
      (availableSpokeBound N M + M + 1) T (some ((), U)) := by
    by_cases h : cnt true v ∈ rows
    · have hS : U = S := by
        simp only [U, spokeSlotFragment, spokeSlotNext, ite_eq_left h, List.reverse_nil,
          List.nil_append, setTwo, update_eq_self, ← h₄]
      have ht' : T (l 7) = cnt true v := ht₇
      have hClear := clear_run (l 7) T
      have hStage : update T (l 7) [] = S := by
        simp only [T, update_idem, ← he 7 (by decide), update_eq_self]
      rw [ht', hStage, ← hS] at hClear
      have hRun := hClear.mono
        (show (cnt true v).length + 1 ≤ availableSpokeBound N M + M + 1 by
          simp only [cnt, List.length_replicate]
          omega)
      simpa only [next, decide_eq_true h, ite_true] using hRun
    · have hPrint := printAvailableSpoke_run l S v b j N M hb hj hV (by dsimp [M]; omega)
        h₃ h₄ (fun i hi _ => he i hi)
      have hPrint' : Works (printAvailableSpoke l) (availableSpokeBound N M) T (some ((), U)) := by
        simpa only [T, U, spokeSlotFragment, spokeSlotNext, ite_eq_right h] using hPrint
      simpa only [next, decide_eq_false h, Bool.false_eq_true, ite_false] using
        hPrint'.mono (show availableSpokeBound N M ≤ availableSpokeBound N M + M + 1 by omega)
  have hTail := bind_some (q := next) hMem hNext
  have hRun := bind_some (q := fun _ => bind (memberFramedWord q) next) hTerm hTail
  refine hRun.mono ?_
  dsimp only [spokeSlotBound, M]
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
