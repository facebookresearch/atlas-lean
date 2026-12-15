/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostTerminalLabelMachine

/-!
# Computing both canonical clause half-edge labels

Consecutive clause slots need not have consecutive vertex labels: the ring folds each slot and
uses its original parity. Compute both slots and both actual labels separately, clearing the
temporary slot at the end. The clear and both folds are accounted for in the step bound.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Select rank, slot and one work register from the pair calculation's layout. -/
def pairSlotIndices : Fin 3 ↪ Fin 9 where
  toFun i := match i.val with
    | 0 => 0
    | 1 => 3
    | _ => 5
  inj' := by decide

/-- The half-edge lookup uses the same original ring fields but has two distinct destinations. -/
def pairLabelIndices (second : Bool) : Fin 7 ↪ Fin 9 where
  toFun i := match i.val with
    | 0 => 3
    | 1 => 1
    | 2 => 4
    | 3 => 5
    | 4 => 6
    | 5 => 2
    | _ => if second then 8 else 7
  inj' := by cases second <;> decide

/-- Compute the two labels in slots 7 and 8 from rank, ring size and vertex base at 0–2. -/
noncomputable def clauseLabelPair (l : Fin 9 ↪ K) (positive : Bool) : Program K Unit :=
  bind (clauseSlotProgram (pairSlotIndices.trans l) positive 0) fun _ =>
    bind (terminalLabelProgram ((pairLabelIndices false).trans l) positive) fun _ =>
      bind (pushWord (l 3) [true]) fun _ =>
        bind (terminalLabelProgram ((pairLabelIndices true).trans l) (!positive))
          (fun _ => clear (l 3))

/-- The first clause slot is even exactly for a positive literal. -/
theorem clauseSlot_first_even (r : ℕ) (positive : Bool) :
    (clauseSlotNumber r positive 0 % 2 == 0) = positive := by
  cases positive <;> simp [clauseSlotNumber] <;> omega

/-- Advancing to the second half-edge retains its slot order and changes parity. -/
theorem clauseSlot_second_eq_succ (r : ℕ) (positive : Bool) :
    clauseSlotNumber r positive 1 = clauseSlotNumber r positive 0 + 1 := rfl

/-- The second clause slot has the opposite parity. -/
theorem clauseSlot_second_even (r : ℕ) (positive : Bool) :
    (clauseSlotNumber r positive 1 % 2 == 0) = !positive := by
  cases positive <;> simp [clauseSlotNumber] <;> omega

/-- The pair calculation returns the two exact graph-label formulas without leaving any work
counts. The runtime charges all generated arithmetic words. -/
theorem clauseLabelPair_run (l : Fin 9 ↪ K) (S : Store K) (r m b : ℕ) (p : Bool)
    (hr : S (l 0) = cnt true r) (hm : S (l 1) = cnt true m) (hb : S (l 2) = cnt true b)
    (he : ∀ i : Fin 9, 3 ≤ i.val → S (l i) = []) :
    Works (clauseLabelPair l p) (4 * b + 12 * m + 84 * r + 85) S
      (some ((), setTwo S (l 7) (l 8)
        (cnt true (terminalLabel b m (clauseSlotNumber r p 0) p))
        (cnt true (terminalLabel b m (clauseSlotNumber r p 1) (!p))))) := by
  let s := clauseSlotNumber r p 0
  let a := terminalLabel b m s p
  let d := terminalLabel b m (s + 1) (!p)
  let T := update S (l 3) (cnt true s)
  let U := update T (l 7) (cnt true a)
  let V := update U (l 3) (cnt true (s + 1))
  let W := update V (l 8) (cnt true d)
  let q := pairSlotIndices.trans l
  let pl := (pairLabelIndices false).trans l
  let pr := (pairLabelIndices true).trans l
  have ne {i j : Fin 9} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hSlot := clauseSlotProgram_run q S r p 0 hr (he 3 (by decide)) (he 5 (by decide))
  have ht₃ : T (l 3) = cnt true s := update_self _ _ _
  have htOther (i : Fin 9) (hi : i ≠ 3) : T (l i) = S (l i) := update_of_ne (ne hi) _ _
  have htWork (i : Fin 9) (hi : 4 ≤ i.val) : T (l i) = [] :=
    (htOther i (by intro h; have hh := congrArg Fin.val h; omega)).trans (he i (by omega))
  have hLeft := terminalLabelProgram_run pl T s m b p ht₃
    ((htOther 1 (by decide)).trans hm) ((htOther 2 (by decide)).trans hb)
    (htWork 4 (by decide)) (htWork 5 (by decide)) (htWork 6 (by decide)) (htWork 7 (by decide))
  have hu₃ : U (l 3) = cnt true s := (update_of_ne (ne (by decide)) _ _).trans ht₃
  have hInc : Works (pushWord (l 3) [true]) 1 U (some ((), V)) := by
    have hh := pushWord_run (l 3) [true] U
    rw [hu₃] at hh
    exact hh
  have hv₃ : V (l 3) = cnt true (s + 1) := update_self _ _ _
  have hvOther (i : Fin 9) (h3 : i ≠ 3) (h7 : i ≠ 7) : V (l i) = S (l i) := by
    simp only [V, U, T, update_of_ne (ne h3), update_of_ne (ne h7)]
  have hvWork (i : Fin 9) (hi : 4 ≤ i.val) (hi7 : i ≠ 7) : V (l i) = [] :=
    (hvOther i (by intro h; have hh := congrArg Fin.val h; omega) hi7).trans (he i (by omega))
  have hRight := terminalLabelProgram_run pr V (s + 1) m b (!p) hv₃
    ((hvOther 1 (by decide) (by decide)).trans hm) ((hvOther 2 (by decide) (by decide)).trans hb)
    (hvWork 4 (by decide) (by decide)) (hvWork 5 (by decide) (by decide))
    (hvWork 6 (by decide) (by decide)) (hvWork 8 (by decide) (by decide))
  have hw₃ : W (l 3) = cnt true (s + 1) := (update_of_ne (ne (by decide)) _ _).trans hv₃
  have hwLen : (W (l 3)).length = s + 1 := by simp [hw₃, cnt]
  have hClear := clear_run (l 3) W
  have hStore : update W (l 3) [] = setTwo S (l 7) (l 8) (cnt true a) (cnt true d) := by
    funext x
    by_cases h3 : x = l 3
    · subst x; simp [setTwo, he 3 (by decide)]
    simp only [W, V, U, T, setTwo, update_of_ne h3]
    by_cases h7 : x = l 7
    · subst x; simp
    by_cases h8 : x = l 8 <;> simp [h7, h8, h3]
  rw [hwLen, hStore] at hClear
  have hEnd := bind_some (q := fun _ => clear (l 3)) hRight hClear
  have hTail := bind_some (q := fun _ => bind (terminalLabelProgram pr (!p)) (fun _ => clear (l 3)))
    hInc hEnd
  have hMiddle := bind_some (q := fun _ => bind (pushWord (l 3) [true]) fun _ =>
    bind (terminalLabelProgram pr (!p)) (fun _ => clear (l 3))) hLeft hTail
  have h := bind_some (q := fun _ => bind (terminalLabelProgram pl p) fun _ =>
    bind (pushWord (l 3) [true]) fun _ =>
      bind (terminalLabelProgram pr (!p)) (fun _ => clear (l 3))) hSlot hMiddle
  rw [clauseSlot_second_eq_succ]
  refine h.mono ?_
  have hs : s ≤ 4 * r + 1 := by dsimp only [s, clauseSlotNumber]; split <;> omega
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
