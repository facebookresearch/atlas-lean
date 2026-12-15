/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostClauseLabelPair
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrameAppend
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackTransferPair
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackClearWords

/-!
# Printing an occurrence's two terminal labels and recording its name

Use the loaded ring fields and local rank to calculate the two terminal addresses. Replace the
consumed literal with two framed unary labels. Also prepend the original name to the encountered
list, so the next literal's count excludes this literal until it has actually been visited.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Map the ring fields at 5–7 and output labels at 21–22. -/
def occurrencePairIndices : Fin 9 ↪ Fin 24 where
  toFun i := match i.val with
    | 0 => 7
    | 1 => 5
    | 2 => 6
    | _ => ⟨i.val + 14, by have := i.isLt; omega⟩
  inj' := by decide

/-- The selected name is at 1 and the earlier-name table is at 4. -/
def recordNameIndices : Fin 5 ↪ Fin 24 where
  toFun i := match i.val with
    | 0 => 1
    | 1 => 4
    | _ => ⟨i.val + 15, by have := i.isLt; omega⟩
  inj' := by decide

/-- Send the two labels as a forward frame sequence into the consumed literal stack. -/
def occurrencePairOutputIndices : Fin 4 ↪ Fin 24 where
  toFun i := match i.val with
    | 0 => 21
    | 1 => 22
    | 2 => 23
    | _ => 0
  inj' := by decide

/-- The temporary name and three generated ring fields. -/
def occurrenceFieldRegisters (l : Fin 24 ↪ K) : List K := [l 1, l 5, l 6, l 7]

/-- Serialize the two endpoint counts in their input/output half-edge order. -/
def terminalPairWord (a b : ℕ) : List Bool := delimit (cnt true a) ++ delimit (cnt true b)

/-- Write both labels, record the name, and clear the four temporary metadata registers. -/
noncomputable def finishOccurrence (l : Fin 24 ↪ K) (positive : Bool) : Program K Unit :=
  bind (clauseLabelPair (occurrencePairIndices.trans l) positive) fun _ =>
    bind (prependFramedCopy (recordNameIndices.trans l)) fun _ =>
      bind (transferFramedPair (occurrencePairOutputIndices.trans l)) fun _ =>
        clearWords (occurrenceFieldRegisters l)

/-- The exact occurrence output given the loaded metadata. Every arithmetic counter and
framing move is included in the bound. -/
theorem finishOccurrence_run (l : Fin 24 ↪ K) (S : Store K) (base size rank : ℕ)
    (positive : Bool) (h₀ : S (l 0) = []) (hm : S (l 5) = cnt true size)
    (hb : S (l 6) = cnt true base) (hr : S (l 7) = cnt true rank)
    (he : ∀ i : Fin 24, 17 ≤ i.val → S (l i) = []) :
    let a := terminalLabel base size (clauseSlotNumber rank positive 0) positive
    let b := terminalLabel base size (clauseSlotNumber rank positive 1) (!positive)
    Works (finishOccurrence l positive)
      (5 * base + 13 * size + 85 * rank + 6 * (S (l 1)).length + 3 * (a + b) + 100) S
      (some ((), clearWordsStore (occurrenceFieldRegisters l)
        (setTwo S (l 4) (l 0) (delimit (S (l 1)) ++ S (l 4)) (terminalPairWord a b)))) := by
  dsimp only
  let a := terminalLabel base size (clauseSlotNumber rank positive 0) positive
  let b := terminalLabel base size (clauseSlotNumber rank positive 1) (!positive)
  let w := S (l 1)
  let prev := delimit w ++ S (l 4)
  let T := setTwo S (l 21) (l 22) (cnt true a) (cnt true b)
  let U := update T (l 4) prev
  let V := setTwo S (l 4) (l 0) prev (terminalPairWord a b)
  let p := occurrencePairIndices.trans l
  let q := recordNameIndices.trans l
  let r := occurrencePairOutputIndices.trans l
  have ne {i j : Fin 24} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hP (i : Fin 9) (hi : 3 ≤ i.val) : S (p i) = [] := by
    have h : ∀ i : Fin 9, 3 ≤ i.val → 17 ≤ (occurrencePairIndices i).val := by decide
    exact he _ (h i hi)
  have hPair := clauseLabelPair_run p S rank size base positive hr hm hb hP
  have htOther (i : Fin 24) (h21 : i ≠ 21) (h22 : i ≠ 22) : T (l i) = S (l i) := by
    simp only [T, setTwo, update_of_ne (ne h21), update_of_ne (ne h22)]
  have hT1 : T (q 0) = w := htOther 1 (by decide) (by decide)
  have hT4 : T (q 1) = S (l 4) := htOther 4 (by decide) (by decide)
  have hq (i : Fin 24) (hi : 17 ≤ i.val) (h21 : i ≠ 21) (h22 : i ≠ 22) : T (l i) = [] :=
    (htOther i h21 h22).trans (he i hi)
  have hAppend := prependFramedCopy_run q T (hq 17 (by decide) (by decide) (by decide))
    (hq 18 (by decide) (by decide) (by decide)) (hq 19 (by decide) (by decide) (by decide))
  rw [hT1, hT4] at hAppend
  have hU0 : U (r 0) = cnt true a := by
    change U (l 21) = _
    simp [U, T, setTwo]
  have hU1 : U (r 1) = cnt true b := by
    change U (l 22) = _
    simp [U, T, setTwo]
  have hU2 : U (r 2) = [] := (update_of_ne (ne (by decide)) _ _).trans
    (hq 23 (by decide) (by decide) (by decide))
  have hU3 : U (r 3) = [] := (update_of_ne (ne (by decide)) _ _).trans
    ((htOther 0 (by decide) (by decide)).trans h₀)
  have hTransfer := transferFramedPair_run r U hU2
  rw [hU0, hU1, hU3, List.append_nil] at hTransfer
  have hStore : update (setTwo U (r 0) (r 1) [] []) (r 3) (terminalPairWord a b) = V := by
    change update (setTwo U (l 21) (l 22) [] []) (l 0) (terminalPairWord a b) = V
    funext x
    by_cases h0 : x = l 0
    · subst x; simp [V, setTwo]
    by_cases h4 : x = l 4
    · subst x; simp [V, U, setTwo]
    by_cases h21 : x = l 21
    · subst x; simp [V, setTwo, he 21 (by decide)]
    by_cases h22 : x = l 22
    · subst x; simp [V, setTwo, he 22 (by decide)]
    simp only [V, U, T, setTwo, update_of_ne h0, update_of_ne h4, update_of_ne h21,
      update_of_ne h22]
  change Works (transferFramedPair r) _ U
    (some ((), update (setTwo U (r 0) (r 1) [] []) (r 3) (terminalPairWord a b))) at hTransfer
  rw [hStore] at hTransfer
  have hClear := clearWords_run (occurrenceFieldRegisters l) V
  have hC : clearWordsBound (occurrenceFieldRegisters l) V = w.length + size + base + rank + 5 := by
    simp [clearWordsBound, occurrenceFieldRegisters, V, setTwo, hm, hb, hr, cnt, w]
    omega
  rw [hC] at hClear
  have h₁ := bind_some (q := fun _ => clearWords (occurrenceFieldRegisters l)) hTransfer hClear
  have h₂ := bind_some (q := fun _ => bind (transferFramedPair r)
    (fun _ => clearWords (occurrenceFieldRegisters l))) hAppend h₁
  have h := bind_some (q := fun _ => bind (prependFramedCopy q) fun _ =>
    bind (transferFramedPair r) (fun _ => clearWords (occurrenceFieldRegisters l))) hPair h₂
  refine h.mono ?_
  simp only [cnt, List.length_replicate, w]
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
