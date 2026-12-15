/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrames
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.Tactic.FinCases

/-!
# The equality table of three name registers

Three comparisons of raw canonical name words suffice for the finite clause preparation
choices. The original names can be recovered from the shifted names for this proof of
correctness, but the machine only compares the stored bits and restores its scratch.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Find the stack for an input name in a layout whose first three slots are the names. -/
def comparisonName (l : Fin 5 ↪ K) (i : Fin 3) : K := l ⟨i.val, by have := i.isLt; omega⟩

/-- Compare pairs `(0,1)`, `(0,2)`, and `(1,2)` using stacks 3 and 4 for scratch. -/
noncomputable def compareThreeNames (l : Fin 5 ↪ K) : Program K (Bool × Bool × Bool) :=
  bind (equalWord (l 0) (l 1) (l 3) (l 4)) fun b01 =>
    bind (equalWord (l 0) (l 2) (l 3) (l 4)) fun b02 =>
      bind (equalWord (l 1) (l 2) (l 3) (l 4)) fun b12 => pure (b01, b02, b12)

/-- Recover the whole symmetric equality table from its three off-diagonal entries. -/
def nameEqualityTable (p : Bool × Bool × Bool) (i j : Fin 3) : Bool :=
  if i = j then true else match i.val + j.val with
  | 1 => p.1
  | 2 => p.2.1
  | _ => p.2.2

/-- The table records exact equality of the original names. -/
theorem nameEqualityTable_correct (names : Fin 3 → ℕ) (i j : Fin 3) :
    nameEqualityTable (decide (names 0 = names 1), decide (names 0 = names 2),
      decide (names 1 = names 2)) i j = decide (names i = names j) := by
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact (decide_eq_true rfl).symm
    | exact decide_eq_decide.mpr eq_comm

private theorem binaryName_eq_iff (a b : ℕ) : encodeNat (a + 3) = encodeNat (b + 3) ↔ a = b := by
  constructor
  · intro h
    have he : bitEncode (a + 3) = bitEncode (b + 3) := h
    have hh := congrArg (bitDecode (α := ℕ)) he
    simp only [bitDecode_bitEncode, Option.some.injEq] at hh
    omega
  · rintro rfl
    rfl

/-- The machine fills the three table entries with time linear in the maximum bit length of
one name, leaving the entire store unchanged. -/
theorem compareThreeNames_run (l : Fin 5 ↪ K) (S : Store K) (B : ℕ) (names : Fin 3 → ℕ)
    (h₃ : S (l 3) = []) (h₄ : S (l 4) = [])
    (hn : ∀ i, S (comparisonName l i) = encodeNat (names i + 3))
    (hB : ∀ i, (S (comparisonName l i)).length ≤ B) :
    Works (compareThreeNames l) (9 * B + 10) S
      (some ((decide (names 0 = names 1), decide (names 0 = names 2),
        decide (names 1 = names 2)), S)) := by
  have distinct {a b : Fin 5} (hne : a ≠ b) : l a ≠ l b := fun h => hne (l.injective h)
  have hpair (i j : Fin 3) (hne : i ≠ j) :
      Works (equalWord (comparisonName l i) (comparisonName l j) (l 3) (l 4))
        (3 * B + 3) S (some (decide (names i = names j), S)) := by
    have hleft (k : Fin 3) (r : Fin 5) (hr : 3 ≤ r.val) : comparisonName l k ≠ l r := by
      intro h
      have hh := congrArg Fin.val (l.injective h)
      have hk := k.isLt
      change k.val = r.val at hh
      omega
    have hij : comparisonName l i ≠ comparisonName l j :=
      fun h => hne (Fin.ext (congrArg (fun x : Fin 5 => x.val) (l.injective h)))
    have hd := Distinct4.mk hij (hleft i 3 (by decide)) (hleft i 4 (by decide))
      (hleft j 3 (by decide)) (hleft j 4 (by decide)) (distinct (by decide))
    have hp := (equalWord_run _ _ _ _ hd S h₃ h₄).mono
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (hB i)) 3)
    simpa only [hn, binaryName_eq_iff] using hp
  unfold compareThreeNames
  have hLast := bind_some (q := fun b12 => pure (decide (names 0 = names 1),
    decide (names 0 = names 2), b12)) (hpair 1 2 (by decide))
      (pure_run (decide (names 0 = names 1), decide (names 0 = names 2),
        decide (names 1 = names 2)) S)
  refine (bind_some (hpair 0 1 (by decide)) (bind_some (hpair 0 2 (by decide)) hLast)).mono ?_
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
