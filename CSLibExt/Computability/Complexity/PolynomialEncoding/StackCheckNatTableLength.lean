/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackBinaryListLength
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrames
public import Mathlib.Data.Fin.VecNotation

/-!
# Check a raw natural list against a canonical length

Count on a disposable copy, using the actual framed list counter. Malformed
frames or a wrong length reject; otherwise the original table, expected
length and scratch survive. Numeric entries are never used as loop bounds.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function Computability MetaMathlibExt BitstringEncoding TM2Program
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- Read the copied table and put its canonical length on stack 5.
def natTableLengthSlots : Fin 4 ↪ Fin 8 := ⟨![2, 3, 4, 5], by decide⟩

/-- **Validate exact framing and length while preserving the raw natural list.**

Source: derived here. -/
noncomputable def checkNatTableLength (k : Fin 8 ↪ K) : Program K Unit :=
  bind (copy (k 0) (k 2) (k 3)) fun _ =>
    bind (binaryNatListLength (natTableLengthSlots.trans k)) fun _ =>
      bind (equalWord (k 1) (k 5) (k 6) (k 7)) fun same =>
        if same then clear (k 5) else fail

/-- **A polynomial bound for the complete list-length test.**

Source: derived here. -/
def natTableLengthCheckCost (L N : ℕ) : ℕ :=
  2 * L + 2 + ((4 * L + 2 + (L + 1) * (2 * L + 4)) + (3 * N + 3 + (L + 1)))

/-- **Actual bounded run matches the stock decoder and exact list length.** Failure returns
no accepted postcondition. On success every stack has its original contents.

Source: derived here. -/
theorem checkNatTableLength_run (k : Fin 8 ↪ K) (S : Store K) (n : ℕ)
    (h1 : S (k 1) = encodeNat n) (he : ∀ i : Fin 8, 2 ≤ i.val → S (k i) = []) :
    Works (checkNatTableLength k) (natTableLengthCheckCost (S (k 0)).length (S (k 1)).length) S
      ((bitDecode (α := List ℕ) (S (k 0))).bind fun xs =>
        if xs.length = n then some ((), S) else none) := by
  let L := (S (k 0)).length
  let N := (S (k 1)).length
  let P := copy (k 0) (k 2) (k 3)
  let Q := binaryNatListLength (natTableLengthSlots.trans k)
  let R := equalWord (k 1) (k 5) (k 6) (k 7)
  let D (same : Bool) := if same then clear (k 5) else fail
  let tail (_ : Unit) := bind R D
  let afterCopy (_ : Unit) := bind Q tail
  let T := update S (k 2) (S (k 0))
  have hT {i : Fin 8} (hi : i ≠ 2) : T (k i) = S (k i) := update_of_ne (k.injective.ne hi) _ _
  have hT2 : T (k 2) = S (k 0) := update_self _ _ _
  have hP : Works P (2 * L + 2) S (some ((), T)) := by
    have h := copy_run (k 0) (k 2) (k 3) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) (k.injective.ne (by decide)) S (he 3 (by decide))
    simpa only [he 2 (by decide), List.append_nil] using h
  have hQ := binaryNatListLength_run (natTableLengthSlots.trans k) T
    ((hT (by decide)).trans (he 3 (by decide))) ((hT (by decide)).trans (he 4 (by decide)))
    ((hT (by decide)).trans (he 5 (by decide)))
  change Works Q (4 * (T (k 2)).length + 2 +
    (((T (k 2)).length + 1) * (2 * (T (k 2)).length + 4))) T
    ((bitDecode (α := List ℕ) (T (k 2))).map fun xs =>
      ((), setTwo T (k 2) (k 5) [] (encodeNat xs.length))) at hQ
  rw [hT2] at hQ
  let cQ := 4 * L + 2 + (L + 1) * (2 * L + 4)
  let cR := 3 * N + 3
  change Works (bind P afterCopy) (2 * L + 2 + (cQ + (cR + (L + 1)))) S _
  cases hDec : bitDecode (α := List ℕ) (S (k 0)) with
  | none =>
    rw [hDec, Option.map_none] at hQ
    change Works Q cQ T none at hQ
    exact (bind_some (q := afterCopy) hP (bind_none (q := tail) hQ)).mono (by omega)
  | some xs =>
    let U := update S (k 5) (encodeNat xs.length)
    have hStore : setTwo T (k 2) (k 5) [] (encodeNat xs.length) = U := by
      have hReset : update T (k 2) [] = S := by
        unfold T
        rw [update_idem, ← he 2 (by decide), update_eq_self]
      unfold setTwo
      rw [hReset]
    rw [hDec, Option.map_some, hStore] at hQ
    have hU {i : Fin 8} (hi : i ≠ 5) : U (k i) = S (k i) := update_of_ne (k.injective.ne hi) _ _
    have hU1 : U (k 1) = S (k 1) := hU (by decide)
    have hU5 : U (k 5) = encodeNat xs.length := update_self _ _ _
    have hd : Distinct4 (k 1) (k 5) (k 6) (k 7) :=
      ⟨k.injective.ne (by decide), k.injective.ne (by decide), k.injective.ne (by decide),
        k.injective.ne (by decide), k.injective.ne (by decide), k.injective.ne (by decide)⟩
    have hr := equalWord_run (k 1) (k 5) (k 6) (k 7) hd U
      ((hU (by decide)).trans (he 6 (by decide))) ((hU (by decide)).trans (he 7 (by decide)))
    rw [hU1, hU5] at hr
    have hEq : S (k 1) = encodeNat xs.length ↔ xs.length = n := by
      rw [h1]
      constructor
      · intro h
        exact (by simpa only [decode_encodeNat] using congrArg decodeNat h : n = xs.length).symm
      · intro h
        rw [h]
    have hR : Works R cR U (some (decide (xs.length = n), U)) := by
      simpa only [hEq] using hr
    have hClear := clear_run (k 5) U
    have hEnd : update U (k 5) [] = S := by
      unfold U
      rw [update_idem, ← he 5 (by decide), update_eq_self]
    rw [hU5, hEnd] at hClear
    have hl : xs.length ≤ L := decoded_list_length_le hDec
    have hLen : (encodeNat xs.length).length ≤ L := by
      rw [BinaryNatEncoding.length_encodeNat, Nat.size_le]
      exact hl.trans_lt (Nat.lt_pow_self (by decide : 1 < 2))
    have hD : Works (D (decide (xs.length = n))) (L + 1) U
        (if xs.length = n then some ((), S) else none) := by
      by_cases h : xs.length = n
      · simpa only [D, decide_eq_true h, ite_eq_left h, ite_true] using
          hClear.mono (Nat.add_le_add_right hLen 1)
      · simpa only [D, decide_eq_false h, Bool.false_eq_true, ite_false, ite_eq_right h] using
          (fail_run (α := Unit) U).mono (show 1 ≤ L + 1 by omega)
    exact bind_some (q := afterCopy) hP
      (bind_some (q := tail) hQ (bind_some (q := D) hR hD))

end Cslib.Complexity.PolynomialEncoding.StackWords
