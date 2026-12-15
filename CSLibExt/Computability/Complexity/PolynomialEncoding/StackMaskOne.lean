/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackWords
public import Mathlib.Data.Num.Lemmas

/-!
# Test whether a raw natural payload decodes to one

For the total binary natural decoder, one has exactly one representation:
`[true]`. A longer word or one beginning with a zero denotes a larger number.
The stack test is exact on every bitstring, not just canonically written ones.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function Computability StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **A raw payload decodes to one exactly when it is the singleton true bit.**

Source: derived here. -/
theorem decodeNat_eq_one_iff (bits : List Bool) : decodeNat bits = 1 ↔ bits = [true] := by
  cases bits with
  | nil => decide
  | cons b tail =>
    cases b with
    | false =>
      have hp := PosNum.to_nat_pos (decodePosNum tail)
      have he : decodeNat (false :: tail) = ((decodePosNum tail).bit0 : ℕ) := by
        simp only [decodeNat, decodeNum, List.cons_ne_nil, ite_false, decodePosNum,
          PosNum.cast_to_num, Num.cast_pos]
      have hval : decodeNat (false :: tail) =
          (decodePosNum tail : ℕ) + (decodePosNum tail : ℕ) :=
        he.trans (PosNum.cast_bit0 (α := ℕ) (decodePosNum tail))
      have hn : (decodePosNum tail : ℕ) + (decodePosNum tail : ℕ) ≠ 1 := by omega
      simp only [hval, hn, List.cons.injEq, Bool.false_eq_true, false_and]
    | true =>
      cases tail with
      | nil => decide
      | cons b tail =>
        have hp := PosNum.to_nat_pos (decodePosNum (b :: tail))
        have he : decodeNat (true :: b :: tail) = ((decodePosNum (b :: tail)).bit1 : ℕ) := by
          simp only [decodeNat, decodeNum, List.cons_ne_nil, ite_false, decodePosNum,
            PosNum.cast_to_num, Num.cast_pos]
        have hval : decodeNat (true :: b :: tail) =
            (decodePosNum (b :: tail) : ℕ) + (decodePosNum (b :: tail) : ℕ) + 1 :=
          he.trans (PosNum.cast_bit1 (α := ℕ) (decodePosNum (b :: tail)))
        have hn : (decodePosNum (b :: tail) : ℕ) + (decodePosNum (b :: tail) : ℕ) + 1 ≠ 1 := by
          omega
        simp only [hval, hn, List.cons.injEq, List.cons_ne_nil, and_false]

/-- **Consume a raw mask value and return whether it decodes to one.**

Source: derived here. -/
noncomputable def consumeMaskOne (a : K) : Program K Bool :=
  bind (pop a) fun head => bind (empty a) fun tailEmpty =>
    bind (clear a) fun _ => pure (decide (head = some true) && tailEmpty)

private theorem raw_one_test (w : List Bool) :
    (decide (w.head? = some true) && w.tail.isEmpty) = (decodeNat w == 1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, decodeNat_eq_one_iff]
  cases w with
  | nil => simp
  | cons b rest => cases b <;> simp

/-- **Actual linear-time consumption of the raw mask value.** All other stacks are preserved.

Source: derived here. -/
theorem consumeMaskOne_run (a : K) (S : Store K) :
    Works (consumeMaskOne a) ((S a).length + 4) S
      (some (decodeNat (S a) == 1, update S a [])) := by
  let T := update S a (S a).tail
  let U := update S a []
  let b := (S a).head?
  let e := (S a).tail.isEmpty
  let answer := decide (b = some true) && e
  have hat : T a = (S a).tail := update_self _ _ _
  have hEnd : update T a [] = U := by simp only [T, U, update_idem]
  have hEmpty := empty_run a T
  rw [hat] at hEmpty
  have hClear := clear_run a T
  rw [hat, hEnd] at hClear
  let finish (head : Option Bool) (tailEmpty : Bool) : Program K Bool :=
    bind (clear a) fun _ => pure (decide (head = some true) && tailEmpty)
  let cont (head : Option Bool) := bind (empty a) (finish head)
  have h := bind_some (q := cont) (pop_run a S)
    (bind_some (q := finish b) hEmpty
      (bind_some (q := fun _ : Unit => pure answer) hClear (pure_run answer U)))
  have hEq : answer = (decodeNat (S a) == 1) := raw_one_test _
  rw [hEq] at h
  have hlen : (S a).tail.length ≤ (S a).length := by rw [List.length_tail]; exact Nat.sub_le _ _
  change Works (bind (pop a) cont) ((S a).length + 4) S _
  exact h.mono (by omega)

end Cslib.Complexity.PolynomialEncoding.StackWords
