/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.Fueled
public import MathlibExt.Computability.BinaryNatEncoding
import Mathlib.Data.Num.Lemmas

/-!
# Incrementing a binary numeral

`Rep (· + 1)` on `ℕ`: a finite-state scan from the low bit with a carry, so that a step machine can
keep a counter.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.Fueled

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan

/-- One transition of the incrementing scan: the carry flips the low ones to zeros and the first
zero to one.

Source: derived here. -/
def succStep : Bool → Bool → Bool × List Bool
  | true, true => (true, [false])
  | true, false => (false, [true])
  | false, b => (false, [b])

/-- The numeral after a carry: a final carry adds a high bit.

Source: derived here. -/
def succFinish (c : Bool) : List Bool := if c then [true] else []

/-- Increment a little-endian binary numeral.

Source: derived here. -/
def succBits : List Bool → List Bool := scan succStep succFinish true

theorem scan_succ_nocarry (l : List Bool) : scan succStep succFinish false l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [scan, succStep, ih]

theorem succBits_encodePosNum (p : PosNum) :
    succBits (Computability.encodePosNum p) = Computability.encodePosNum p.succ := by
  induction p with
  | one => simp [succBits, scan, succStep, succFinish, Computability.encodePosNum, PosNum.succ]
  | bit0 p _ =>
    simp [succBits, scan, succStep, scan_succ_nocarry, Computability.encodePosNum, PosNum.succ]
  | bit1 p ih =>
    have := ih
    simp only [succBits] at this
    simp [succBits, scan, succStep, this, Computability.encodePosNum, PosNum.succ]

theorem succBits_encodeNat (n : ℕ) :
    succBits (Computability.encodeNat n) = Computability.encodeNat (n + 1) := by
  have h : ((n + 1 : ℕ) : Num) = Num.succ (n : Num) := by
    rw [Nat.cast_succ, Num.add_one]
  unfold Computability.encodeNat
  rw [h]
  rcases (n : Num) with _ | p
  · simp [succBits, scan, succFinish, Computability.encodeNum, Num.succ, Num.succ',
      Computability.encodePosNum]
  · simp [Computability.encodeNum, Num.succ, Num.succ', succBits_encodePosNum]

/-- Incrementing a natural number has a raw implementation.

Source: derived here. -/
theorem Rep.succ : Rep (fun n : ℕ => n + 1) :=
  ⟨succBits, polyScan _ _ _, fun n => by
    simpa using succBits_encodeNat n⟩

/-- The size of a successor is at most one more than the size.

Source: derived here. -/
theorem size_succ_le (n : ℕ) : (n + 1).size ≤ n.size + 1 := by
  rw [Nat.size_le]
  have h := Nat.lt_size_self n
  calc n + 1 ≤ 2 ^ n.size := h
    _ < 2 ^ (n.size + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := n.size); omega

end Cslib.Complexity.PolynomialEncoding.Fueled
