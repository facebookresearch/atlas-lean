/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Bytes and tactics shared by the spec and the model

Octets are `UInt8`, byte strings `List UInt8`.
-/

namespace Quic9002

/-- `omega` on goals it proves without `Classical.choice`: conjunction and `↔` goals are
split first (plain `omega` closes a conjunction goal through `Classical.choice`). -/
scoped macro (name := omegaNc) "omega_nc" : tactic => `(tactic|
  (repeat' (first | apply And.intro | apply Iff.intro)
   all_goals (try intro)
   all_goals (try simp only [Decidable.not_and_iff_not_or_not] at *)
   all_goals omega))

/-- ASCII bytes of a label, given as its characters: RFC 9001 §5.1 encodes labels "as bytes
using ASCII without quotes or any trailing NUL byte". (Characters rather than a `String`:
core's `String.toList` depends on `Classical.choice`.) -/
def ascii (cs : List Char) : List UInt8 := cs.map (fun c => c.toNat.toUInt8)

/-- Big-endian bytes of a 16-bit value. -/
def be16 (x : UInt16) : List UInt8 := [(x >>> 8).toUInt8, x.toUInt8]

/-- Big-endian bytes of a 32-bit value. -/
def be32 (x : UInt32) : List UInt8 :=
  [(x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]

/-- XOR the first `n` bytes of `bytes` with `mask`, byte by byte; bytes past `n` (or past
the end of `mask`) are unchanged. -/
def xorPrefix : Nat → List UInt8 → List UInt8 → List UInt8
  | n + 1, b :: bs, m :: ms => (b ^^^ m) :: xorPrefix n bs ms
  | _, bytes, _ => bytes

theorem xorPrefix_length (n : Nat) (bytes mask : List UInt8) :
    (xorPrefix n bytes mask).length = bytes.length := by
  induction n generalizing bytes mask with
  | zero => simp [xorPrefix]
  | succ n ih =>
    cases bytes with
    | nil => simp [xorPrefix]
    | cons b bs => cases mask with
      | nil => simp [xorPrefix]
      | cons m ms => simp [xorPrefix, ih]

/-- Applying the same XOR twice restores the bytes. -/
theorem xorPrefix_xorPrefix (n : Nat) (bytes mask : List UInt8) :
    xorPrefix n (xorPrefix n bytes mask) mask = bytes := by
  induction n generalizing bytes mask with
  | zero => simp [xorPrefix]
  | succ n ih =>
    cases bytes with
    | nil => simp [xorPrefix]
    | cons b bs => cases mask with
      | nil => simp [xorPrefix]
      | cons m ms =>
        simp only [xorPrefix, ih, UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]

/-- XOR with a mask restricted to bits `0x1f` never changes bit `0x80` (the header form). -/
theorem headerForm_xor_mask (b m : UInt8) (M : UInt8) (hM : M &&& 0x80 = 0) :
    (b ^^^ (m &&& M)) &&& 0x80 = b &&& 0x80 := by
  apply UInt8.toBitVec_inj.mp
  have hM' := congrArg UInt8.toBitVec hM
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_xor] at hM' ⊢
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hb := congrArg (fun v => v.getLsbD i) hM'
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor] at hb ⊢
  have : i < 8 := hi
  rcases i with _|_|_|_|_|_|_|_|i <;> simp_all <;> omega

end Quic9002
