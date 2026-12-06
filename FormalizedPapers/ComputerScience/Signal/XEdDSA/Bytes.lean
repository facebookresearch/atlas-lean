/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Octet strings

Keys, signatures and hashes are lists of octets read as little-endian integers,
as RFC 7748 §5 and RFC 8032 §5.1.2 encode field elements and scalars. Reads past
the end of a list yield zero. Keys are 32 octets and signatures 64 (XEdDSA) or
96 (VXEdDSA); the definitions accept any list, so results stated for all lists
cover those lengths. On other lengths only the numeric reads are zero-extended;
octet lists handed to the abstract group (such as `R`) pass through unchanged,
and no fidelity is claimed there.
-/

namespace Xeddsa

/-- Octet `i` of `b`, or `0` past the end. -/
def byteAt (b : List UInt8) (i : Nat) : Nat :=
  (b.getD i 0).toNat

/-- Little-endian value of the `n` octets of `b` starting at `o`. -/
def leN (b : List UInt8) (o : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => byteAt b o + 256 * leN b (o + 1) n

/-- The 256-bit little-endian integer of the 32 octets starting at `o`. -/
def le32 (b : List UInt8) (o : Nat) : Nat :=
  leN b o 32

/-- `n` as `len` little-endian octets (reduced modulo 256^len). -/
def toLE (n : Nat) : Nat → List UInt8
  | 0 => []
  | len + 1 => (n % 256).toUInt8 :: toLE (n / 256) len

/-- An octet is below 256. -/
theorem byteAt_lt (b : List UInt8) (i : Nat) : byteAt b i < 256 :=
  (b.getD i 0).toNat_lt

/-- `n` octets are below `256 ^ n`. -/
theorem leN_lt (b : List UInt8) : ∀ (o n : Nat), leN b o n < 256 ^ n
  | _, 0 => by simp [leN]
  | o, n + 1 => by
    have h1 := byteAt_lt b o
    have h2 := leN_lt b (o + 1) n
    simp only [leN, Nat.pow_succ]
    have : 256 * leN b (o + 1) n + 256 ≤ 256 * 256 ^ n := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 256 h2
    rw [Nat.mul_comm (256 ^ n) 256]
    omega

/-- The top octet splits off: `leN b o (n + 1) = leN b o n + 256^n * b[o + n]`. -/
theorem leN_succ_top (b : List UInt8) : ∀ (o n : Nat),
    leN b o (n + 1) = leN b o n + 256 ^ n * byteAt b (o + n)
  | o, 0 => by simp [leN]
  | o, n + 1 => by
    have ih := leN_succ_top b (o + 1) n
    have e : o + 1 + n = o + (n + 1) := by omega
    rw [leN, ih, leN, e, Nat.mul_add, Nat.pow_succ, Nat.mul_comm (256 ^ n) 256, Nat.mul_assoc,
      Nat.add_assoc]

/-- A 32-octet field is its low 31 octets plus `2^248` times octet 31. -/
theorem le32_split (b : List UInt8) (o : Nat) :
    le32 b o = leN b o 31 + 2 ^ 248 * byteAt b (o + 31) ∧ leN b o 31 < 2 ^ 248 := by
  refine ⟨?_, ?_⟩
  · unfold le32; rw [leN_succ_top]
  · have := leN_lt b o 31; simpa using this

/-- 32 octets are below `2 ^ 256`. -/
theorem le32_lt (b : List UInt8) (o : Nat) : le32 b o < 2 ^ 256 := by
  have := leN_lt b o 32; simpa [le32] using this

end Xeddsa
