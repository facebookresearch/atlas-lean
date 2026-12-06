/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Byte and bit access

Octets are `UInt8`; every position, length and field value is a `Nat`. The helpers below are
the only way the specification and the models read input. `byteAt` returns `0` past the end;
every decision that depends on a read is guarded by a length test, though some record builders
(`Spec.headerOf`) read first and leave the test to their caller (`Spec.parseHeader`).
-/

namespace Rfc8878Zstd

/-- An input buffer. -/
abbrev Bytes := List UInt8

/-- The octet at position `i`, or `0` past the end. -/
def byteAt (b : Bytes) (i : Nat) : Nat := (b.getD i 0).toNat

/-- The little-endian unsigned value of the `n` octets starting at `pos`. -/
def le (b : Bytes) (pos : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => byteAt b pos + 256 * le b (pos + 1) n

/-- Bit `i` of a buffer read as a little-endian bit sequence (bit 0 is the least significant
bit of octet 0), or `0` past the end. -/
def bitAt (b : Bytes) (i : Nat) : Nat := byteAt b (i / 8) / 2 ^ (i % 8) % 2

/-- The `n` bits starting at bit `pos`, little-endian: bit `pos` is the least significant. -/
def bits (b : Bytes) (pos : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => bitAt b pos + 2 * bits b (pos + 1) n

theorem byteAt_lt (b : Bytes) (i : Nat) : byteAt b i < 256 := by
  unfold byteAt
  exact (b.getD i 0).toNat_lt

theorem le_lt (b : Bytes) (pos : Nat) : ∀ n, le b pos n < 256 ^ n
  | 0 => by simp [le]
  | n + 1 => by
    have h1 := byteAt_lt b pos
    have h2 := le_lt b (pos + 1) n
    simp only [le, Nat.pow_succ]
    have : 256 * le b (pos + 1) n ≤ 256 * (256 ^ n - 1) := Nat.mul_le_mul_left _ (by omega)
    have h3 : 256 * (256 ^ n - 1) = 256 ^ n * 256 - 256 := by
      rw [Nat.mul_sub, Nat.mul_comm]
    omega

theorem bitAt_lt (b : Bytes) (i : Nat) : bitAt b i < 2 := by
  unfold bitAt; exact Nat.mod_lt _ (by decide)

theorem bits_lt (b : Bytes) (pos : Nat) : ∀ n, bits b pos n < 2 ^ n
  | 0 => by simp [bits]
  | n + 1 => by
    have h1 := bitAt_lt b pos
    have h2 := bits_lt b (pos + 1) n
    simp only [bits, Nat.pow_succ]
    omega

/-- Reading `n + 1` bits is reading `n` bits plus the top bit. -/
theorem bits_succ_top (b : Bytes) (pos : Nat) :
    ∀ n, bits b pos (n + 1) = bits b pos n + 2 ^ n * bitAt b (pos + n)
  | 0 => by simp [bits]
  | n + 1 => by
    have ih := bits_succ_top b (pos + 1) n
    simp only [bits] at ih ⊢
    rw [ih, Nat.pow_succ, show pos + 1 + n = pos + (n + 1) by omega]
    rw [Nat.mul_add, Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc]
    omega

/-- The low `n` bits of an `n + 1`-bit read are the `n`-bit read. -/
theorem bits_succ_mod (b : Bytes) (pos n : Nat) :
    bits b pos (n + 1) % 2 ^ n = bits b pos n := by
  rw [bits_succ_top]
  have := bits_lt b pos n
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this]

/-- The top bit of an `n + 1`-bit read. -/
theorem bits_succ_div (b : Bytes) (pos n : Nat) :
    bits b pos (n + 1) / 2 ^ n = bitAt b (pos + n) := by
  rw [bits_succ_top]
  have := bits_lt b pos n
  have hp : 0 < 2 ^ n := Nat.two_pow_pos n
  rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt this, Nat.zero_add]

/-- Reading inside a prefix reads the original buffer. -/
theorem byteAt_take' : ∀ (b : Bytes) (n i : Nat), i < n → byteAt (b.take n) i = byteAt b i
  | [], n, _, _ => by rw [List.take_nil]
  | _ :: _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: t, n + 1, i + 1, h => by
    unfold byteAt
    simp only [List.take_succ_cons, List.getD_cons_succ]
    exact byteAt_take' t n i (Nat.lt_of_succ_lt_succ h)

theorem le_take (b : Bytes) (n : Nat) :
    ∀ (pos k : Nat), pos + k ≤ n → le (b.take n) pos k = le b pos k
  | _, 0, _ => rfl
  | pos, k + 1, h => by
    simp only [le]
    rw [byteAt_take' b n pos (by omega), le_take b n (pos + 1) k (by omega)]

/-- Reading a suffix reads the original buffer further on. -/
theorem byteAt_drop : ∀ (b : Bytes) (s i : Nat), byteAt (b.drop s) i = byteAt b (s + i)
  | b, 0, i => by rw [List.drop_zero, Nat.zero_add]
  | [], _ + 1, i => by rw [List.drop_nil]; rfl
  | _ :: t, s + 1, i => by
    rw [List.drop_succ_cons, byteAt_drop t s i, show s + 1 + i = (s + i) + 1 by omega]
    rfl

theorem le_drop (b : Bytes) (s : Nat) : ∀ (pos k : Nat), le (b.drop s) pos k = le b (s + pos) k
  | _, 0 => rfl
  | pos, k + 1 => by
    simp only [le]
    rw [byteAt_drop, le_drop b s (pos + 1) k, Nat.add_assoc]

/-- A little-endian read splits at any byte boundary. -/
theorem le_add (b : Bytes) :
    ∀ (pos m k : Nat), le b pos (m + k) = le b pos m + 256 ^ m * le b (pos + m) k
  | pos, 0, k => by simp [le]
  | pos, m + 1, k => by
    rw [show m + 1 + k = (m + k) + 1 by omega]
    simp only [le]
    rw [le_add b (pos + 1) m k, show pos + 1 + m = pos + (m + 1) by omega, Nat.pow_succ]
    rw [Nat.mul_add, Nat.add_assoc, Nat.mul_comm (256 ^ m) 256, Nat.mul_assoc]

/-- `if` with a true condition (stated here to keep proofs free of deprecated core names). -/
theorem iteT {α : Sort _} {c : Prop} [inst : Decidable c] {a b : α} (h : c) : ite c a b = a := by
  cases inst with
  | isFalse hn => exact absurd h hn
  | isTrue _ => rfl

/-- `if` with a false condition. -/
theorem iteF {α : Sort _} {c : Prop} [inst : Decidable c] {a b : α} (h : ¬c) : ite c a b = b := by
  cases inst with
  | isFalse _ => rfl
  | isTrue hc => exact absurd hc h

/-- The bit length of `n`: `0` for `0`, otherwise `⌊log₂ n⌋ + 1`. -/
def bitLength (n : Nat) : Nat := if n = 0 then 0 else Nat.log2 n + 1

end Rfc8878Zstd
