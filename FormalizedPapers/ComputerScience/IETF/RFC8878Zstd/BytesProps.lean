/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8878Zstd.Bytes

/-!
# Byte reads across concatenation, and little-endian writing

Lemmas for reasoning about buffers a writer assembles by concatenation: `byteAt` and `le` read
through an appended prefix (`byteAt_append_right`, `le_append_right`) or stay inside it
(`le_append_left`), and `leBytes n v`, the `n` low octets of `v` in little-endian order, reads
back as `v` (`le_leBytes`).
-/

namespace Rfc8878Zstd

/-- The `n` low octets of `v`, little-endian. -/
def leBytes : Nat → Nat → Bytes
  | 0, _ => []
  | n + 1, v => (v % 256).toUInt8 :: leBytes n (v / 256)

theorem leBytes_length : ∀ n v, (leBytes n v).length = n
  | 0, _ => rfl
  | n + 1, v => by
    show (leBytes n (v / 256)).length + 1 = n + 1
    rw [leBytes_length n (v / 256)]

theorem byteAt_cons_zero (x : UInt8) (xs : Bytes) : byteAt (x :: xs) 0 = x.toNat := rfl

theorem byteAt_cons_succ (x : UInt8) (xs : Bytes) (i : Nat) :
    byteAt (x :: xs) (i + 1) = byteAt xs i := by
  unfold byteAt
  rw [List.getD_cons_succ]

theorem le_cons_succ (x : UInt8) (xs : Bytes) : ∀ (p k : Nat), le (x :: xs) (p + 1) k = le xs p k
  | _, 0 => rfl
  | p, k + 1 => by
    simp only [le]
    rw [byteAt_cons_succ, le_cons_succ x xs (p + 1) k]

theorem byteAt_append_right : ∀ (A X : Bytes) (i : Nat), byteAt (A ++ X) (A.length + i) = byteAt X i
  | [], X, i => by rw [List.nil_append, List.length_nil, Nat.zero_add]
  | a :: A, X, i => by
    rw [List.cons_append, List.length_cons, show A.length + 1 + i = (A.length + i) + 1 by omega,
      byteAt_cons_succ, byteAt_append_right A X i]

theorem byteAt_append_left : ∀ (A X : Bytes) (i : Nat), i < A.length →
    byteAt (A ++ X) i = byteAt A i
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | a :: A, X, i + 1, h => by
    rw [List.cons_append, byteAt_cons_succ, byteAt_cons_succ]
    exact byteAt_append_left A X i (by rw [List.length_cons] at h; omega)

theorem le_append_right (A X : Bytes) : ∀ (i k : Nat), le (A ++ X) (A.length + i) k = le X i k
  | _, 0 => rfl
  | i, k + 1 => by
    simp only [le]
    rw [byteAt_append_right, show A.length + i + 1 = A.length + (i + 1) by omega,
      le_append_right A X (i + 1) k]

theorem le_append_left (A X : Bytes) : ∀ (i k : Nat), i + k ≤ A.length →
    le (A ++ X) i k = le A i k
  | _, 0, _ => rfl
  | i, k + 1, h => by
    simp only [le]
    rw [byteAt_append_left A X i (by omega), le_append_left A X (i + 1) k (by omega)]

theorem byteAt_append_ge (A X : Bytes) (i : Nat) (h : A.length ≤ i) :
    byteAt (A ++ X) i = byteAt X (i - A.length) := by
  have := byteAt_append_right A X (i - A.length)
  rwa [show A.length + (i - A.length) = i by omega] at this

theorem le_append_ge (A X : Bytes) (i k : Nat) (h : A.length ≤ i) :
    le (A ++ X) i k = le X (i - A.length) k := by
  have := le_append_right A X (i - A.length) k
  rwa [show A.length + (i - A.length) = i by omega] at this

theorem toNat_toUInt8_mod (v : Nat) : (v % 256).toUInt8.toNat = v % 256 := by
  rw [Nat.toUInt8, UInt8.toNat_ofNat', show (2 : Nat) ^ 8 = 256 from rfl, Nat.mod_mod]

/-- `leBytes n v` reads back as `v` when `v < 256^n`. -/
theorem le_leBytes (Y : Bytes) : ∀ (n v : Nat), v < 256 ^ n → le (leBytes n v ++ Y) 0 n = v
  | 0, v, h => by
    rw [Nat.pow_zero] at h
    show 0 = v
    omega
  | n + 1, v, h => by
    show byteAt ((v % 256).toUInt8 :: (leBytes n (v / 256) ++ Y)) 0 +
      256 * le ((v % 256).toUInt8 :: (leBytes n (v / 256) ++ Y)) (0 + 1) n = v
    rw [byteAt_cons_zero, toNat_toUInt8_mod, le_cons_succ]
    have hv : v / 256 < 256 ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      rw [Nat.pow_succ] at h
      exact h
    rw [le_leBytes Y n (v / 256) hv, Nat.mod_add_div]

end Rfc8878Zstd
