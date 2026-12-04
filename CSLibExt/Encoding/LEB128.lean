/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Init

/-!
# Unsigned LEB128

Unsigned LEB128 stores a natural number in seven-bit groups, least significant first.
Each byte has its high bit set exactly when another group follows. The encoder uses
the shortest representation. The decoder returns the value and consumed byte count
at the first byte with a clear high bit, and accepts overlong representations.

The codec and laws are adapted from the Lean formalization of the Apache Thrift compact
protocol. The byte format is described in its
["Varint encoding" section](https://github.com/apache/thrift/blob/fd8763dd95b58bc6b789e947f2c7282f285d6cdd/doc/specs/thrift-compact-protocol.md#varint-encoding)
and in the DWARF Version 5 Standard, §7.6.
-/

@[expose] public section

namespace Cslib.Encoding.LEB128

/-- Reads one ULEB128 integer from the front of a byte list, within a byte limit.
Returns the exact value and the consumed byte count. Returns `none` if no byte with
its high bit clear is reached within both the input and the limit. Overlong encodings
are accepted. -/
def readUleb : Nat → List UInt8 → Option (Nat × Nat)
  | 0, _ => none
  | _ + 1, [] => none
  | k + 1, b :: rest =>
    if b.toNat < 128 then some (b.toNat, 1)
    else match readUleb k rest with
      | some (v, n) => some (b.toNat % 128 + 128 * v, n + 1)
      | none => none

/-- Reads one ULEB128 integer using the length of the input as the byte limit. -/
def readUlebAll (bytes : List UInt8) : Option (Nat × Nat) :=
  readUleb bytes.length bytes

-- Export this body for kernel reduction of `encode` while keeping its name private.
set_option backward.privateInPublic true in
/-- `encode` with a recursion budget; any budget of at least `n` gives the same list. -/
private def encodeAux : Nat → Nat → List UInt8
  | 0, n => [UInt8.ofNat n]
  | f + 1, n =>
    if n < 128 then [UInt8.ofNat n]
    else UInt8.ofNat (n % 128 + 128) :: encodeAux f (n / 128)

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- Encodes `n` using the shortest ULEB128 byte sequence. -/
def encode (n : Nat) : List UInt8 := encodeAux n n

/-- The byte budget for a positive bit width `w`, given by `⌈w / 7⌉`.
At width zero this is zero. -/
def maxBytesForWidth (w : Nat) : Nat := (w + 6) / 7

/-! ## Properties -/

/-- A zero byte limit always prevents a read. -/
theorem readUleb_zero (bytes : List UInt8) : readUleb 0 bytes = none := by
  cases bytes <;> rfl

/-- A byte with its high bit clear ends the read. Otherwise it contributes the low seven bits. -/
theorem readUleb_cons (k : Nat) (b : UInt8) (rest : List UInt8) :
    readUleb (k + 1) (b :: rest) =
      if b.toNat < 128 then some (b.toNat, 1)
      else (readUleb k rest).map fun p => (b.toNat % 128 + 128 * p.1, p.2 + 1) := by
  simp only [readUleb]
  split
  · rfl
  · cases readUleb k rest <;> rfl

/-- A successful read occupies between 1 and `limit` bytes of the input, and its value
fits in that many 7-bit groups. -/
theorem readUleb_bounds {k : Nat} {bytes : List UInt8} {v n : Nat}
    (h : readUleb k bytes = some (v, n)) :
    0 < n ∧ n ≤ k ∧ n ≤ bytes.length ∧ v < 128 ^ n := by
  induction k generalizing bytes v n with
  | zero => rw [readUleb_zero] at h; cases h
  | succ k ih =>
    cases bytes with
    | nil => cases h
    | cons b rest =>
      rw [readUleb_cons] at h
      split at h
      · cases h
        refine ⟨by decide, by omega, by simp, by simpa⟩
      · cases hr : readUleb k rest with
        | none => rw [hr] at h; cases h
        | some p =>
          rw [hr] at h
          cases h
          have ⟨h1, h2, h3, h4⟩ := ih hr
          refine ⟨by omega, by omega, by simp; omega, ?_⟩
          rw [Nat.pow_succ']
          have hb : b.toNat % 128 < 128 := Nat.mod_lt _ (by decide)
          have : 128 * p.1 + 128 ≤ 128 * 128 ^ p.2 := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h4
          omega

/-- Bytes after the integer do not change the result. -/
theorem readUleb_append {k : Nat} {bytes : List UInt8} {r : Nat × Nat}
    (h : readUleb k bytes = some r) (tail : List UInt8) :
    readUleb k (bytes ++ tail) = some r := by
  induction k generalizing bytes r with
  | zero => rw [readUleb_zero] at h; cases h
  | succ k ih =>
    cases bytes with
    | nil => cases h
    | cons b rest =>
      rw [readUleb_cons] at h
      rw [List.cons_append, readUleb_cons]
      split
      · rw [ite_eq_left (by assumption)] at h; exact h
      · rw [ite_eq_right (by assumption)] at h
        cases hr : readUleb k rest with
        | none => rw [hr] at h; cases h
        | some p => rw [hr] at h; rw [ih hr]; exact h

/-- When the input holds at least `limit` bytes, bytes past them never matter. -/
theorem readUleb_append_of_limit_le_length {k : Nat} {bytes : List UInt8} (hk : k ≤ bytes.length)
    (tail : List UInt8) : readUleb k (bytes ++ tail) = readUleb k bytes := by
  induction k generalizing bytes with
  | zero => rw [readUleb_zero, readUleb_zero]
  | succ k ih =>
    cases bytes with
    | nil => simp at hk
    | cons b rest =>
      rw [List.cons_append, readUleb_cons, readUleb_cons,
        ih (by simp at hk; omega)]

/-- A larger limit accepts everything a smaller one does. -/
theorem readUleb_mono {k k' : Nat} {bytes : List UInt8} {r : Nat × Nat}
    (h : readUleb k bytes = some r) (hk : k ≤ k') : readUleb k' bytes = some r := by
  induction k generalizing k' bytes r with
  | zero => rw [readUleb_zero] at h; cases h
  | succ k ih =>
    obtain ⟨k', rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by omega⟩
    cases bytes with
    | nil => cases h
    | cons b rest =>
      rw [readUleb_cons] at h ⊢
      split
      · rw [ite_eq_left (by assumption)] at h; exact h
      · rw [ite_eq_right (by assumption)] at h
        cases hr : readUleb k rest with
        | none => rw [hr] at h; cases h
        | some p => rw [hr] at h; rw [ih hr (by omega)]; exact h

/-- Reading with the input length as the limit preserves any successful read. -/
theorem readUlebAll_of_readUleb_eq_some {bytes : List UInt8} {r : Nat × Nat} {k : Nat}
    (h : readUleb k bytes = some r) : readUlebAll bytes = some r := by
  unfold readUlebAll
  induction k generalizing bytes r with
  | zero => rw [readUleb_zero] at h; cases h
  | succ k ih =>
    cases bytes with
    | nil => cases h
    | cons b rest =>
      rw [readUleb_cons] at h
      rw [List.length_cons, readUleb_cons]
      split
      · rw [ite_eq_left (by assumption)] at h; exact h
      · rw [ite_eq_right (by assumption)] at h
        cases hr : readUleb k rest with
        | none => rw [hr] at h; cases h
        | some p => rw [hr] at h; rw [ih hr]; exact h

private theorem encodeAux_eq : ∀ (f f' n : Nat), n ≤ f → n ≤ f' → encodeAux f n = encodeAux f' n := by
  intro f
  induction f with
  | zero =>
    intro f' n hn _
    have : n = 0 := by omega
    subst this
    cases f' <;> rfl
  | succ f ih =>
    intro f' n hn hn'
    cases f' with
    | zero => have : n = 0 := by omega
              subst this; rfl
    | succ f' =>
      simp only [encodeAux]
      split
      · rfl
      · rw [ih f' (n / 128) (by omega) (by omega)]

/-- The defining equation of `encode`: below 128 it is the single byte; otherwise it is the low seven bits with the continuation bit, followed by the encoding of `n / 128`. -/
theorem encode_eq (n : Nat) :
    encode n = if n < 128 then [UInt8.ofNat n]
      else UInt8.ofNat (n % 128 + 128) :: encode (n / 128) := by
  unfold encode
  cases n with
  | zero => rfl
  | succ m =>
    simp only [encodeAux]
    split
    · rfl
    · rw [encodeAux_eq m ((m + 1) / 128) ((m + 1) / 128) (by omega) (by omega)]

/-- The encoding contains at least one byte, including for zero. -/
theorem length_encode_pos (n : Nat) : 0 < (encode n).length := by
  rw [encode_eq]; split <;> simp

/-- The encoding of a value below `128 ^ j` takes at most `j` bytes (`j ≥ 1`). -/
theorem length_encode_le {n j : Nat} (hj : 0 < j) (h : n < 128 ^ j) :
    (encode n).length ≤ j := by
  induction n using Nat.strongRecOn generalizing j with
  | ind n ih =>
    rw [encode_eq]
    split
    · simp; omega
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hi : 0 < i := by
        apply Nat.pos_of_ne_zero; intro hi; subst hi; simp at h; omega
      have hdiv : n / 128 < 128 ^ i := by
        rw [Nat.pow_succ] at h
        exact (Nat.div_lt_iff_lt_mul (by decide)).2 h
      simp only [List.length_cons]
      have := ih (n / 128) (by omega) hi hdiv
      omega

/-- Reading the encoding of `n` with a budget `k` satisfying `(encode n).length ≤ k` returns `n` and the encoding's length, whatever follows. -/
theorem readUleb_encode (n : Nat) {k : Nat} (hk : (encode n).length ≤ k) (tail : List UInt8) :
    readUleb k (encode n ++ tail) = some (n, (encode n).length) := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := length_encode_pos n; omega⟩
    rw [encode_eq] at hk ⊢
    split
    · next hn =>
      rw [List.singleton_append, readUleb_cons]
      have hb : (UInt8.ofNat n).toNat = n := by simp only [UInt8.toNat_ofNat']; omega
      rw [ite_eq_left (by rw [hb]; exact hn), hb]; rfl
    · next hn =>
      rw [ite_eq_right hn] at hk
      simp only [List.length_cons] at hk
      rw [List.cons_append, readUleb_cons]
      have hb : (UInt8.ofNat (n % 128 + 128)).toNat = n % 128 + 128 := by
        simp only [UInt8.toNat_ofNat']; omega
      rw [hb, ite_eq_right (by omega), ih (n / 128) (by omega) (by omega)]
      simp only [Option.map_some, List.length_cons]
      congr 2
      omega

/-- `2 ^ w ≤ 128 ^ maxBytesForWidth w`: `maxBytesForWidth w` groups hold every `w`-bit value. -/
theorem two_pow_le_pow_maxBytesForWidth (w : Nat) : 2 ^ w ≤ 128 ^ maxBytesForWidth w := by
  have : (128 : Nat) = 2 ^ 7 := rfl
  rw [this, ← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold maxBytesForWidth; omega)

/-- For a positive bit width `w` and `n < 2 ^ w`, the width-based limit suffices to read the encoding of `n`. -/
theorem readUleb_encode_width {w n : Nat} (hw : 0 < w) (h : n < 2 ^ w) (tail : List UInt8) :
    readUleb (maxBytesForWidth w) (encode n ++ tail) = some (n, (encode n).length) :=
  readUleb_encode n (length_encode_le (by unfold maxBytesForWidth; omega)
    (Nat.lt_of_lt_of_le h (two_pow_le_pow_maxBytesForWidth w))) tail

end Cslib.Encoding.LEB128
