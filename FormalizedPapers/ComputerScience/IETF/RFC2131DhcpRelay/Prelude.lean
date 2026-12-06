/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Shared octet helpers

Octet strings are `List UInt8`; lengths and indices are `Nat`.
-/

namespace DhcpRelay

/-- An octet string. -/
abbrev Bytes := List UInt8

/-- `n` octets of `bs` starting at offset `a` (fewer if `bs` is shorter). -/
def slice (bs : Bytes) (a n : Nat) : Bytes := (bs.drop a).take n

/-- The unsigned value of two octets in network byte order. -/
def be16 (hi lo : UInt8) : Nat := hi.toNat * 256 + lo.toNat

/-- The all-zero IPv4 address `0.0.0.0`. -/
def zero4 : Bytes := [0, 0, 0, 0]

/-- The limited broadcast address `255.255.255.255`. -/
def bcast4 : Bytes := [255, 255, 255, 255]

/-- The Ethernet broadcast address. -/
def bcastMac : Bytes := [255, 255, 255, 255, 255, 255]

/-- Split off exactly `n` octets in one pass, consuming the input: `some (front, back)` when
the list holds at least `n` octets. Tail-recursive; `acc` holds the front reversed. -/
def splitExact : Nat → Bytes → Bytes → Option (Bytes × Bytes)
  | 0, acc, l => some (acc.reverse, l)
  | _ + 1, _, [] => none
  | n + 1, acc, b :: l => splitExact n (b :: acc) l

/-- `splitExact` splits off exactly the first `n` octets. -/
theorem splitExact_eq (n : Nat) (acc l : Bytes) :
    splitExact n acc l =
      if n ≤ l.length then some (acc.reverse ++ l.take n, l.drop n) else none := by
  induction n generalizing acc l with
  | zero => simp [splitExact]
  | succ n ih =>
    cases l with
    | nil => simp [splitExact]
    | cons b l => simp [splitExact, ih]

theorem slice_length (bs : Bytes) (a n : Nat) :
    (slice bs a n).length = min n (bs.length - a) := by
  simp [slice, List.length_take, List.length_drop]

theorem be16_lt (hi lo : UInt8) : be16 hi lo < 65536 := by
  have h1 := hi.toNat_lt
  have h2 := lo.toNat_lt
  simp only [be16]
  omega

end DhcpRelay
