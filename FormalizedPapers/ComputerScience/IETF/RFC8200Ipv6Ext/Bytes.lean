/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Octet buffers and fixed-width reads.

A `Buf` is the octets of one packet.  Every read is total: it returns `none`
when the octet is not present.
-/

namespace Ipv6Ext

/-- The octets of one packet, starting at the first octet the walk sees. -/
abbrev Buf := List UInt8

/-- Equality on octets without `BEq`: the core `BEq UInt8` instance is routed
through `Classical.choice`, which this development avoids. -/
@[inline] def u8eq (a b : UInt8) : Bool := decide (a = b)

theorem u8eq_eq_true {a b : UInt8} : u8eq a b = true ↔ a = b := by
  simp [u8eq]

theorem u8eq_self (a : UInt8) : u8eq a a = true := by simp [u8eq]

/-- Membership in a literal set of protocol numbers, `BEq`-free. -/
@[inline] def u8mem (a : UInt8) (l : List UInt8) : Bool := l.any (u8eq a)

/-- The octet at `i`, or `none` past the end. -/
@[inline] def byteAt (b : Buf) (i : Nat) : Option UInt8 := b[i]?

/-- The first two octets, or `none` when fewer are present. -/
@[inline] def read2 : Buf → Option (UInt8 × UInt8)
  | a :: b :: _ => some (a, b)
  | _ => none

/-- The first four octets, or `none` when fewer are present. -/
@[inline] def read4 : Buf → Option (UInt8 × UInt8 × UInt8 × UInt8)
  | a :: b :: c :: d :: _ => some (a, b, c, d)
  | _ => none

theorem read2_cons (a b : UInt8) (r : Buf) : read2 (a :: b :: r) = some (a, b) := rfl

theorem read4_cons (a b c d : UInt8) (r : Buf) :
    read4 (a :: b :: c :: d :: r) = some (a, b, c, d) := rfl

/-- The buffer after its first `n` octets, or `none` when fewer than `n` are present.

It visits those `n` cells and no others; comparing `b.length` with `n` and then dropping would
walk the whole buffer instead. -/
def dropExact : Nat → Buf → Option Buf
  | 0, b => some b
  | _ + 1, [] => none
  | n + 1, _ :: b => dropExact n b

theorem dropExact_eq (n : Nat) (b : Buf) :
    dropExact n b = if n ≤ b.length then some (b.drop n) else none := by
  induction n generalizing b with
  | zero => simp [dropExact]
  | succ n ih =>
    cases b with
    | nil => simp [dropExact]
    | cons a b => simp [dropExact, ih]

theorem dropExact_append (l r : Buf) : dropExact l.length (l ++ r) = some r := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih

/-- Big-endian pair, as every length and offset field in RFC 8200 is encoded. -/
@[inline] def be16 (hi lo : UInt8) : Nat := hi.toNat * 256 + lo.toNat

theorem be16_lt (hi lo : UInt8) : be16 hi lo < 65536 := by
  have h1 : hi.toNat < 256 := hi.toNat_lt_size
  have h2 : lo.toNat < 256 := lo.toNat_lt_size
  simp only [be16]
  omega

end Ipv6Ext
