/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Octets, big-endian fields and IP prefixes

BGP messages are octet strings (RFC 4271 §4). Multi-octet integers are unsigned
and big-endian.
-/

namespace Bgp

/-- A BGP octet string. -/
abbrev Bytes := List UInt8

/-- Two octets, big-endian; the value is taken mod 2^16. -/
def enc16 (n : Nat) : Bytes := [UInt8.ofNat (n / 256), UInt8.ofNat n]

/-- Four octets, big-endian; the value is taken mod 2^32. -/
def enc32 (n : Nat) : Bytes :=
  [UInt8.ofNat (n / 16777216), UInt8.ofNat (n / 65536), UInt8.ofNat (n / 256), UInt8.ofNat n]

/-- Value of two big-endian octets. -/
def be16 (a b : UInt8) : Nat := a.toNat * 256 + b.toNat

/-- Value of four big-endian octets. -/
def be32 (a b c d : UInt8) : Nat := be16 a b * 65536 + be16 c d

theorem be16_lt (a b : UInt8) : be16 a b < 65536 := by
  have := a.toNat_lt; have := b.toNat_lt; simp only [be16]; omega

theorem be16_enc {n : Nat} (h : n < 65536) :
    be16 (UInt8.ofNat (n / 256)) (UInt8.ofNat n) = n := by
  simp [be16]; omega

theorem be32_enc {n : Nat} (h : n < 4294967296) :
    be32 (UInt8.ofNat (n / 16777216)) (UInt8.ofNat (n / 65536))
      (UInt8.ofNat (n / 256)) (UInt8.ofNat n) = n := by
  simp [be32, be16]; omega

/-- Keep the high `keep` bits of an octet (`keep ≤ 8`). -/
def maskByte (keep : Nat) (b : UInt8) : UInt8 :=
  if keep = 0 then 0 else if 8 ≤ keep then b else b &&& ((0xff : UInt8) <<< UInt8.ofNat (8 - keep))

/-- Keep the first `bits` bits and clear the rest. -/
def maskBits (bits : Nat) : Bytes → Bytes
  | [] => []
  | b :: bs => maskByte (min bits 8) b :: maskBits (bits - 8) bs

/-- An IP prefix: its length and the full-width address with every bit past `len`
cleared. -/
structure Prefix where
  /-- The prefix length in bits. -/
  len : Nat
  /-- The address octets, at the full width of the address family. -/
  addr : Bytes
  deriving DecidableEq, Repr

/-- The prefix denoted by NLRI length `bits` and prefix octets `field`, at an address
width of `width` octets (4 for IPv4, 16 for IPv6). RFC 4271 §4.3: "the value of
trailing bits is irrelevant", so they are cleared. -/
def prefixOf (width bits : Nat) (field : Bytes) : Prefix :=
  ⟨bits, maskBits bits (field ++ List.replicate (width - field.length) 0)⟩

/-- Octets of the NLRI prefix field for a prefix length (§4.3: minimum number of octets). -/
def prefixOctets (bits : Nat) : Nat := (bits + 7) / 8

end Bgp
