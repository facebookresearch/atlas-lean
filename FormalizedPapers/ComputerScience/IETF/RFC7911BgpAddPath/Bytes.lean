/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC4271Bgp.Bytes

/-!
# Octets, big-endian fields, IP prefixes and NLRI entries

BGP messages are octet strings (RFC 4271 §4). Multi-octet integers are unsigned and
big-endian. Prefixes are encoded as in RFC 4271 §4.3; `enc24`, `be24` and `Route` serve the
labeled and ADD-PATH encodings. The 16- and 32-bit codecs and the prefixes are the RFC 4271
development's.
-/

namespace Bgp2

/-! The octet codecs `enc16`, `enc32`, `be16`, `be32` and the prefix vocabulary (`Prefix`, `prefixOf`,
`prefixOctets`, `maskBits`) are the RFC 4271 development's (`Bgp`), re-exported here; this module
adds the 24-bit codec, canonical prefixes and routes. -/

export Bgp (Bytes enc16 enc32 be16 be32 be32_enc maskByte maskBits Prefix prefixOf prefixOctets)

/-- Three octets, big-endian; the value is taken mod 2^24 (an MPLS label field). -/
def enc24 (n : Nat) : Bytes := [UInt8.ofNat (n / 65536), UInt8.ofNat (n / 256), UInt8.ofNat n]

/-- Value of three big-endian octets. -/
def be24 (a b c : UInt8) : Nat := a.toNat * 65536 + b.toNat * 256 + c.toNat

theorem be24_enc {n : Nat} (h : n < 16777216) :
    be24 (UInt8.ofNat (n / 65536)) (UInt8.ofNat (n / 256)) (UInt8.ofNat n) = n := by
  simp [be24]; omega

/-- A prefix in the form `prefixOf` produces. -/
structure _root_.Bgp.Prefix.Canonical (width : Nat) (p : Prefix) : Prop where
  len_le : p.len ≤ 8 * width
  length : p.addr.length = width
  tail_zero : p.addr.drop (prefixOctets p.len) = List.replicate (width - prefixOctets p.len) 0
  masked : maskBits p.len p.addr = p.addr

theorem prefixOf_canonical {width : Nat} {p : Prefix} (hp : p.Canonical width) :
    prefixOf width p.len (p.addr.take (prefixOctets p.len)) = p := by
  obtain ⟨len, addr⟩ := p
  have hk : prefixOctets len ≤ width := by
    have := hp.len_le; simp only [prefixOctets] at *; omega
  have ht : (addr.take (prefixOctets len)).length = prefixOctets len := by
    simp [List.length_take, hp.length]; omega
  simp only [prefixOf, ht, Bgp.Prefix.mk.injEq, true_and]
  rw [← hp.tail_zero, List.take_append_drop, hp.masked]

theorem prefixOctets_le {width : Nat} {p : Prefix} (hp : p.Canonical width) :
    prefixOctets p.len ≤ p.addr.length := by
  have := hp.len_le; rw [hp.length]; simp only [prefixOctets]; omega

/-- One NLRI entry: the Path Identifier when ADD-PATH is in use (RFC 7911 §3), the MPLS
label values bound to the prefix (RFC 8277; empty for unlabeled NLRI and for
withdrawals), and the prefix. -/
structure Route where
  /-- The Path Identifier, when ADD-PATH is in use. -/
  pathId : Option Nat
  /-- The MPLS label values. -/
  labels : List Nat
  /-- The prefix. -/
  pfx : Prefix
  deriving DecidableEq, Repr

end Bgp2
