/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC3986Uri.Bytes
import FormalizedPapers.ComputerScience.IETF.RFC9309Robots.Octets
import CSLibExt.Encoding.PercentEncoding

/-!
# Percent-encoding (RFC 3986 §2.1, §2.4, §6.2.2.1, §6.2.2.2)

`pct-encoded = "%" HEXDIG HEXDIG`. §2.1: producers and normalizers SHOULD use
uppercase hex digits. §2.4: the `%` octet itself must be encoded to be used as
data. §6.2.2.1: the hex digits of a triplet are case-insensitive and normalize
to uppercase. §6.2.2.2: triplets of unreserved octets normalize to the octet.
-/

namespace Rfc3986Uri.Pct

/-- Well-formed percent-encoding: every `%` begins a triplet. -/
def WellFormed (s : Bytes) : Prop := (Cslib.Encoding.PercentEncoding.decode s).isSome = true

/-- §6.2.2.1 + §6.2.2.2 normalization: decode triplets of unreserved octets,
uppercase every other triplet, leave all other octets unchanged. -/
def normalize : Bytes → Bytes
  | [] => []
  | 37 :: h :: l :: rest =>
    match Cslib.Encoding.PercentEncoding.hexVal h, Cslib.Encoding.PercentEncoding.hexVal l with
    | some x, some y =>
      let v := x * 16 + y
      (if isUnreserved v then [v] else Cslib.Encoding.PercentEncoding.triplet v) ++ normalize rest
    | _, _ => 37 :: normalize (h :: l :: rest)
  | b :: rest => b :: normalize rest

/-! ## Facts about nibbles, proved over all 256 octets -/

/-- `hexVal` agrees with the RFC 9309 development's `Robots.hexValue`. -/
theorem hexVal_map_toNat (c : UInt8) : (Cslib.Encoding.PercentEncoding.hexVal c).map UInt8.toNat = Robots.hexValue c := by
  revert c; apply forall_uint8; decide +kernel

/-- `isUnreserved` is the RFC 9309 development's `Robots.isUnreserved`. -/
theorem isUnreserved_eq_robots (c : UInt8) : isUnreserved c = Robots.isUnreserved c := by
  revert c; apply forall_uint8; decide +kernel

theorem nibbles_recombine (b : UInt8) : (b >>> 4) * 16 + (b &&& 15) = b := by
  revert b; apply forall_uint8; decide +kernel

/-- §2.5: every octet outside `unreserved` percent-encoded. The input is the
already-encoded octets; converting text to UTF-8 first is the caller's step. -/
def encodeText (s : Bytes) : Bytes := Cslib.Encoding.PercentEncoding.encode isUnreserved s

theorem decode_encodeText (s : Bytes) : Cslib.Encoding.PercentEncoding.decode (encodeText s) = some s :=
  Cslib.Encoding.PercentEncoding.decode_encode _ (by decide) s

/-- ASCII letters lowercased outside percent triplets, whose hex digits are kept. -/
def lowerOutsideTriplets : Bytes → Bytes
  | 37 :: h :: l :: rest => 37 :: h :: l :: lowerOutsideTriplets rest
  | c :: rest => toLowerAscii c :: lowerOutsideTriplets rest
  | [] => []

/-- §6.2.2.1-§6.2.2.2 for a host (§3.2.2: case-insensitive): unreserved triplets
decoded, the other triplets' hex uppercased, letters lowercased. -/
def normalizeHost (h : Bytes) : Bytes := lowerOutsideTriplets (normalize h)

end Rfc3986Uri.Pct
