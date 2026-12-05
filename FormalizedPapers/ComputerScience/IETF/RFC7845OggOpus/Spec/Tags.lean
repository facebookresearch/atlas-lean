/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC7845OggOpus.Spec.Page

/-!
# RFC 7845 §5.2: the comment header ("OpusTags")

Magic "OpusTags", a 32-bit little-endian vendor string length and the vendor string, a
32-bit comment count, then for each comment a 32-bit length and the string. No length
may claim more octets than the rest of the packet holds, and the packet may carry
padding or other binary data after the comment list.

The strings are declared UTF-8 vectors, but the RFC states no rejection rule for other
octets; this spec treats them as opaque and checks only the length framing. The
optional size limits of §5.2 (120 MB packets, comments beyond 61,440 octets) are MAY
rules and are not modeled.
-/

namespace OggOpus

/-- "OpusTags". -/
def opusTagsMagic : List UInt8 := [0x4F, 0x70, 0x75, 0x73, 0x54, 0x61, 0x67, 0x73]

/-- A 32-bit little-endian field and the rest. -/
def le32 (bs : List UInt8) : Option (Nat × List UInt8) :=
  if bs.length < 4 then none else some (leNat (bs.take 4), bs.drop 4)

/-- `k` length-prefixed strings: their lengths and the octets after them. -/
def parseStrings : Nat → List UInt8 → Option (List Nat × List UInt8)
  | 0, rest => some ([], rest)
  | k + 1, rest =>
    match le32 rest with
    | none => none
    | some (len, r) =>
      if len ≤ r.length then (parseStrings k (r.drop len)).map fun (ls, t) => (len :: ls, t)
      else none

/-- The comment header: vendor length, comment lengths, trailing data. -/
def parseCommentHeader (pkt : List UInt8) : Option (Nat × List Nat × List UInt8) :=
  if pkt.take 8 ≠ opusTagsMagic then none
  else
    match le32 (pkt.drop 8) with
    | none => none
    | some (vendorLen, r) =>
      if r.length < vendorLen then none
      else
        match le32 (r.drop vendorLen) with
        | none => none
        | some (count, r2) => (parseStrings count r2).map fun (ls, t) => (vendorLen, ls, t)

end OggOpus
