/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC7845OggOpus.Spec.Crc

/-!
# RFC 3533 §5–6: Ogg pages, segments and packets

The page header is 27 octets (capture pattern "OggS", stream structure version 0,
header type flags, 64-bit granule position, 32-bit serial number, 32-bit page sequence
number, 32-bit CRC, segment count) followed by the segment table; multi-octet fields are
least significant byte first. The body is the concatenation of the segments, whose sizes
are the lacing values. A lacing value below 255 ends a packet; 255 means the packet
continues (§5).
-/

namespace OggOpus

/-- Little-endian value of an octet string (RFC 3533 §6: "LSB first"). -/
def leNat : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leNat bs

/-- "OggS" (§6 field 1). -/
def capturePattern : List UInt8 := [0x4F, 0x67, 0x67, 0x53]

/-- The fields of one page, numbers as naturals. -/
structure PageView where
  /-- The header type octet (§6 field 3), not interpreted here. -/
  headerType : Nat
  /-- The granule position (§6 field 4). -/
  granule : Nat
  /-- The bitstream serial number (§6 field 5). -/
  serial : Nat
  /-- The page sequence number (§6 field 6). -/
  sequence : Nat
  /-- The CRC checksum field (§6 field 7). -/
  checksum : Nat
  /-- The segments, of the sizes the segment table gives. -/
  segments : List (List UInt8)
  deriving DecidableEq, Repr

/-- Split a body into segments of the given sizes (the sizes sum to the body length). -/
def splitSegments : List Nat → List UInt8 → List (List UInt8)
  | [], _ => []
  | n :: ns, body => body.take n :: splitSegments ns (body.drop n)

/-- RFC 3533 page CRC: the CRC of the page with octets 22..25 (the CRC field) zeroed. -/
def pageCrc (page : List UInt8) : BitVec 32 :=
  crcSpec (page.take 22 ++ [0, 0, 0, 0] ++ page.drop 26)

/-- One page at the start of `bs`, and the octets after it, or `none` when the octets do
not start with a complete version-0 page whose CRC matches. -/
def parsePage (bs : List UInt8) : Option (PageView × List UInt8) :=
  let hdr := bs.take 27
  let nseg := (hdr.getD 26 0).toNat
  let lacing := ((bs.drop 27).take nseg).map UInt8.toNat
  let bodyLen := lacing.sum
  let pageLen := 27 + nseg + bodyLen
  let page := bs.take pageLen
  if pageLen ≤ bs.length ∧ hdr.take 4 = capturePattern ∧ hdr.getD 4 0 = 0 ∧
      (pageCrc page).toNat = leNat ((hdr.drop 22).take 4) then
    some ({ headerType := (hdr.getD 5 0).toNat
            granule := leNat ((hdr.drop 6).take 8)
            serial := leNat ((hdr.drop 14).take 4)
            sequence := leNat ((hdr.drop 18).take 4)
            checksum := leNat ((hdr.drop 22).take 4)
            segments := splitSegments lacing ((bs.drop (27 + nseg)).take bodyLen) },
          bs.drop pageLen)
  else none

/-- Packet assembly (§5): segments accumulate into the open packet, and a segment shorter
than 255 octets completes it. Returns the completed packets and the open packet's octets.
A zero lacing value after a run of 255s ends a packet whose length is a multiple of 255;
on its own it is a zero-length ('nil') packet, which "is not an error". -/
def packetsFrom (open_ : List UInt8) : List (List UInt8) → List (List UInt8) × List UInt8
  | [] => ([], open_)
  | seg :: rest =>
    if seg.length < 255 then
      let r := packetsFrom [] rest
      ((open_ ++ seg) :: r.1, r.2)
    else packetsFrom (open_ ++ seg) rest

end OggOpus
