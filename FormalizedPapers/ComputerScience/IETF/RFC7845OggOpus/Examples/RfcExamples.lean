/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC7845OggOpus.Spec.Crc
import FormalizedPapers.ComputerScience.IETF.RFC7845OggOpus.Spec.Page
import FormalizedPapers.ComputerScience.IETF.RFC7845OggOpus.Spec.Packet
import FormalizedPapers.ComputerScience.IETF.RFC7845OggOpus.Spec.Head
import FormalizedPapers.ComputerScience.IETF.RFC7845OggOpus.Spec.Tags

/-!
# Examples from the RFC text, checked against the spec

Vectors built from the field layouts of RFC 3533 §6, RFC 6716 §3 and RFC 7845 §5. The
CRC values were cross-checked with an independent bitwise implementation of the §6
parameters.
-/

namespace OggOpus.RfcExamples

/-- Check value of the RFC 3533 §6 CRC (polynomial 0x04c11db7, initial value 0,
unreflected, no final XOR) over the ASCII digits 1–9. -/
example : crcSpec [0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39] = 0x89A1897F#32 := by
  decide +kernel

/-- A mono OpusHead (RFC 7845 §5.1): version 1, one channel, pre-skip 312, 48 kHz,
gain 0, family 0. -/
def monoHead : List UInt8 := opusHeadMagic ++ [1, 1, 0x38, 0x01, 0x80, 0xBB, 0, 0, 0, 0, 0]

/-- A first page (RFC 3533 §6): BOS, granule 0, serial 0x1234, sequence 0, CRC
0x7187B590, one 19-octet lacing value carrying `monoHead`. -/
def firstPage : List UInt8 :=
  capturePattern ++ [0, 0x02] ++ List.replicate 8 0 ++ [0x34, 0x12, 0, 0] ++ [0, 0, 0, 0] ++
    [0x90, 0xB5, 0x87, 0x71] ++ [1, 19] ++ monoHead

example : (parsePage firstPage).map (·.1.segments) = some [monoHead] := by decide +kernel
example : (parsePage firstPage).map (·.1.serial) = some 0x1234 := by decide +kernel
/-- One flipped payload bit fails the checksum. -/
example : parsePage (firstPage.set 30 0x51) = none := by decide +kernel
/-- Version 1 of the stream structure is not defined (§6: version 0). -/
example : parsePage (firstPage.set 4 1) = none := by decide +kernel

/-- RFC 3533 §5 lacing: each segment shorter than 255 octets ends a packet, and an empty
segment on its own is a zero-length packet. -/
example : packetsFrom [] [[1, 2], [], [3]] = ([[1, 2], [], [3]], []) := by decide
/-- A 255-octet segment continues the packet, and the next shorter segment ends it. -/
example : packetsFrom [] [List.replicate 255 7, [1]] = ([List.replicate 255 7 ++ [1]], []) := by
  decide +kernel

/-- RFC 6716 §3.1 Table 2: frame sizes of the 32 configurations in 48 kHz samples. -/
example : (List.range 32).map frameSamples =
    [480, 960, 1920, 2880, 480, 960, 1920, 2880, 480, 960, 1920, 2880, 480, 960, 480, 960,
     120, 240, 480, 960, 120, 240, 480, 960, 120, 240, 480, 960, 120, 240, 480, 960] := by
  decide

/-! RFC 6716 §3.2: one example per frame-count code; TOC 0x08 is SILK NB 20 ms. -/

example : (parseRegular [0x08, 1, 2, 3]).map (·.frames) = some [3] := by decide
example : (parseRegular [0x09, 1, 2, 3, 4]).map (·.frames) = some [2, 2] := by decide
example : (parseRegular [0x0A, 1, 7, 8, 9]).map (·.frames) = some [1, 2] := by decide
/-- Code 3, VBR, 3 frames, one padding octet. -/
example : (parseRegular [0x0B, 0xC3, 1, 1, 2, 7, 8, 8, 9, 9, 9, 0]).map (·.frames) =
    some [1, 2, 3] := by decide

/-! RFC 6716 §3.4: one violation of each rule [R1]–[R7]. -/

/-- [R1] at least one octet. -/
example : parseRegular [] = none := by decide
/-- [R2] a code-0 frame of 1276 octets. -/
example : parseRegular (0x08 :: List.replicate 1276 0) = none := by decide +kernel
/-- [R3] code 1 with an odd payload. -/
example : parseRegular [0x09, 1, 2, 3] = none := by decide
/-- [R4] code 2 whose first frame is longer than the payload. -/
example : parseRegular [0x0A, 5, 1, 2] = none := by decide
/-- [R5] code 3 with zero frames, and 7 × 20 ms = 140 ms > 120 ms. -/
example : parseRegular [0x0B, 0x00] = none := by decide
example : parseRegular [0x0B, 0x07, 1, 2, 3, 4, 5, 6, 7] = none := by decide
/-- [R6] CBR code 3 whose payload does not split evenly. -/
example : parseRegular [0x0B, 0x02, 1, 2, 3] = none := by decide
/-- [R7] VBR code 3 whose declared lengths exceed the payload. -/
example : parseRegular [0x0B, 0x82, 3, 1, 2] = none := by decide

/-- RFC 7845 §3: two streams, the first self-delimited. Both carry one 20 ms frame, and
the packet lasts 960 samples. -/
example : audioPacketSamples .acceptAny 2 [0x08, 2, 1, 2, 0x08, 3, 4] = some 960 := by decide
/-- Streams of different durations are rejected. -/
example : audioPacketSamples .acceptAny 2 [0x08, 2, 1, 2, 0x09, 3, 4] = none := by decide

/-! RFC 7845 §5.1 identification headers. -/

example : (parseIdHeader monoHead).map (·.streams) = some 1 := by decide +kernel
example : (parseIdHeader monoHead).map (·.preSkip) = some 312 := by decide +kernel
/-- C = 0 is invalid. -/
example : parseIdHeader (monoHead.set 9 0) = none := by decide +kernel
/-- Family 0 allows at most two channels. -/
example : parseIdHeader (monoHead.set 9 3) = none := by decide +kernel
/-- Version 16 is incompatible. -/
example : parseIdHeader (monoHead.set 8 16) = none := by decide +kernel
/-- 5.1 surround (§5.1.1.2): family 1, N = 4, M = 2, mapping 0 4 1 2 3 5. -/
def surroundHead : List UInt8 :=
  opusHeadMagic ++ [1, 6, 0x38, 0x01, 0x80, 0xBB, 0, 0, 0, 0, 1, 4, 2, 0, 4, 1, 2, 3, 5]
example : (parseIdHeader surroundHead).map (fun h => (h.streams, h.coupled, h.mapping)) =
    some (4, 2, [0, 4, 1, 2, 3, 5]) := by decide +kernel
/-- A mapping index of N + M = 6 is out of range. -/
example : parseIdHeader (surroundHead.set 26 6) = none := by decide +kernel
/-- Index 255 marks a silent channel. -/
example : (parseIdHeader (surroundHead.set 26 255)).isSome = true := by decide +kernel
/-- Data after the table: rejected for version 1, accepted for version 2 (§5.1). -/
example : parseIdHeader (surroundHead ++ [0]) = none := by decide +kernel
example : (parseIdHeader ((surroundHead ++ [0]).set 8 2)).isSome = true := by decide +kernel
/-- RFC 8486 §3.3: family 2 allows 4 = (1 + 1)² channels but not 5. -/
example : (parseIdHeader
    (opusHeadMagic ++ [1, 4, 0x38, 0x01, 0x80, 0xBB, 0, 0, 0, 0, 2, 4, 0, 0, 1, 2, 3])).isSome =
    true := by decide +kernel
example : parseIdHeader
    (opusHeadMagic ++ [1, 5, 0x38, 0x01, 0x80, 0xBB, 0, 0, 0, 0, 2, 5, 0, 0, 1, 2, 3, 4]) =
    none := by decide +kernel

/-! RFC 7845 §5.2 comment headers. -/

/-- Vendor "ab", comments "c" and "def", one octet of padding after the list. -/
def tags : List UInt8 :=
  opusTagsMagic ++ [2, 0, 0, 0, 0x61, 0x62] ++ [2, 0, 0, 0] ++ [1, 0, 0, 0, 0x63] ++
    [3, 0, 0, 0, 0x64, 0x65, 0x66] ++ [0]
example : parseCommentHeader tags = some (2, [1, 3], [0]) := by decide +kernel
/-- A comment count that claims more comments than the packet holds. -/
example : parseCommentHeader ((tags.take 18).set 14 3) = none := by decide +kernel
/-- A vendor length longer than the rest of the packet. -/
example : parseCommentHeader (tags.set 8 200) = none := by decide +kernel

end OggOpus.RfcExamples
