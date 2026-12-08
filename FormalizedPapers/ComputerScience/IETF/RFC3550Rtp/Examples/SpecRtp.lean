/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC3550Rtp.Spec.Rtp
import FormalizedPapers.ComputerScience.IETF.RFC3550Rtp.Spec.HeaderExt

/-!
# Specification examples and boundaries: RTP data packets

RFC 3550 §5.1 and §5.3.1 boundary cases and the RFC 8285 §4.2 and §4.3 figure examples.
-/

namespace RtpTest.SpecRtp

attribute [local instance] Rtp.decEqExcept

open Rtp Rtp.Spec

/-! RFC 3550 §5.1, §5.3.1 -/

/-- V=2, PT 96, sequence 0x1234, timestamp 1, SSRC 0xDEADBEEF, 4-octet payload. -/
def plain : List UInt8 := [0x80, 0x60, 0x12, 0x34, 0, 0, 0, 1, 0xDE, 0xAD, 0xBE, 0xEF, 1, 2, 3, 4]

example : parse plain = .ok ⟨12, none, 12, 4, 0⟩ := by decide
example : seqNum plain = 0x1234 ∧ timestamp plain = 1 ∧ ssrc plain = 0xDEADBEEF ∧
    payloadType plain = 96 ∧ marker plain = false := by decide
-- the fixed header alone is a valid packet with an empty payload
example : parse (plain.take 12) = .ok ⟨12, none, 12, 0, 0⟩ := by decide
example : parse (plain.take 11) = .error .short := by decide
-- version 1
example : parse (0x40 :: plain.drop 1) = .error .version := by decide
-- CC = 2 needs 20 octets
example : parse (0x82 :: plain.drop 1) = .error .csrc := by decide
example : parse (0x82 :: (plain.drop 1 ++ [5, 6, 7, 8])) = .ok ⟨20, none, 20, 0, 0⟩ := by decide
-- X with a zero-length extension (§5.3.1: zero is a valid length)
example : parse (0x90 :: (plain.take 12).drop 1 ++ [0xBE, 0xDE, 0, 0, 9]) =
    .ok ⟨12, some (0xBEDE, 16, 0), 16, 1, 0⟩ := by decide
-- X with a one-word extension and no room for it
example : parse (0x90 :: (plain.take 12).drop 1 ++ [0xBE, 0xDE, 0, 1, 9]) = .error .extData := by decide
example : parse (0x90 :: (plain.take 12).drop 1 ++ [0xBE, 0xDE]) = .error .extHeader := by decide
-- P with 4 padding octets
example : parse (0xA0 :: (plain.take 12).drop 1 ++ [7, 7, 0, 0, 0, 4]) =
    .ok ⟨12, none, 12, 2, 4⟩ := by decide
-- padding-only packet: allowed by §5.1
example : parse (0xA0 :: (plain.take 12).drop 1 ++ [0, 0, 0, 4]) = .ok ⟨12, none, 12, 0, 4⟩ := by decide
-- count 0, and a count past the header
example : parse (0xA0 :: (plain.take 12).drop 1 ++ [7, 0]) = .error .padding := by decide
example : parse (0xA0 :: (plain.take 12).drop 1 ++ [7, 3]) = .error .padding := by decide

/-! RFC 8285 -/

/-- The §4.2 example's extension data: ID 1 (1 octet), ID 2 (2 octets), two padding octets,
ID 3 (4 octets). -/
def oneByteExample : List UInt8 := [0x10, 0xAA, 0x21, 0xBB, 0xCC, 0x00, 0x00, 0x33, 1, 2, 3, 4]

example : oneByte oneByteExample = some ([⟨1, [0xAA]⟩, ⟨2, [0xBB, 0xCC]⟩, ⟨3, [1, 2, 3, 4]⟩], false) := by
  decide
-- an element of 16 octets (len field 15)
example : (oneByte (0x1F :: List.replicate 16 7 ++ [0, 0, 0])).map (·.1.length) = some 1 := by decide
-- overrun
example : oneByte [0x12, 0xAA, 0xBB] = none := by decide
-- ID 15 terminates; earlier elements count
example : oneByte [0x10, 0xAA, 0xF3, 0xBB] = some ([⟨1, [0xAA]⟩], true) := by decide

/-- The §4.3 example's extension data: ID 1 (0 octets), ID 2 (1 octet), one padding octet,
ID 3 (4 octets). -/
def twoByteExample : List UInt8 := [0x01, 0x00, 0x02, 0x01, 0xBB, 0x00, 0x03, 0x04, 1, 2, 3, 4]

example : twoByte twoByteExample = some [⟨1, []⟩, ⟨2, [0xBB]⟩, ⟨3, [1, 2, 3, 4]⟩] := by decide
example : twoByte [0x05] = none := by decide
example : twoByte [0x05, 0x03, 1, 2] = none := by decide
example : isTwoByteProfile 0x1000 = true ∧ isTwoByteProfile 0x100F = true ∧
    isTwoByteProfile 0x1010 = false ∧ isTwoByteProfile oneByteProfile = false := by decide

end RtpTest.SpecRtp
