/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Code
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Relation.Varint
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Relation.Frames
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Relation.PacketTypes
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Relation.TransportParams
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Relation.FlowControl
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Relation.StreamStates

/-! RFC 9000 §19 frame bodies: examples, boundaries and the divergence witnesses. -/

namespace QuicWireTest.Frames

attribute [local instance] Quic.Mvfst.decEqExcept

open Quic.Spec Quic.Mvfst Quic.Relation

/-- 2^62 - 1, 2^60 and 2^60 + 1 as eight-byte variable-length integers. -/
def maxOffsetBytes : List UInt8 := [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]
/-- 2^60 as an 8-octet variable-length integer. -/
def twoPow60 : List UInt8 := [0xd0, 0, 0, 0, 0, 0, 0, 0]
/-- 2^60 + 1 as an 8-octet variable-length integer. -/
def twoPow60Plus1 : List UInt8 := [0xd0, 0, 0, 0, 0, 0, 0, 1]

theorem varint_constants :
    readVarint maxOffsetBytes = some (2 ^ 62 - 1, []) ∧ readVarint twoPow60 = some (2 ^ 60, []) ∧
      readVarint twoPow60Plus1 = some (2 ^ 60 + 1, []) := by decide

/-- Appendix A.1's examples, a non-minimal encoding (0x4025 is 37, which §16 lets a
receiver accept) and a rest that is kept, through the spec reader and mvfst's decoder. -/
theorem rfc_a1_examples :
    readVarint [0xc2, 0x19, 0x7c, 0x5e, 0xff, 0x14, 0xe8, 0x8c] = some (151288809941952652, []) ∧
      readVarint [0x9d, 0x7f, 0x3e, 0x7d] = some (494878333, []) ∧
      readVarint [0x7b, 0xbd] = some (15293, []) ∧ readVarint [0x25] = some (37, []) ∧
      readVarint [0x40, 0x25] = some (37, []) ∧ readVarint [0x25, 0xff] = some (37, [0xff]) ∧
      readVarint [0x7b] = none ∧ readVarint [] = none ∧
      decodeQuicInteger [0x9d, 0x7f, 0x3e, 0x7d, 0x01] = some ((494878333, 4), [0x01]) := by
  decide

/-- RESET_STREAM: stream 4, error 0, final size 16 (two-byte encoding). -/
theorem resetStream_example :
    parseResetStream [0x04, 0x00, 0x40, 0x10] = .ok (.resetStream 4 0 16) [] ∧
      decodeRstStreamFrame false [0x04, 0x00, 0x40, 0x10] = .ok (.rstStream 4 0 16 none, []) := by decide

/-- RESET_STREAM_AT (mvfst's `reliable = true`): Reliable Size 8 is kept, and a Reliable Size
above the Final Size is FRAME_ENCODING_ERROR. -/
theorem resetStreamAt_example :
    decodeRstStreamFrame true [0x04, 0x00, 0x40, 0x10, 0x08] = .ok (.rstStream 4 0 16 (some 8), []) ∧
      decodeRstStreamFrame true [0x04, 0x00, 0x40, 0x10, 0x11] = .error .FRAME_ENCODING_ERROR := by
  decide

/-- STREAM type 0x0e (OFF, LEN): stream 1, offset 5, "abc", and the byte after it left. -/
theorem stream_example :
    parseStream 0x0e [0x01, 0x05, 0x03, 0x61, 0x62, 0x63, 0x01] =
        .ok (.stream 1 5 [0x61, 0x62, 0x63] false) [0x01] ∧
      decodeStreamFrame 0x0e [0x01, 0x05, 0x03, 0x61, 0x62, 0x63, 0x01] =
        .ok (.readStream 1 5 [0x61, 0x62, 0x63] false, [0x01]) := by decide

/-- STREAM type 0x09 (FIN, no Offset, no Length): the data runs to the end of the packet. -/
theorem stream_to_end :
    parseStream 0x09 [0x01, 0x61, 0x62] = .ok (.stream 1 0 [0x61, 0x62] true) [] ∧
      decodeStreamFrame 0x09 [0x01, 0x61, 0x62] = .ok (.readStream 1 0 [0x61, 0x62] true, []) := by
  decide

/-- A STREAM frame may end exactly at 2^62 - 1; one byte more is rejected by §19.8 but
passes mvfst's decoder (F7a: on an Open receive side stream flow control rejects it,
`streamData_bound`; a Closed one drops it, `terminal_absorbing`). -/
theorem stream_offset_boundary :
    parseStream 0x0f ([0x00] ++ maxOffsetBytes ++ [0x00]) =
        .ok (.stream 0 (2 ^ 62 - 1) [] true) [] ∧
      parseStream 0x0e ([0x00] ++ maxOffsetBytes ++ [0x01, 0x61]) =
        .error [.FRAME_ENCODING_ERROR, .FLOW_CONTROL_ERROR] ∧
      decodeStreamFrame 0x0e ([0x00] ++ maxOffsetBytes ++ [0x01, 0x61]) =
        .ok (.readStream 0 0x3fffffffffffffff [0x61] false, []) := by decide

/-- The same for CRYPTO (§19.6). -/
theorem crypto_offset_boundary :
    parseCrypto (maxOffsetBytes ++ [0x00]) = .ok (.crypto (2 ^ 62 - 1) []) [] ∧
      parseCrypto (maxOffsetBytes ++ [0x01, 0x61]) =
        .error [.FRAME_ENCODING_ERROR, .CRYPTO_BUFFER_EXCEEDED] ∧
      decodeCryptoFrame (maxOffsetBytes ++ [0x01, 0x61]) =
        .ok (.readCrypto 0x3fffffffffffffff [0x61], []) := by decide

/-- §19.7: an empty Token is FRAME_ENCODING_ERROR; mvfst accepts it. -/
theorem newToken_empty :
    parseNewToken [0x00] = .error [.FRAME_ENCODING_ERROR] ∧
      decodeNewTokenFrame [0x00] = .ok (.readNewToken [], []) ∧
      parseNewToken [0x01, 0x07] = .ok (.newToken [0x07]) [] := by decide

/-- §19.11: 2^60 streams are allowed and 2^60 + 1 rejected, by both. -/
theorem maxStreams_boundary :
    parseMaxStreams true twoPow60 = .ok (.maxStreams true (2 ^ 60)) [] ∧
      decodeMaxStreamsFrame true twoPow60 = .ok (.maxStreams 0x1000000000000000 true, []) ∧
      parseMaxStreams true twoPow60Plus1 = .error [.FRAME_ENCODING_ERROR] ∧
      decodeMaxStreamsFrame true twoPow60Plus1 = .error .FRAME_ENCODING_ERROR := by decide

/-- §19.14: STREAMS_BLOCKED above 2^60 must be rejected; mvfst accepts it. -/
theorem streamsBlocked_above :
    parseStreamsBlocked false twoPow60Plus1 = .error [.STREAM_LIMIT_ERROR, .FRAME_ENCODING_ERROR] ∧
      decodeStreamsBlockedFrame false twoPow60Plus1 =
        .ok (.streamsBlocked 0x1000000000000001 false, []) := by decide

/-- An 8-octet connection ID. -/
def cid8 : List UInt8 := [1, 2, 3, 4, 5, 6, 7, 8]
/-- A 16-octet stateless reset token. -/
def token16 : List UInt8 := List.replicate 16 0xaa

/-- §19.15: Retire Prior To 2 above Sequence Number 1 must be FRAME_ENCODING_ERROR; mvfst
decodes the frame and then closes with PROTOCOL_VIOLATION. -/
theorem newConnectionId_retirePriorTo :
    parseNewConnectionId ([0x01, 0x02, 0x08] ++ cid8 ++ token16) = .error [.FRAME_ENCODING_ERROR] ∧
      decodeNewConnectionIdFrame ([0x01, 0x02, 0x08] ++ cid8 ++ token16) =
        .ok (.newConnectionId 1 2 cid8 token16, []) ∧
      checkNewConnectionIdRetirePriorTo 1 2 = .error .PROTOCOL_VIOLATION ∧
      parseNewConnectionId ([0x02, 0x01, 0x08] ++ cid8 ++ token16) =
        .ok (.newConnectionId 2 1 cid8 token16) [] := by decide

/-- §19.15: connection ID lengths 0 and 21 are FRAME_ENCODING_ERROR for both. -/
theorem newConnectionId_length :
    parseNewConnectionId ([0x01, 0x00, 0x00] ++ token16) = .error [.FRAME_ENCODING_ERROR] ∧
      decodeNewConnectionIdFrame ([0x01, 0x00, 0x00] ++ token16) = .error .FRAME_ENCODING_ERROR ∧
      parseNewConnectionId ([0x01, 0x00, 21] ++ List.replicate 21 7 ++ token16) =
        .error [.FRAME_ENCODING_ERROR] ∧
      decodeNewConnectionIdFrame ([0x01, 0x00, 21] ++ List.replicate 21 7 ++ token16) =
        .error .FRAME_ENCODING_ERROR := by decide

/-- §19.19: a triggering Frame Type of 0xaf is a valid CONNECTION_CLOSE; mvfst rejects it.
0xaf is above 63, so two bytes is its shortest variable-length encoding (§12.4 asks frame
types for the shortest one), and no one-byte encoding reads as 0xaf. -/
theorem connectionClose_two_byte_type :
    parseConnectionClose true [0x00, 0x40, 0xaf, 0x00] =
        .ok (.connectionClose 0 (some 0xaf) []) [] ∧
      decodeConnectionCloseFrame [0x00, 0x40, 0xaf, 0x00] = .error .FRAME_ENCODING_ERROR ∧
      readVarint [0x40, 0xaf] = some (0xaf, []) ∧
      (∀ b : Fin 64, readVarint [UInt8.ofNat b.val] ≠ some (0xaf, [])) := by
  decide

/-- §19.19: a 1025-byte Reason Phrase is valid; mvfst rejects it (limit 1024). -/
theorem connectionClose_long_reason :
    parseConnectionClose false ([0x00, 0x44, 0x01] ++ List.replicate 1025 0x61) =
        .ok (.connectionClose 0 none (List.replicate 1025 0x61)) [] ∧
      decodeApplicationClose ([0x00, 0x44, 0x01] ++ List.replicate 1025 0x61) =
        .error .FRAME_ENCODING_ERROR := by decide +kernel

/-- F6: a Reason Phrase shorter than its stated length runs past the payload, a badly
formatted frame (§12.4, §20.1: FRAME_ENCODING_ERROR); both of mvfst's close decoders keep
the bytes present and accept the frame. -/
theorem connectionClose_truncated :
    parseConnectionClose true [0x00, 0x00, 0x05, 0x61, 0x62] = .error [.FRAME_ENCODING_ERROR] ∧
      decodeConnectionCloseFrame [0x00, 0x00, 0x05, 0x61, 0x62] =
        .ok (.connectionClose 0 (some 0) [0x61, 0x62], []) ∧
      parseConnectionClose false [0x00, 0x05, 0x61, 0x62] = .error [.FRAME_ENCODING_ERROR] ∧
      decodeApplicationClose [0x00, 0x05, 0x61, 0x62] =
        .ok (.connectionClose 0 none [0x61, 0x62], []) := by decide

end QuicWireTest.Frames
