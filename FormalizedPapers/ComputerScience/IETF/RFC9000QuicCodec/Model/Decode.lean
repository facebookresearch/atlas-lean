/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `quic/codec/Decode.cpp` from mvfst (https://github.com/meta/mvfst), commit `89cc37426bbabfbd47aebc0d79e58f2f5399ca75`, distributed under the MIT License by Meta Platforms, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Model.QuicInteger

/-!
# mvfst ACK frame decoding (model)

Transcribed from `decodeAckFrame` and its helpers in `quic/codec/Decode.cpp` at
mvfst commit `89cc37426bba`, for `FrameType::ACK`. The `PROTO_OOPS_LOG_IF` and
`DCHECK_LT` on the delay exponent only log; the long-delay `MVLOG_ERROR` is omitted.
-/

namespace Quic.Mvfst

/-- `kDefaultAckDelayExponent`: 3, the default `ack_delay_exponent` (RFC 9000 §18.2). -/
def kDefaultAckDelayExponent : UInt8 := 3

/-- `AckBlock`: the packets `[startPacket, endPacket]`. -/
structure AckBlock where
  /-- The smallest packet number in the block. -/
  startPacket : UInt64
  /-- The largest packet number in the block. -/
  endPacket : UInt64
  deriving DecidableEq, Repr

/-- The `ReadAckFrame` fields `decodeAckFrame` sets for `FrameType::ACK`. -/
structure ReadAckFrame where
  /-- The Largest Acknowledged field. -/
  largestAcked : UInt64
  /-- Microseconds. -/
  ackDelay : UInt64
  /-- The acknowledged blocks in frame order: the first ends at `largestAcked`, each later one
  lies below the one before it. -/
  ackBlocks : List AckBlock
  deriving DecidableEq, Repr

/-- `nextAckedPacketGap(packetNum, gap)`. -/
def nextAckedPacketGap (packetNum gap : UInt64) : Except TransportErrorCode UInt64 :=
  let adjustedGap := gap + 2
  if packetNum < adjustedGap then .error .FRAME_ENCODING_ERROR else .ok (packetNum - adjustedGap)

/-- `nextAckedPacketLen(packetNum, ackBlockLen)`. -/
def nextAckedPacketLen (packetNum ackBlockLen : UInt64) : Except TransportErrorCode UInt64 :=
  if packetNum < ackBlockLen then .error .FRAME_ENCODING_ERROR else .ok (packetNum - ackBlockLen)

/-- `convertEncodedDurationToMicroseconds(exponentToUse, encodedDuration)`; the limit is
`std::numeric_limits<std::chrono::microseconds::rep>::max()`, `INT64_MAX`. -/
def convertEncodedDurationToMicroseconds (exponentToUse : UInt8) (encodedDuration : UInt64) :
    Except TransportErrorCode UInt64 :=
  let durationValueWidth : UInt8 := 64
  if exponentToUse = 0 ∨ exponentToUse ≥ durationValueWidth then .ok encodedDuration
  else
    let leftShift : UInt8 := durationValueWidth - exponentToUse
    let durationOverflowMask : UInt64 := 0xFFFFFFFFFFFFFFFF <<< leftShift.toUInt64
    if encodedDuration &&& durationOverflowMask ≠ 0 then .error .FRAME_ENCODING_ERROR
    else
      let adjustedDuration := encodedDuration <<< exponentToUse.toUInt64
      if adjustedDuration > 0x7FFFFFFFFFFFFFFF then .error .FRAME_ENCODING_ERROR
      else .ok adjustedDuration

/-- The `numBlocks` loop of `decodeAckFrame`: `n` (Gap, Block Length) pairs below
`currentPacketNum`. -/
def decodeAckBlocks : Nat → UInt64 → List UInt8 →
    Except TransportErrorCode (List AckBlock × List UInt8)
  | 0, _, cursor => .ok ([], cursor)
  | n + 1, currentPacketNum, cursor => do
    let some ((currentGap, _), c1) := decodeQuicInteger cursor | .error .FRAME_ENCODING_ERROR
    let some ((blockLen, _), c2) := decodeQuicInteger c1 | .error .FRAME_ENCODING_ERROR
    let nextEndPacket ← nextAckedPacketGap currentPacketNum currentGap
    let next ← nextAckedPacketLen nextEndPacket blockLen
    let (blocks, c3) ← decodeAckBlocks n next c2
    pure (⟨next, nextEndPacket⟩ :: blocks, c3)

/-- `decodeAckFrame` for `FrameType::ACK`: the frame and the unread cursor. `longHeader`
selects `kDefaultAckDelayExponent` over the peer's exponent. On failure only the error
code is modeled; the C++ cursor keeps whatever the successful reads consumed. -/
def decodeAckFrame (cursor : List UInt8) (longHeader : Bool) (peerAckDelayExponent : UInt8) :
    Except TransportErrorCode (ReadAckFrame × List UInt8) := do
  let some ((largestAcked, _), c1) := decodeQuicInteger cursor | .error .FRAME_ENCODING_ERROR
  let some ((ackDelay, _), c2) := decodeQuicInteger c1 | .error .FRAME_ENCODING_ERROR
  let some ((additionalAckBlocks, _), c3) := decodeQuicInteger c2
    | .error .FRAME_ENCODING_ERROR
  if additionalAckBlocks.toNat > c3.length / 2 then .error .FRAME_ENCODING_ERROR
  let some ((firstAckBlockLen, _), c4) := decodeQuicInteger c3 | .error .FRAME_ENCODING_ERROR
  let ackDelayExponentToUse := if longHeader then kDefaultAckDelayExponent else peerAckDelayExponent
  let currentPacketNum ← nextAckedPacketLen largestAcked firstAckBlockLen
  let adjustedDelay ← convertEncodedDurationToMicroseconds ackDelayExponentToUse ackDelay
  let adjustedDelay : UInt64 := if adjustedDelay > 1000 * 1000 * 1000 then 0 else adjustedDelay
  let (blocks, c5) ← decodeAckBlocks additionalAckBlocks.toNat currentPacketNum c4
  pure (⟨largestAcked, adjustedDelay, ⟨currentPacketNum, largestAcked⟩ :: blocks⟩, c5)

end Quic.Mvfst
