/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `quic/codec/Decode.cpp` from mvfst (https://github.com/meta/mvfst), commit `89cc37426bbabfbd47aebc0d79e58f2f5399ca75`, distributed under the MIT License by Meta Platforms, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Code
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Model.QuicInteger

/-!
# mvfst frame decoders (model)

Transcribed from `quic/codec/Decode.cpp`. Abstractions:

- the packet payload is one contiguous buffer, so the `ContiguousReadCursor` over
  `queue.front()` and the `BufQueue` both see the list of unread bytes;
- `QuicError` is reduced to its `TransportErrorCode`, and log text is dropped;
- on an error the connection closes; the cursor position after an error is not modeled;
- after the explicit length checks, `pullAtMost`, `trimStartAtMost`, `splitAtMost`,
  `move` and `ConnectionId::create` are total list operations (assumed from the checks
  before them, not proved from the buffer primitives). In particular `trimStartAtMost`
  of the whole chain keeps the emptied head buffer (`quic/common/BufUtil.cpp:72-108`),
  so the no-LEN STREAM branch's `queue.move()` returns an empty buffer, not null, when
  the header ends the packet;
- buffer copies (`pullAtMost` after a length check, `splitAtMost`, `move`) are the
  corresponding `take`/`drop`; the checks after them (`cloned < dataLength`,
  `!data`) cannot fail once the length check passed and are not modeled;
- `cursor.remaining()` and `chainLength()` are exact byte counts, compared with the
  `uint64_t` length as natural numbers (a buffer holds fewer than 2^64 bytes);
- `ConnectionId::create` succeeds for lengths 1..20, the only lengths that reach it.
-/

namespace Quic.Mvfst

/-- `kMaxMaxStreams = 1ull << 60` (QuicConstants.h:609). -/
def kMaxMaxStreams : UInt64 := (1 : UInt64) <<< 60
/-- `kMaxConnectionIdSize = 20` (QuicConnectionId.h:26). -/
def kMaxConnectionIdSize : Nat := 20
/-- `kMaxReasonPhraseLength = 1024` (QuicConstants.h:664). -/
def kMaxReasonPhraseLength : UInt64 := 1024

/-- The frame variants the modeled decoders produce, with the C++ field widths. -/
inductive ReadFrame where
  | rstStream (streamId errorCode finalSize : UInt64) (reliableSize : Option UInt64)
  | readCrypto (offset : UInt64) (data : List UInt8)
  | readNewToken (token : List UInt8)
  | readStream (streamId offset : UInt64) (data : List UInt8) (fin : Bool)
  | maxData (maximumData : UInt64)
  | maxStreamData (streamId maximumData : UInt64)
  | maxStreams (maxStreams : UInt64) (isBidirectional : Bool)
  | streamsBlocked (streamLimit : UInt64) (isBidirectional : Bool)
  | newConnectionId (sequenceNumber retirePriorTo : UInt64) (connId token : List UInt8)
  | connectionClose (errorCode : UInt64) (closingFrameType : Option UInt64)
      (reasonPhrase : List UInt8)
  deriving DecidableEq, Repr

/-- A decoded frame and the bytes after it, or the error code. -/
abbrev Decoded := Except Code (ReadFrame × List UInt8)

/-- `decodeQuicIntegerOrError` behind `QUIC_TRY_DECODE_INT` (Decode.cpp:49-71). -/
def decodeInt (c : List UInt8) : Except Code (UInt64 × List UInt8) :=
  match decodeQuicInteger c with
  | none => .error .FRAME_ENCODING_ERROR
  | some ((v, _), c) => .ok (v, c)

/-- `decodeRstStreamFrame(cursor, reliable)` (Decode.cpp:592-610). `parseFrame` passes
`reliable = false` for RESET_STREAM (0x04) and `true` for the RESET_STREAM_AT extension
(0x24), which reads a Reliable Size no larger than the Final Size. -/
def decodeRstStreamFrame (reliable : Bool) (c : List UInt8) : Decoded :=
  match decodeInt c with
  | .error e => .error e
  | .ok (streamId, c) =>
    match decodeInt c with
    | .error e => .error e
    | .ok (errorCode, c) =>
      match decodeInt c with
      | .error e => .error e
      | .ok (finalSize, c) =>
        if reliable then
          match decodeInt c with
          | .error e => .error e
          | .ok (reliableSize, c) =>
            if reliableSize > finalSize then .error .FRAME_ENCODING_ERROR
            else .ok (.rstStream streamId errorCode finalSize (some reliableSize), c)
        else .ok (.rstStream streamId errorCode finalSize none, c)

/-- `decodeCryptoFrame` (Decode.cpp:620-638). -/
def decodeCryptoFrame (c : List UInt8) : Decoded :=
  match decodeInt c with
  | .error e => .error e
  | .ok (offset, c) =>
    match decodeInt c with
    | .error e => .error e
    | .ok (dataLength, c) =>
      if c.length < dataLength.toNat then .error .FRAME_ENCODING_ERROR
      else .ok (.readCrypto offset (c.take dataLength.toNat), c.drop dataLength.toNat)

/-- `decodeNewTokenFrame` (Decode.cpp:640-657). -/
def decodeNewTokenFrame (c : List UInt8) : Decoded :=
  match decodeInt c with
  | .error e => .error e
  | .ok (tokenLength, c) =>
    if c.length < tokenLength.toNat then .error .FRAME_ENCODING_ERROR
    else .ok (.readNewToken (c.take tokenLength.toNat), c.drop tokenLength.toNat)

/-- The optional Offset of `decodeStreamFrame` (`frameTypeField.hasOffset()`,
`kOffsetBit = 0x04`, Types.h:1232). -/
def streamOffset (field : UInt8) (c : List UInt8) : Option (UInt64 × List UInt8) :=
  if field &&& 0x04 = 0 then some (0, c)
  else (decodeQuicInteger c).map fun r => (r.1.1, r.2)

/-- `decodeStreamFrame(queue, frameTypeField)` (Decode.cpp:659-723). With
`kDataLengthBit` (0x02) the data is `splitAtMost(length)` after `chainLength() <
length` fails; otherwise `queue.move()`, the rest of the payload. -/
def decodeStreamFrame (field : UInt8) (c : List UInt8) : Decoded :=
  match decodeQuicInteger c with
  | none => .error .FRAME_ENCODING_ERROR
  | some ((streamId, _), c) =>
    match streamOffset field c with
    | none => .error .FRAME_ENCODING_ERROR
    | some (offset, c) =>
      let fin := field &&& 0x01 ≠ 0
      if field &&& 0x02 = 0 then .ok (.readStream streamId offset c fin, [])
      else
        match decodeQuicInteger c with
        | none => .error .FRAME_ENCODING_ERROR
        | some ((dataLength, _), c) =>
          if c.length < dataLength.toNat then .error .FRAME_ENCODING_ERROR
          else .ok (.readStream streamId offset (c.take dataLength.toNat) fin,
            c.drop dataLength.toNat)

/-- `decodeMaxDataFrame` (Decode.cpp:725-729). -/
def decodeMaxDataFrame (c : List UInt8) : Decoded :=
  match decodeInt c with
  | .error e => .error e
  | .ok (maximumData, c) => .ok (.maxData maximumData, c)

/-- `decodeMaxStreamDataFrame` (Decode.cpp:731-736). -/
def decodeMaxStreamDataFrame (c : List UInt8) : Decoded :=
  match decodeInt c with
  | .error e => .error e
  | .ok (streamId, c) =>
    match decodeInt c with
    | .error e => .error e
    | .ok (offset, c) => .ok (.maxStreamData streamId offset, c)

/-- `decodeBiDiMaxStreamsFrame` / `decodeUniMaxStreamsFrame` (Decode.cpp:738-758). -/
def decodeMaxStreamsFrame (bidi : Bool) (c : List UInt8) : Decoded :=
  match decodeInt c with
  | .error e => .error e
  | .ok (streamCount, c) =>
    if streamCount > kMaxMaxStreams then .error .FRAME_ENCODING_ERROR
    else .ok (.maxStreams streamCount bidi, c)

/-- `decodeBiDiStreamsBlockedFrame` / `decodeUniStreamsBlockedFrame`
(Decode.cpp:773-783): no bound. -/
def decodeStreamsBlockedFrame (bidi : Bool) (c : List UInt8) : Decoded :=
  match decodeInt c with
  | .error e => .error e
  | .ok (streamId, c) => .ok (.streamsBlocked streamId bidi, c)

/-- `decodeNewConnectionIdFrame` (Decode.cpp:785-825): reads the length byte, checks
that many bytes remain, then checks 1..20; Retire Prior To is not compared here. -/
def decodeNewConnectionIdFrame (c : List UInt8) : Decoded :=
  match decodeInt c with
  | .error e => .error e
  | .ok (sequenceNumber, c) =>
    match decodeInt c with
    | .error e => .error e
    | .ok (retirePriorTo, c) =>
      match c with
      | [] => .error .FRAME_ENCODING_ERROR
      | connIdLen :: c =>
        if c.length < connIdLen.toNat then .error .FRAME_ENCODING_ERROR
        else if connIdLen = 0 ∨ connIdLen.toNat > kMaxConnectionIdSize then
          .error .FRAME_ENCODING_ERROR
        else
          let connId := c.take connIdLen.toNat
          let c := c.drop connIdLen.toNat
          if c.length < 16 then .error .FRAME_ENCODING_ERROR
          else .ok (.newConnectionId sequenceNumber retirePriorTo connId (c.take 16), c.drop 16)

/-- The reason phrase of both close decoders: at most `kMaxReasonPhraseLength`, then
`min(remaining, length)` bytes. -/
def decodeReasonPhrase (c : List UInt8) :
    Except Code (List UInt8 × List UInt8) :=
  match decodeInt c with
  | .error e => .error e
  | .ok (reasonPhraseLength, c) =>
    if reasonPhraseLength > kMaxReasonPhraseLength then .error .FRAME_ENCODING_ERROR
    else
      let available := min c.length reasonPhraseLength.toNat
      .ok (c.take available, c.drop available)

/-- `decodeConnectionCloseFrame` (Decode.cpp:855-885): the Frame Type field must be
encoded in exactly one byte (`frameTypeField->second != sizeof(uint8_t)`). -/
def decodeConnectionCloseFrame (c : List UInt8) : Decoded :=
  match decodeInt c with
  | .error e => .error e
  | .ok (errorCode, c) =>
    match decodeQuicInteger c with
    | none => .error .FRAME_ENCODING_ERROR
    | some ((frameType, n), c) =>
      if n ≠ 1 then .error .FRAME_ENCODING_ERROR
      else
        match decodeReasonPhrase c with
        | .error e => .error e
        | .ok (reason, c) => .ok (.connectionClose errorCode (some frameType) reason, c)

/-- `decodeApplicationClose` (Decode.cpp:887-908). -/
def decodeApplicationClose (c : List UInt8) : Decoded :=
  match decodeInt c with
  | .error e => .error e
  | .ok (errorCode, c) =>
    match decodeReasonPhrase c with
    | .error e => .error e
    | .ok (reason, c) => .ok (.connectionClose errorCode none reason, c)

/-- The NEW_CONNECTION_ID check in `updateSimpleFrameOnPacketReceived`
(SimpleFrameFunctions.cpp:205-215), applied after decoding: Retire Prior To above
Sequence Number is PROTOCOL_VIOLATION. -/
def checkNewConnectionIdRetirePriorTo (sequenceNumber retirePriorTo : UInt64) :
    Except Code Unit :=
  if retirePriorTo > sequenceNumber then .error .PROTOCOL_VIOLATION else .ok ()

end Quic.Mvfst
