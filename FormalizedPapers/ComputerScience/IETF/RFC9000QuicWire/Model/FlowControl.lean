/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `quic/flowcontrol/QuicFlowController.cpp`, `quic/state/QuicStreamFunctions.cpp` and `quic/state/stream/StreamStateFunctions.cpp` from mvfst (https://github.com/meta/mvfst), commit `89cc37426bbabfbd47aebc0d79e58f2f5399ca75`, distributed under the MIT License by Meta Platforms, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Code
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Model.StreamStates

/-!
# mvfst flow control and final size checks (model)

Transcribed from `quic/flowcontrol/QuicFlowController.cpp`
(`updateFlowControlOnStreamData`, `incrementWithOverFlowCheck`, `handleConnWindowUpdate`,
`handleStreamWindowUpdate`, `addAndClampToMaxVarInt`, `calculateMaximumData`,
`generateMaxDataFrame`), `quic/state/QuicStreamFunctions.cpp`
(`appendDataToReadBufferCommon` up to its flow control update, and the crypto
`appendDataToReadBuffer` limit) and `quic/state/stream/StreamStateFunctions.cpp`
(`onResetQuicStream`). Abstractions:

- the stream and connection fields are arguments and results; the read buffer, its
  range limits (`kMaxStreamReadBufferRanges`, a local INTERNAL_ERROR) and the app-facing
  bookkeeping after the checks are not modeled;
- `onResetQuicStream` is modeled for RESET_STREAM (no reliable size) on a stream not
  reset before (`streamReadError` empty, so the error-code comparison is skipped), through
  its checks: the read-side release after them (`updateFlowControlOnReceiveReset`,
  `endManualReadFlowControl`, whose errors it propagates) is not modeled;
- the window updates return the new limit; their blocked-frame, writable-stream and
  `onMaxData` side effects are not modeled;
- `appReadAll` is `currentReadOffset > finalReadOffset` after the reset sets it;
- the `uint64_t` fields are natural numbers. Every theorem assumes offsets, lengths and
  limits below 2^62 (variable-length integers and packet-sized lengths), so no sum or
  difference here reaches 2^64 and `uint64_t` arithmetic is natural-number arithmetic;
  `incrementWithOverFlowCheck` keeps its overflow test as a comparison with 2^64 - 1.
-/

namespace Quic.Mvfst

/-- `kMaxVarInt = 2^62 - 1` (QuicConstants.h:53). -/
def kMaxVarInt : Nat := 2 ^ 62 - 1

/-- `std::numeric_limits<uint64_t>::max()`. -/
def uint64Max : Nat := 2 ^ 64 - 1

/-- `incrementWithOverFlowCheck`: LocalErrorCode::INTERNAL_ERROR on `uint64_t` overflow. -/
def incrementWithOverFlowCheck (num diff : Nat) : Except Code Nat :=
  if num > uint64Max - diff then .error .localInternal else .ok (num + diff)

/-- `updateFlowControlOnStreamData(stream, previousMaxOffsetObserved, bufferEndOffset)`:
the new connection `sumMaxObservedOffset`. -/
def updateFlowControlOnStreamData (streamAdvertisedMaxOffset sumMaxObservedOffset
    connAdvertisedMaxOffset previousMaxOffsetObserved bufferEndOffset : Nat) :
    Except Code Nat :=
  if streamAdvertisedMaxOffset < bufferEndOffset then .error .FLOW_CONTROL_ERROR
  else
    let curMaxOffsetObserved := max previousMaxOffsetObserved bufferEndOffset
    match incrementWithOverFlowCheck sumMaxObservedOffset
        (curMaxOffsetObserved - previousMaxOffsetObserved) with
    | .error e => .error e
    | .ok connMaxObservedOffset =>
      if connMaxObservedOffset > connAdvertisedMaxOffset then .error .FLOW_CONTROL_ERROR
      else incrementWithOverFlowCheck sumMaxObservedOffset
        (curMaxOffsetObserved - previousMaxOffsetObserved)

/-- The stream state the receive checks read and write. -/
structure StreamRecv where
  /-- `finalReadOffset`: the final size, once known. -/
  finalReadOffset : Option Nat
  /-- `maxOffsetObserved`: the largest offset received. -/
  maxOffsetObserved : Nat
  deriving DecidableEq, Repr

/-- `appendDataToReadBufferCommon` through its flow control update, with the
`appendDataToReadBuffer(QuicStreamState&, ...)` visitor: a STREAM frame of `len` bytes
at `offset` with `eof`. Returns the new stream fields and `sumMaxObservedOffset`. -/
def appendStreamData (s : StreamRecv) (streamAdvertisedMaxOffset sumMaxObservedOffset
    connAdvertisedMaxOffset offset len : Nat) (eof : Bool) :
    Except Code (StreamRecv × Nat) :=
  let bufferEndOffset := offset + len
  let bufferEofOffset : Option Nat := if eof then some bufferEndOffset else none
  if !eof && decide (len = 0) then .ok (s, sumMaxObservedOffset)
  else if s.finalReadOffset.isSome && bufferEofOffset.isSome &&
      !decide (s.finalReadOffset = bufferEofOffset) then .error .FINAL_SIZE_ERROR
  else if eof && s.maxOffsetObserved > bufferEndOffset then .error .FINAL_SIZE_ERROR
  else if !eof && s.finalReadOffset.any (bufferEndOffset > ·) then .error .FINAL_SIZE_ERROR
  else
    match updateFlowControlOnStreamData streamAdvertisedMaxOffset sumMaxObservedOffset
        connAdvertisedMaxOffset s.maxOffsetObserved bufferEndOffset with
    | .error e => .error e
    | .ok sum =>
      .ok (⟨if eof then bufferEofOffset else s.finalReadOffset,
        max s.maxOffsetObserved bufferEndOffset⟩, sum)

/-- `onResetQuicStream` for RESET_STREAM with `finalSize` on a stream not reset before. -/
def onResetQuicStream (s : StreamRecv) (currentReadOffset streamAdvertisedMaxOffset
    sumMaxObservedOffset connAdvertisedMaxOffset finalSize : Nat) :
    Except Code (StreamRecv × Nat) :=
  if s.finalReadOffset.isSome && !decide (s.finalReadOffset = some finalSize) then
    .error .STREAM_STATE_ERROR
  else if s.maxOffsetObserved > finalSize then .error .FINAL_SIZE_ERROR
  else
    let appReadAllBytes := currentReadOffset > finalSize
    if !appReadAllBytes then
      match updateFlowControlOnStreamData streamAdvertisedMaxOffset sumMaxObservedOffset
          connAdvertisedMaxOffset s.maxOffsetObserved finalSize with
      | .error e => .error e
      | .ok sum => .ok (⟨some finalSize, finalSize⟩, sum)
    else .ok (⟨some finalSize, s.maxOffsetObserved⟩, sumMaxObservedOffset)

/-- `kDefaultMaxCryptoStreamBufferSize = 256 * 1024` (QuicConstants.h:463-464). -/
def kDefaultMaxCryptoStreamBufferSize : Nat := 256 * 1024

/-- The crypto stream's buffer limit in `appendDataToReadBuffer(QuicCryptoStream&, ...)`. -/
def cryptoBufferCheck (currentReadOffset offset len : Nat) : Except Code Unit :=
  let bufferEndOffset := offset + len
  if bufferEndOffset > currentReadOffset &&
      bufferEndOffset - currentReadOffset > kDefaultMaxCryptoStreamBufferSize then
    .error .CRYPTO_BUFFER_EXCEEDED
  else .ok ()

/-- `handleConnWindowUpdate`: the peer's MAX_DATA. -/
def handleConnWindowUpdate (peerAdvertisedMaxOffset maximumData : Nat) : Nat :=
  if peerAdvertisedMaxOffset ≤ maximumData then maximumData else peerAdvertisedMaxOffset

/-- `handleStreamWindowUpdate`: the peer's MAX_STREAM_DATA (ignored once the send side
is Closed or ResetSent). -/
def handleStreamWindowUpdate (st : StreamSendState) (peerAdvertisedMaxOffset maximumData : Nat) :
    Nat :=
  if st = .Closed ∨ st = .ResetSent then peerAdvertisedMaxOffset
  else if peerAdvertisedMaxOffset ≤ maximumData then maximumData else peerAdvertisedMaxOffset

/-- `addAndClampToMaxVarInt`. -/
def addAndClampToMaxVarInt (offset windowSize : Nat) : Nat :=
  if offset ≥ kMaxVarInt || windowSize ≥ kMaxVarInt - offset then kMaxVarInt
  else offset + windowSize

/-- `generateMaxDataFrame` and `calculateMaximumData`: the next limit to advertise. -/
def generateMaxData (readOffset windowSize advertisedMaxOffset : Nat) : Nat :=
  min kMaxVarInt (max (addAndClampToMaxVarInt readOffset windowSize) advertisedMaxOffset)

end Quic.Mvfst
