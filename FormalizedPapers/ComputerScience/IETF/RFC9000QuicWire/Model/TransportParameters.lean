/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `quic/fizz/handshake/FizzTransportParameters.h`, `quic/handshake/TransportParameters.h`, `quic/handshake/TransportParameters.cpp`, `quic/server/state/ServerStateMachine.cpp` and `quic/client/state/ClientStateMachine.cpp` from mvfst (https://github.com/meta/mvfst), commit `89cc37426bbabfbd47aebc0d79e58f2f5399ca75`, distributed under the MIT License by Meta Platforms, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Code
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Model.QuicInteger

/-!
# mvfst transport parameter decoding and validation (model)

Transcribed from `quic/fizz/handshake/
FizzTransportParameters.h` (`decodeVarintParams`, `removeDuplicateParams`),
`quic/handshake/TransportParameters.{h,cpp}` (`findParameter`,
`getIntegerParameter`, `getConnIdParameter`, `getStatelessResetTokenParameter`,
`getReliableStreamResetParameter`), `quic/server/state/ServerStateMachine.cpp`
(`processClientInitialParams`) and `quic/client/state/ClientStateMachine.cpp`
(`processServerInitialParams`, `processServerReceiveTimestampsParams`). Abstractions:

- a parameter identifier is the decoded variable-length integer (below 2^62) as a
  natural number; `static_cast<TransportParameterId>` keeps it unchanged;
- `std::runtime_error` thrown by `decodeVarintParams` is `none` (the handshake fails;
  the resulting connection error code is not modeled);
- `std::sort` is any function returning the parameters ordered by identifier, the only
  property the C++ standard gives it (it is not stable); the theorems assume
  `IsSortById sort` (a permutation ordered by identifier);
- on a parse error the C++ destination vector, a fresh local at every production caller,
  is discarded, so its parsed prefix is not modeled;
- the validation functions see the deduplicated vector only through `findParameter`,
  so they take that lookup `L` as their argument;
- the processing functions are validation-only: the state they write (flow control
  limits, timeouts, codec, timestamps, the stream manager's stream ID limits) and the
  state left by a later error are not modeled, except that
  `setMaxLocal{Bi,Uni}directionalStreams` fails above `kMaxMaxStreams`
  (QuicStreamManager.cpp:565-597).
-/

namespace Quic.Mvfst

/-- A transport parameter: its id and its value octets. -/
structure TransportParameter where
  /-- The parameter id. -/
  parameter : Nat
  /-- The value octets. -/
  value : List UInt8
  deriving DecidableEq, Repr

/-- The `decodeVarintParams` loop (FizzTransportParameters.h:71-91), run while
`!cursor.isAtEnd()`; the step bound is the extension length, which each iteration
reduces by at least two bytes. -/
def decodeVarintParamsLoop : Nat → List UInt8 → Option (List TransportParameter)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, c@(_ :: _) =>
    match decodeQuicInteger c with
    | none => none
    | some ((id, _), c) =>
      match decodeQuicInteger c with
      | none => none
      | some ((len, _), c) =>
        if c.length < len.toNat then none
        else (decodeVarintParamsLoop fuel (c.drop len.toNat)).map
          (⟨id.toNat, c.take len.toNat⟩ :: ·)

/-- `std::unique` with "same identifier": keeps the first of each run. -/
def dedupAdjacent : List TransportParameter → List TransportParameter
  | [] => []
  | p :: ps =>
    match dedupAdjacent ps with
    | [] => [p]
    | q :: qs => if p.parameter = q.parameter then p :: qs else p :: q :: qs

/-- `removeDuplicateParams` (FizzTransportParameters.h:54-69), given the result of
`std::sort` by identifier. -/
def removeDuplicateParams (sort : List TransportParameter → List TransportParameter)
    (ps : List TransportParameter) : List TransportParameter :=
  dedupAdjacent (sort ps)

/-- `decodeVarintParams`: parse, then `removeDuplicateParams`. The C++ appends to a
destination vector; every production caller passes an empty one. -/
def decodeVarintParams (sort : List TransportParameter → List TransportParameter)
    (c : List UInt8) : Option (List TransportParameter) :=
  (decodeVarintParamsLoop c.length c).map (removeDuplicateParams sort)

/-- `findParameter` (TransportParameters.h:142-148): the first match. -/
def findParameter (ps : List TransportParameter) (id : Nat) : Option (List UInt8) :=
  (ps.find? (·.parameter == id)).map (·.value)

/-- A parameter lookup: the value octets for an id, if present. -/
abbrev Lookup := Nat → Option (List UInt8)

/-- TRANSPORT_PARAMETER_ERROR, as mvfst's checks raise it. -/
def transportParameterError : Code := .TRANSPORT_PARAMETER_ERROR

/-- `getIntegerParameter` (TransportParameters.cpp:15-36): decodes one integer from the
start of the value and ignores any bytes after it. -/
def getIntegerParameter (L : Lookup) (id : Nat) : Except Code (Option UInt64) :=
  match L id with
  | none => .ok none
  | some v =>
    match decodeQuicInteger v with
    | none => .error transportParameterError
    | some ((n, _), _) => .ok (some n)

/-- `getConnIdParameter` (TransportParameters.cpp:38-57); `ConnectionId::create` fails
above 20 bytes (QuicConnectionId.cpp:63-83). -/
def getConnIdParameter (L : Lookup) (id : Nat) : Except Code (Option (List UInt8)) :=
  match L id with
  | none => .ok none
  | some v => if v.length > 20 then .error transportParameterError else .ok (some v)

/-- `getStatelessResetTokenParameter` (TransportParameters.cpp:59-77). -/
def getStatelessResetTokenParameter (L : Lookup) : Except Code (Option (List UInt8)) :=
  match L 0x02 with
  | none => .ok none
  | some v => if v.length ≠ 16 then .error transportParameterError else .ok (some v)

/-- `getReliableStreamResetParameter` (TransportParameters.cpp:239-257), for the two
reset_stream_at codepoints. -/
def getReliableStreamResetParameter (L : Lookup) : Except Code Bool :=
  let check (id : Nat) : Except Code Bool :=
    match L id with
    | none => .ok false
    | some v => if v ≠ [] then .error transportParameterError else .ok true
  match check 0x1d with
  | .error e => .error e
  | .ok a =>
    match check 0x17f7586d2cb571 with
    | .error e => .error e
    | .ok b => .ok (a || b)

/-- mvfst's extension parameter identifiers (TransportParameters.h:40-64). -/
def minAckDelayId : Nat := 0xff04de1a
/-- The `max_datagram_frame_size` parameter id. -/
def maxDatagramFrameSizeId : Nat := 0x20
/-- The ACK receive-timestamps extension id. -/
def ackReceiveTimestampsEnabledId : Nat := 0xff0a001
/-- The receive-timestamps-per-ACK extension id. -/
def maxReceiveTimestampsPerAckId : Nat := 0xff0a002
/-- The receive-timestamps exponent extension id. -/
def receiveTimestampsExponentId : Nat := 0xff0a003
/-- The extended-ACK features extension id. -/
def extendedAckFeaturesId : Nat := 0xff0a004
/-- The timestamp-frame support extension id. -/
def timestampFrameSupportedId : Nat := 0xff0a005
/-- The timestamp-frame exponent extension id. -/
def timestampFrameTimestampExponentId : Nat := 0xff0a006
/-- The draft-02 receive-timestamps-per-ACK id. -/
def draft02MaxReceiveTimestampsPerAckId : Nat := 0x4ac07
/-- The draft-02 receive-timestamps exponent id. -/
def draft02ReceiveTimestampsExponentId : Nat := 0x4ac26
/-- The knob-frames support extension id. -/
def knobFramesSupportedId : Nat := 0x5178
/-- The experiment extension id. -/
def quicExperimentId : Nat := 0x3a65db

/-- The extension ids that `processClientInitialParams` and `processServerInitialParams`
read (not every id mvfst defines). -/
def extensionIds : List Nat :=
  [minAckDelayId, maxDatagramFrameSizeId, ackReceiveTimestampsEnabledId,
    maxReceiveTimestampsPerAckId, receiveTimestampsExponentId, extendedAckFeaturesId,
    timestampFrameSupportedId, timestampFrameTimestampExponentId,
    draft02MaxReceiveTimestampsPerAckId, draft02ReceiveTimestampsExponentId,
    knobFramesSupportedId, quicExperimentId, 0x1d, 0x17f7586d2cb571]

/-- `optional && *optional > bound` and its relatives on an `Optional<uint64_t>`. -/
def above (x : Option UInt64) (bound : UInt64) : Bool := x.any (· > bound)
/-- `optional && *optional < bound`. -/
def below (x : Option UInt64) (bound : UInt64) : Bool := x.any (· < bound)
/-- `optional && *optional != 0`. -/
def nonzero (x : Option UInt64) : Bool := x.any (· ≠ 0)

/-- `setMaxLocal{Bi,Uni}directionalStreams(value_or(0))`: STREAM_LIMIT_ERROR above
`kMaxMaxStreams`. -/
def setMaxLocalStreams (x : Option UInt64) : Except Code Unit :=
  if x.getD 0 > (1 : UInt64) <<< 60 then .error .STREAM_LIMIT_ERROR else .ok ()

/-- `processClientInitialParams` (ServerStateMachine.cpp:140-582), the server's checks
on the client's parameters; `v1` is the version test of lines 320-323 (QUIC_V1, QUIC_V1_ALIAS,
QUIC_V1_ALIAS2 or MVFST_PRIMING) and `clientCid`
the client connection ID the read codec holds. -/
def processClientInitialParams (L : Lookup) (v1 : Bool) (clientCid : List UInt8) :
    Except Code Unit := do
  let preferredAddress ← getIntegerParameter L 0x0d
  let origConnId ← getIntegerParameter L 0x00
  let statelessResetToken ← getIntegerParameter L 0x02
  let retrySourceConnId ← getIntegerParameter L 0x10
  let _maxData ← getIntegerParameter L 0x04
  let _maxStreamDataBidiLocal ← getIntegerParameter L 0x05
  let _maxStreamDataBidiRemote ← getIntegerParameter L 0x06
  let _maxStreamDataUni ← getIntegerParameter L 0x07
  let maxStreamsBidi ← getIntegerParameter L 0x08
  let maxStreamsUni ← getIntegerParameter L 0x09
  let _idleTimeout ← getIntegerParameter L 0x01
  let ackDelayExponent ← getIntegerParameter L 0x0a
  let packetSize ← getIntegerParameter L 0x03
  let activeConnectionIdLimit ← getIntegerParameter L 0x0e
  let _minAckDelay ← getIntegerParameter L minAckDelayId
  let maxAckDelay ← getIntegerParameter L 0x0b
  let maxDatagramFrameSize ← getIntegerParameter L maxDatagramFrameSizeId
  let _ ← getIntegerParameter L ackReceiveTimestampsEnabledId
  let _ ← getIntegerParameter L maxReceiveTimestampsPerAckId
  let _ ← getIntegerParameter L receiveTimestampsExponentId
  let draft02Max ← getIntegerParameter L draft02MaxReceiveTimestampsPerAckId
  let draft02Exp ← getIntegerParameter L draft02ReceiveTimestampsExponentId
  if draft02Max.getD 0 > 0 && above draft02Exp 20 then throw transportParameterError
  if v1 then
    let initialSourceConnId ← getConnIdParameter L 0x0f
    if !decide (initialSourceConnId = some clientCid) then throw transportParameterError
  let _ ← getIntegerParameter L knobFramesSupportedId
  let _ ← getIntegerParameter L extendedAckFeaturesId
  let _ ← getIntegerParameter L timestampFrameSupportedId
  let timestampExponent ← getIntegerParameter L timestampFrameTimestampExponentId
  let _ ← getIntegerParameter L quicExperimentId
  let _ ← getReliableStreamResetParameter L
  if nonzero preferredAddress then throw transportParameterError
  if nonzero origConnId then throw transportParameterError
  if nonzero statelessResetToken then throw transportParameterError
  if nonzero retrySourceConnId then throw transportParameterError
  if maxAckDelay.any (· ≥ (1 : UInt64) <<< 14) then throw transportParameterError
  if below activeConnectionIdLimit 2 then throw transportParameterError
  if below packetSize 1200 then throw transportParameterError
  if (setMaxLocalStreams maxStreamsBidi).toBool = false then throw transportParameterError
  if (setMaxLocalStreams maxStreamsUni).toBool = false then throw transportParameterError
  if above ackDelayExponent 20 then throw transportParameterError
  if maxDatagramFrameSize.any (fun n => n > 0 && n ≤ 41) then throw transportParameterError
  if above timestampExponent 20 then throw transportParameterError

/-- `processServerReceiveTimestampsParams` (ClientStateMachine.cpp:157-248): reads the
receive-timestamp extension parameters and checks the draft-02 exponent. -/
def processServerReceiveTimestampsParams (L : Lookup) : Except Code Unit := do
  let _ ← getIntegerParameter L ackReceiveTimestampsEnabledId
  let _ ← getIntegerParameter L maxReceiveTimestampsPerAckId
  let _ ← getIntegerParameter L receiveTimestampsExponentId
  let draft02Max ← getIntegerParameter L draft02MaxReceiveTimestampsPerAckId
  let draft02Exp ← getIntegerParameter L draft02ReceiveTimestampsExponentId
  if draft02Max.getD 0 > 0 && above draft02Exp 20 then throw transportParameterError

/-- `processServerInitialParams` (ClientStateMachine.cpp:250-573), the client's checks
on the server's parameters; `v1` is the version test of lines 418-421 (QUIC_V1,
QUIC_V1_ALIAS, QUIC_V1_ALIAS2 or MVFST_PRIMING), `serverCid` is the server connection ID
the read codec holds and `odcid` the client's `originalDestinationConnectionId`. -/
def processServerInitialParams (L : Lookup) (v1 : Bool) (serverCid odcid : List UInt8) :
    Except Code Unit := do
  let _maxData ← getIntegerParameter L 0x04
  let _maxStreamDataBidiLocal ← getIntegerParameter L 0x05
  let _maxStreamDataBidiRemote ← getIntegerParameter L 0x06
  let _maxStreamDataUni ← getIntegerParameter L 0x07
  let _idleTimeout ← getIntegerParameter L 0x01
  let maxStreamsBidi ← getIntegerParameter L 0x08
  let maxStreamsUni ← getIntegerParameter L 0x09
  let ackDelayExponent ← getIntegerParameter L 0x0a
  let maxAckDelay ← getIntegerParameter L 0x0b
  let packetSize ← getIntegerParameter L 0x03
  let _statelessResetToken ← getStatelessResetTokenParameter L
  let activeConnectionIdLimit ← getIntegerParameter L 0x0e
  let maxDatagramFrameSize ← getIntegerParameter L maxDatagramFrameSizeId
  let _minAckDelay ← getIntegerParameter L minAckDelayId
  processServerReceiveTimestampsParams L
  let _ ← getIntegerParameter L knobFramesSupportedId
  let _ ← getIntegerParameter L extendedAckFeaturesId
  let _ ← getIntegerParameter L timestampFrameSupportedId
  let timestampExponent ← getIntegerParameter L timestampFrameTimestampExponentId
  let _ ← getReliableStreamResetParameter L
  if (L 0x0c).any (!·.isEmpty) then throw transportParameterError
  if v1 then
    let initialSourceConnId ← getConnIdParameter L 0x0f
    let originalDestinationConnId ← getConnIdParameter L 0x00
    if !decide (initialSourceConnId = some serverCid) ||
        !decide (originalDestinationConnId = some odcid) then
      throw transportParameterError
  if below activeConnectionIdLimit 2 then throw transportParameterError
  let packetSize : UInt64 := if packetSize.getD 0 = 0 then 1232 else packetSize.getD 0
  if packetSize < 1200 then throw transportParameterError
  setMaxLocalStreams maxStreamsBidi
  setMaxLocalStreams maxStreamsUni
  if above ackDelayExponent 20 then throw transportParameterError
  if maxAckDelay.any (· ≥ (1 : UInt64) <<< 14) then throw transportParameterError
  if maxDatagramFrameSize.any (fun n => n > 0 && n ≤ 41) then throw transportParameterError
  if above timestampExponent 20 then throw transportParameterError

end Quic.Mvfst
