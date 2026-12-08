/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `quic/state/StreamData.h`, `quic/state/stream/StreamSendHandlers.cpp` and `quic/state/stream/StreamReceiveHandlers.cpp` from mvfst (https://github.com/meta/mvfst), commit `89cc37426bbabfbd47aebc0d79e58f2f5399ca75`, distributed under the MIT License by Meta Platforms, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Code
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Model.QuicInteger

/-!
# mvfst stream state machines (model)

The send and receive states of `quic/state/StreamData.h` and the transitions of the
handlers in `quic/state/stream/StreamSendHandlers.cpp` and
`quic/state/stream/StreamReceiveHandlers.cpp` . The data
conditions a handler tests are the Boolean arguments of its event: `allDelivered` is
`allBytesTillFinAcked(stream) || allReliableDataDelivered`, `reliableDone` the
`minReliableSizeAcked` test of `sendRstAckSMHandler`, `allReceived` the
`isAllDataReceived(stream) || allDataTillReliableSizeReceived` test, and
`reliableReceived` the reliable-size test of `receiveRstStreamSMHandler`. "Invalid" is
the missing half of a unidirectional stream. Not modeled: local failures of the
application's own reset (`resetQuicStream` in `sendRstSMHandler`), the ACK bookkeeping of
`sendAckSMHandler` (`markAcked`, `updateAckedIntervals`; INTERNAL_ERROR on failure), and
the retired-ingress path (`maybeCloseRetiredIngress`).
-/

namespace Quic.Mvfst

attribute [local instance] Quic.Mvfst.decEqExcept

/-- mvfst's send-side stream states. -/
inductive StreamSendState where
  | Open | ResetSent | Closed | Invalid
  deriving DecidableEq, Repr

/-- The send-side events of the modeled handlers. -/
inductive SendEvent where
  /-- `sendStopSendingSMHandler`: a STOP_SENDING frame from the peer. -/
  | stopSending
  /-- `sendRstSMHandler`: the application resets the stream. Its error code and reliable
  size, and the handler's ResetSent checks on them, are outside this abstraction. -/
  | appReset
  /-- `sendAckSMHandler`: an acknowledged STREAM frame. -/
  | ack (allDelivered : Bool)
  /-- `sendRstAckSMHandler`: an acknowledged RESET_STREAM. -/
  | resetAck (reliableDone : Bool)
  deriving DecidableEq, Repr

/-- The send state after an event, or the connection error. -/
def sendTransition : StreamSendState → SendEvent → Except Code StreamSendState
  | .Invalid, _ => .error .STREAM_STATE_ERROR
  | .Open, .stopSending => .ok .Open
  | .Open, .appReset => .ok .ResetSent
  | .Open, .ack d => .ok (if d then .Closed else .Open)
  | .Open, .resetAck _ => .error .STREAM_STATE_ERROR
  | .ResetSent, .stopSending => .ok .ResetSent
  | .ResetSent, .appReset => .ok .ResetSent
  | .ResetSent, .ack d => .ok (if d then .Closed else .ResetSent)
  | .ResetSent, .resetAck r => .ok (if r then .Closed else .ResetSent)
  | .Closed, _ => .ok .Closed

/-- mvfst's receive-side stream states. -/
inductive StreamRecvState where
  | Open | Closed | Invalid
  deriving DecidableEq, Repr

/-- The receive-side events of the modeled handlers. -/
inductive RecvEvent where
  /-- `receiveReadStreamFrameSMHandler`; `allReceived` is tested after the data is
  buffered (the checks of `appendDataToReadBuffer` are the flow control model). -/
  | streamFrame (allReceived : Bool)
  /-- `receiveRstStreamSMHandler`: `reliableReceived` is its reliable-size test and
  `checks` the result of the `onResetQuicStream` call it makes in both Open and Closed
  (`Mvfst.onResetQuicStream` in the flow control model). -/
  | reset (reliableReceived : Bool) (checks : Except Code Unit)
  deriving DecidableEq, Repr

/-- The receive state after an event. In Closed, STREAM frames are dropped without
checks, and a reset still runs `onResetQuicStream`, whose error closes the connection. -/
def recvTransition : StreamRecvState → RecvEvent → Except Code StreamRecvState
  | .Invalid, _ => .error .STREAM_STATE_ERROR
  | .Open, .streamFrame a => .ok (if a then .Closed else .Open)
  | .Open, .reset r c =>
    match c with
    | .error e => .error e
    | .ok () => .ok (if r then .Closed else .Open)
  | .Closed, .streamFrame _ => .ok .Closed
  | .Closed, .reset _ c =>
    match c with
    | .error e => .error e
    | .ok () => .ok .Closed

end Quic.Mvfst
