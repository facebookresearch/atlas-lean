/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# RFC 9000 §3: stream states

Figure 2 (sending part) and Figure 3 (receiving part) as transition functions over the
events that move a stream. Two edges come from the text rather than the figures:
§13.3 lets a sender reach "Data Recvd" from "Reset Sent" once all stream data is
acknowledged ("either the 'Reset Recvd' or 'Data Recvd' state is reached"), and §3.2
lets "Data Recvd" and "Reset Recvd" go to each other (both marked optional in
Figure 3). A STREAM frame whose FIN is in the first frame sent moves "Ready" through
"Send" to "Data Sent" at once.
-/

namespace Quic.Spec

/-- The states of a stream's sending part (§3.1, Figure 2). -/
inductive SendPart where
  | ready | send | dataSent | dataRecvd | resetSent | resetRecvd
  deriving DecidableEq, Repr

/-- The events of Figure 2. -/
inductive SendEvent where
  /-- Send STREAM or STREAM_DATA_BLOCKED without FIN. -/
  | sendData
  /-- Send stream data again (§3.1: in "Data Sent" the endpoint only retransmits stream
  data; §13.3). -/
  | retransmit
  /-- Send STREAM with FIN. -/
  | sendFin
  /-- Send RESET_STREAM (the application abandons the stream, or STOP_SENDING arrived). -/
  | sendReset
  /-- All stream data, through the FIN, is acknowledged. -/
  | recvAllAcks
  /-- The packet carrying RESET_STREAM is acknowledged. -/
  | recvResetAck
  deriving DecidableEq, Repr

/-- Figure 2 with the §13.3 edge. -/
def sendStep : SendPart → SendEvent → Option SendPart
  | .ready, .sendData => some .send
  | .ready, .sendFin => some .dataSent
  | .ready, .sendReset => some .resetSent
  | .send, .sendData => some .send
  | .send, .retransmit => some .send
  | .send, .sendFin => some .dataSent
  | .dataSent, .retransmit => some .dataSent
  | .send, .sendReset => some .resetSent
  | .dataSent, .sendReset => some .resetSent
  | .dataSent, .recvAllAcks => some .dataRecvd
  | .resetSent, .recvResetAck => some .resetRecvd
  | .resetSent, .recvAllAcks => some .dataRecvd
  | _, _ => none

/-- The terminal sending states. -/
def SendPart.terminal : SendPart → Bool
  | .dataRecvd | .resetRecvd => true
  | _ => false

/-- The states of a stream's receiving part (§3.2, Figure 3). -/
inductive RecvPart where
  | recv | sizeKnown | dataRecvd | dataRead | resetRecvd | resetRead
  deriving DecidableEq, Repr

/-- The events of Figure 3. -/
inductive RecvEvent where
  /-- STREAM with FIN (the final size becomes known). -/
  | recvFin
  /-- All data up to the final size has arrived. -/
  | recvAllData
  | recvReset
  | appReadAll
  | appReadReset
  deriving DecidableEq, Repr

/-- Figure 3 with its two optional edges (Data Recvd to Reset Recvd on a reset, Reset Recvd
to Data Recvd when all data arrives). §3.2 lets an implementation take or skip them;
`recvStep` lists the transitions an implementation may take, and staying in place is
always a stutter. -/
def recvStep : RecvPart → RecvEvent → Option RecvPart
  | .recv, .recvFin => some .sizeKnown
  | .recv, .recvReset => some .resetRecvd
  | .sizeKnown, .recvAllData => some .dataRecvd
  | .sizeKnown, .recvReset => some .resetRecvd
  | .dataRecvd, .appReadAll => some .dataRead
  | .dataRecvd, .recvReset => some .resetRecvd
  | .resetRecvd, .recvAllData => some .dataRecvd
  | .resetRecvd, .appReadReset => some .resetRead
  | _, _ => none

end Quic.Spec
