/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Spec.StreamStates
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Model.StreamStates

/-!
# mvfst stream state machines against RFC 9000 §3

mvfst keeps three sending states and two receiving states. Under the abstraction
`sendAbs` / `recvAbs`, every successful transition of the modeled handlers whose data
condition can hold in the RFC state ends in the start state or in a state the RFC reaches
from it in one (send) or up to two (receive) steps. The RFC events of those steps are not
matched to the mvfst event, and errors are not transitions. The terminal states stay
terminal, and frames for the missing half of a unidirectional stream are
STREAM_STATE_ERROR, as §19.4, §19.5 and §19.8 require.
-/

namespace Quic.Relation

attribute [local instance] Quic.Mvfst.decEqExcept

open Quic.Mvfst Quic.Spec

/-- The mvfst send state of an RFC send-part state. -/
def sendAbs : SendPart → StreamSendState
  | .ready | .send | .dataSent => .Open
  | .resetSent => .ResetSent
  | .dataRecvd | .resetRecvd => .Closed

/-- The mvfst receive state of an RFC receive-part state. -/
def recvAbs : RecvPart → StreamRecvState
  | .recv | .sizeKnown => .Open
  | .dataRecvd | .dataRead | .resetRecvd | .resetRead => .Closed

/-- Every RFC send-part state. -/
def SendPart.all : List SendPart := [.ready, .send, .dataSent, .dataRecvd, .resetSent, .resetRecvd]
/-- Every RFC send-side event. -/
def Spec.SendEvent.all : List Spec.SendEvent :=
  [.sendData, .retransmit, .sendFin, .sendReset, .recvAllAcks, .recvResetAck]
/-- Every modeled mvfst send event. -/
def Mvfst.SendEvent.all : List Mvfst.SendEvent :=
  [.stopSending, .appReset, .ack false, .ack true, .resetAck false, .resetAck true]
/-- Every RFC receive-part state. -/
def RecvPart.all : List RecvPart := [.recv, .sizeKnown, .dataRecvd, .dataRead, .resetRecvd, .resetRead]
/-- Every RFC receive-side event. -/
def Spec.RecvEvent.all : List Spec.RecvEvent := [.recvFin, .recvAllData, .recvReset, .appReadAll, .appReadReset]
/-- The mvfst receive events the transition theorems enumerate. -/
def Mvfst.RecvEvent.all : List Mvfst.RecvEvent :=
  [.streamFrame false, .streamFrame true, .reset false (.ok ()), .reset true (.ok ()),
   .reset false (.error .FINAL_SIZE_ERROR), .reset true (.error .FINAL_SIZE_ERROR),
   .reset true (.error .STREAM_STATE_ERROR), .reset true (.error .FLOW_CONTROL_ERROR)]

/-- The data condition of an mvfst send event can hold in RFC state `r`: everything
through the FIN is acknowledged only after the FIN was sent (Data Sent, or Reset Sent
after it), and a RESET_STREAM is acknowledged only after it was sent. -/
def sendGuard (r : SendPart) : Mvfst.SendEvent → Bool
  | .ack true => r == .dataSent || r == .resetSent
  | .resetAck _ => r == .resetSent
  | _ => true

/-- A RESET_STREAM (no reliable size) closes the receiving part at once, and all data is
received only after a FIN arrived or with it. -/
def recvGuard (_r : RecvPart) : Mvfst.RecvEvent → Bool
  | .reset false _ => false
  | _ => true

/-- One RFC sending step from `r` reaches a state abstracting to `s`. -/
def sendStepTo (r : SendPart) (s : StreamSendState) : Bool :=
  Spec.SendEvent.all.any fun ev => match sendStep r ev with
    | some r' => sendAbs r' == s
    | none => false

/-- One or two RFC receiving steps from `r` reach a state abstracting to `s`. -/
def recvStepsTo (r : RecvPart) (s : StreamRecvState) : Bool :=
  Spec.RecvEvent.all.any fun ev => match recvStep r ev with
    | some r' => recvAbs r' == s || Spec.RecvEvent.all.any fun ev' => match recvStep r' ev' with
      | some r'' => recvAbs r'' == s
      | none => false
    | none => false

/-- An mvfst send transition from `r`'s abstraction stutters or is an RFC step. -/
def sendRefines (r : SendPart) (e : Mvfst.SendEvent) : Bool :=
  match sendTransition (sendAbs r) e with
  | .ok s => s == sendAbs r || sendStepTo r s
  | .error _ => true

/-- An mvfst receive transition from `r`'s abstraction stutters or is one or two RFC
steps. -/
def recvRefines (r : RecvPart) (e : Mvfst.RecvEvent) : Bool :=
  match recvTransition (recvAbs r) e with
  | .ok s => s == recvAbs r || recvStepsTo r s
  | .error _ => true

/-- Every successful transition of the four modeled send handlers from an RFC state's
abstraction, under a data condition that can hold there, stays in place or ends in a
state one RFC step reaches. -/
theorem send_refines : ∀ r ∈ SendPart.all, ∀ e ∈ Mvfst.SendEvent.all,
    sendGuard r e = true → sendRefines r e = true := by
  decide

/-- Every successful receive transition likewise stays in place or ends in a state one
or two RFC steps reach (the steps' events are not matched to the mvfst event), for every
event except a RESET_STREAM_AT that keeps reliable data (`.reset false`, no RFC 9000
counterpart). A reset whose `onResetQuicStream` checks fail is a connection error, not a
transition. -/
theorem recv_refines : ∀ r ∈ RecvPart.all, ∀ e ∈ Mvfst.RecvEvent.all,
    recvGuard r e = true → recvRefines r e = true := by
  decide

/-- An mvfst error from a valid state happens only where the RFC state allows no such
event: an acknowledged RESET_STREAM while mvfst is Open (after successful ACK bookkeeping,
which the model does not include). -/
theorem send_errors : ∀ r ∈ SendPart.all, ∀ e ∈ Mvfst.SendEvent.all,
    (sendTransition (sendAbs r) e).toBool = false → sendGuard r e = false := by
  decide

/-- Closed stays Closed (on the receive side: under STREAM frames, which are dropped,
and under resets whose `onResetQuicStream` checks pass), and the RFC's terminal states
have no outgoing transitions. -/
theorem terminal_absorbing :
    (∀ e ∈ Mvfst.SendEvent.all, sendTransition .Closed e = .ok .Closed) ∧
    (∀ a, recvTransition .Closed (.streamFrame a) = .ok .Closed) ∧
    (∀ r, recvTransition .Closed (.reset r (.ok ())) = .ok .Closed) ∧
    (∀ ev ∈ Spec.SendEvent.all, sendStep .dataRecvd ev = none ∧ sendStep .resetRecvd ev = none) ∧
    (∀ ev ∈ Spec.RecvEvent.all, recvStep .dataRead ev = none ∧ recvStep .resetRead ev = none) := by
  decide

/-- §19.5: STOP_SENDING for a receive-only stream; §19.8, §19.4: STREAM and RESET_STREAM
for a send-only stream. All are STREAM_STATE_ERROR. -/
theorem wrong_direction :
    sendTransition .Invalid .stopSending = .error .STREAM_STATE_ERROR ∧
    (∀ a, recvTransition .Invalid (.streamFrame a) = .error .STREAM_STATE_ERROR) ∧
    (∀ r c, recvTransition .Invalid (.reset r c) = .error .STREAM_STATE_ERROR) :=
  ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- §3.5 requires a RESET_STREAM in reply to STOP_SENDING in "Ready" or "Send"; mvfst's
transport leaves the stream Open and reports the frame to the application
(`onStopSending`), which decides whether to reset. -/
theorem stopSending_delegated : sendTransition .Open .stopSending = .ok .Open := rfl

end Quic.Relation
