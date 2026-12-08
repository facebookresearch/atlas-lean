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

/-! RFC 9000 §3 stream states: a stream's life in both machines. -/

namespace QuicWireTest.StreamStates

attribute [local instance] Quic.Mvfst.decEqExcept

open Quic.Spec Quic.Mvfst Quic.Relation

/-- Send, FIN, all acknowledged: Ready → Send → Data Sent → Data Recvd, and mvfst Open →
Closed. -/
theorem send_lifecycle :
    (sendStep .ready .sendData >>= (sendStep · .sendFin) >>= (sendStep · .recvAllAcks)) =
        some .dataRecvd ∧
      (sendTransition .Open (.ack false) >>= (sendTransition · (.ack true))) = .ok .Closed := by
  decide

/-- Reset after FIN, then all data acknowledged: §13.3 reaches Data Recvd; mvfst Closed. -/
theorem reset_after_fin :
    (sendStep .dataSent .sendReset >>= (sendStep · .recvAllAcks)) = some .dataRecvd ∧
      (sendTransition .Open .appReset >>= (sendTransition · (.ack true))) = .ok .Closed := by
  decide

/-- An acknowledged RESET_STREAM while mvfst's send side is Open is a STREAM_STATE_ERROR;
the RFC has no such event from Ready, Send or Data Sent. -/
theorem resetAck_while_open :
    sendTransition .Open (.resetAck true) = .error .STREAM_STATE_ERROR ∧
      sendStep .send .recvResetAck = none := by decide

/-- A RESET_STREAM on a Closed receiving part still runs mvfst's final-size checks: a
changed final size closes the connection (STREAM_STATE_ERROR, C1), a consistent one
leaves the state Closed. -/
theorem reset_on_closed :
    recvTransition .Closed (.reset true (onResetQuicStream ⟨some 10, 10⟩ 11 100 10 50 12 |>.map
        (fun _ => ()))) = .error .STREAM_STATE_ERROR ∧
      recvTransition .Closed (.reset true (onResetQuicStream ⟨some 10, 10⟩ 11 100 10 50 10 |>.map
        (fun _ => ()))) = .ok .Closed := by decide

end QuicWireTest.StreamStates
