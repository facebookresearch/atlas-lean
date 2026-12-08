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

/-! RFC 9000 §12.4 Table 3 cells, as mvfst's server and client apply them. -/

namespace QuicWireTest.PacketTypes

attribute [local instance] Quic.Mvfst.decEqExcept

open Quic Quic.Spec Quic.Mvfst Quic.Relation

/-- STREAM (0x08) is 0-RTT and 1-RTT only; ACK (0x02) is never in 0-RTT; PATH_RESPONSE
(0x1b) is 1-RTT only; HANDSHAKE_DONE (0x1e) is 1-RTT only; RETIRE_CONNECTION_ID (0x19) is
1-RTT only (erratum 7365). -/
theorem table3_cells :
    permitted 0x08 .initial = some false ∧ permitted 0x08 .zeroRtt = some true ∧
      permitted 0x02 .zeroRtt = some false ∧ permitted 0x02 .handshake = some true ∧
      permitted 0x1b .zeroRtt = some false ∧ permitted 0x1e .zeroRtt = some false ∧
      permitted 0x19 .zeroRtt = some false ∧ permitted 0x19 .oneRtt = some true := by decide

/-- mvfst's server rejects RETIRE_CONNECTION_ID in 0-RTT, as erratum 7365 requires. -/
theorem retireConnectionId_zeroRtt :
    (frameVariant 0x19).map (serverRejects · .zeroRtt) = some true := by decide

/-- The server rejects STREAM in an Initial packet and ACK in 0-RTT; the client rejects
STREAM in a Handshake packet. -/
theorem enforced :
    (frameVariant 0x08).map (serverRejects · .initial) = some true ∧
      (frameVariant 0x02).map (serverRejects · .zeroRtt) = some true ∧
      (frameVariant 0x08).map (clientRejects · .handshake) = some true := by decide

/-- §12.4: CONNECTION_CLOSE of type 0x1d is not allowed in Initial or Handshake
packets; both of mvfst's sides accept it there. -/
theorem appClose_early :
    permitted 0x1d .initial = some false ∧
      (frameVariant 0x1d).map (serverRejects · .initial) = some false ∧
      (frameVariant 0x1d).map (clientRejects · .handshake) = some false := by decide

/-- An unknown frame type (0x3f) is FRAME_ENCODING_ERROR; STREAM (0x08) is known. -/
theorem unknown_frame_type :
    parseFrameType 0x3f = .error .FRAME_ENCODING_ERROR ∧
      parseFrameType 0x08 = .ok .readStream := by decide

end QuicWireTest.PacketTypes
