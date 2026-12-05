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

/-! RFC 9000 §4 flow control and final size: retransmitted FINs, final size changes,
limits, and the RESET_STREAM error code. -/

namespace QuicWireTest.FlowControl

attribute [local instance] Quic.Mvfst.decEqExcept

open Quic.Spec Quic.Mvfst Quic.Relation

/-- A stream whose final size 10 is known, with stream limit 100, connection count 10
and connection limit 50. -/
theorem fin_retransmitted :
    appendStreamData ⟨some 10, 10⟩ 100 10 50 7 3 true = .ok (⟨some 10, 10⟩, 10) ∧
      receiveStream ⟨10, some 10⟩ 10 100 50 7 3 true = .ok (⟨10, some 10⟩, 10) := by decide

/-- §4.5: a FIN at 11 changes the final size; data past it is also an error. -/
theorem final_size_changes :
    appendStreamData ⟨some 10, 10⟩ 100 10 50 8 3 true = .error .FINAL_SIZE_ERROR ∧
      receiveStream ⟨10, some 10⟩ 10 100 50 8 3 true = .error [.FINAL_SIZE_ERROR] ∧
      appendStreamData ⟨some 10, 10⟩ 100 10 50 9 2 false = .error .FINAL_SIZE_ERROR ∧
      receiveStream ⟨10, some 10⟩ 10 100 50 9 2 false = .error [.FINAL_SIZE_ERROR] := by decide

/-- A FIN below data already received. -/
theorem fin_below_received :
    appendStreamData ⟨none, 20⟩ 100 20 50 0 10 true = .error .FINAL_SIZE_ERROR ∧
      receiveStream ⟨20, none⟩ 20 100 50 0 10 true = .error [.FINAL_SIZE_ERROR] := by decide

/-- §4.1: one byte past the stream limit, and one byte past the connection limit. -/
theorem limits :
    appendStreamData ⟨none, 0⟩ 100 0 50 100 1 false = .error .FLOW_CONTROL_ERROR ∧
      receiveStream ⟨0, none⟩ 0 100 50 100 1 false = .error [.FLOW_CONTROL_ERROR] ∧
      appendStreamData ⟨none, 0⟩ 100 40 50 0 11 false = .error .FLOW_CONTROL_ERROR ∧
      receiveStream ⟨0, none⟩ 40 100 50 0 11 false = .error [.FLOW_CONTROL_ERROR] ∧
      appendStreamData ⟨none, 0⟩ 100 40 50 0 10 false = .ok (⟨none, 10⟩, 50) := by decide

/-- An empty STREAM frame without FIN carries nothing, even past the limits. -/
theorem empty_frame :
    appendStreamData ⟨none, 0⟩ 100 0 50 1000 0 false = .ok (⟨none, 0⟩, 0) ∧
      receiveStream ⟨0, none⟩ 0 100 50 1000 0 false = .ok (⟨0, none⟩, 0) := by decide

/-- §4.5: RESET_STREAM with Final Size 12 after a FIN at 10 SHOULD be FINAL_SIZE_ERROR;
mvfst closes with STREAM_STATE_ERROR. The same Final Size is accepted, and the final
size counts against connection flow control. -/
theorem reset_final_size :
    onResetQuicStream ⟨some 10, 10⟩ 0 100 10 50 12 = .error .STREAM_STATE_ERROR ∧
      receiveReset ⟨10, some 10⟩ 10 100 50 12 = .error [.FINAL_SIZE_ERROR] ∧
      onResetQuicStream ⟨some 10, 10⟩ 0 100 10 50 10 = .ok (⟨some 10, 10⟩, 10) ∧
      onResetQuicStream ⟨none, 5⟩ 0 100 5 50 30 = .ok (⟨some 30, 30⟩, 30) ∧
      receiveReset ⟨5, none⟩ 5 100 50 30 = .ok (⟨30, some 30⟩, 30) ∧
      onResetQuicStream ⟨none, 5⟩ 0 100 45 50 30 = .error .FLOW_CONTROL_ERROR := by decide

/-- §4.1: MAX_DATA 70 then 60 leaves the limit at 70. -/
theorem window_monotone :
    handleConnWindowUpdate (handleConnWindowUpdate 50 70) 60 = 70 ∧
      handleStreamWindowUpdate .ResetSent 50 70 = 50 := by decide

/-- The advertised limit saturates at 2^62 - 1. -/
theorem maxData_saturates :
    generateMaxData (2 ^ 62 - 10) 100 0 = 2 ^ 62 - 1 ∧ generateMaxData 1000 500 1200 = 1500 := by
  decide

/-- The crypto buffer check is relative to the read offset: with the read offset at
2^62 - 1, a frame ending at 2^62 passes it. -/
theorem crypto_bound_needs_read_offset :
    cryptoBufferCheck (2 ^ 62 - 1) (2 ^ 62 - 1) 1 = .ok () := by decide

end QuicWireTest.FlowControl
