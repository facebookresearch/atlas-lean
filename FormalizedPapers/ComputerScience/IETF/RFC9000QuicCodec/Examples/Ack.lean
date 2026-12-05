/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Relation.Varint
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Relation.PacketNumber
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Relation.Ack

/-! RFC 9000 §19.3 ACK frames: ranges, underflow boundaries, the count check and delays. -/

namespace QuicTest.Ack

attribute [local instance] Quic.Mvfst.decEqExcept

open Quic.Spec Quic.Mvfst Quic.Relation

/-- Largest 100, delay 0, two ranges, first range 5, (gap 1, length 3), (gap 0, length 0). -/
theorem three_ranges :
    parseAckFrame [0x40, 100, 0, 2, 5, 1, 3, 0, 0] = some (⟨100, 0, 5, [(1, 3), (0, 0)]⟩, []) ∧
    ackFrameRanges ⟨100, 0, 5, [(1, 3), (0, 0)]⟩ = some [(95, 100), (89, 92), (87, 87)] ∧
    decodeAckFrame [0x40, 100, 0, 2, 5, 1, 3, 0, 0] false 3 =
      .ok (⟨100, 0, [⟨95, 100⟩, ⟨89, 92⟩, ⟨87, 87⟩]⟩, []) := by decide

/-- A range ending exactly at packet 0 is accepted; one packet lower is rejected. -/
theorem zero_boundary :
    decodeAckFrame [5, 0, 1, 0, 3, 0] false 3 = .ok (⟨5, 0, [⟨5, 5⟩, ⟨0, 0⟩]⟩, []) ∧
    ackFrameRanges ⟨5, 0, 0, [(3, 0)]⟩ = some [(5, 5), (0, 0)] ∧
    decodeAckFrame [5, 0, 1, 0, 4, 0] false 3 = .error .FRAME_ENCODING_ERROR ∧
    ackFrameRanges ⟨5, 0, 0, [(4, 0)]⟩ = none ∧
    decodeAckFrame [5, 0, 1, 0, 0, 4] false 3 = .error .FRAME_ENCODING_ERROR ∧
    ackFrameRanges ⟨5, 0, 0, [(0, 4)]⟩ = none ∧
    decodeAckFrame [5, 0, 0, 6] false 3 = .error .FRAME_ENCODING_ERROR ∧
    ackFrameRanges ⟨5, 0, 6, []⟩ = none := by decide

/-- The count check rejects three ranges with one byte left; one range with two bytes
passes it and then fails on the missing length. -/
theorem count_check :
    decodeAckFrame [5, 0, 3, 1] false 3 = .error .FRAME_ENCODING_ERROR ∧
    parseAckFrame [5, 0, 3, 1] = none ∧
    decodeAckFrame [5, 0, 1, 0, 1] false 3 = .error .FRAME_ENCODING_ERROR ∧
    parseAckFrame [5, 0, 1, 0, 1] = none := by decide

/-- Long headers use exponent 3; 2^28 · 8 µs exceeds 1000 s and is clamped to 0. -/
theorem delays :
    decodeAckFrame [5, 1, 0, 0] true 0 = .ok (⟨5, 8, [⟨5, 5⟩]⟩, []) ∧
    decodeAckFrame [5, 1, 0, 0] false 0 = .ok (⟨5, 1, [⟨5, 5⟩]⟩, []) ∧
    decodeAckFrame [5, 0x90, 0, 0, 0, 0, 0] false 3 = .ok (⟨5, 0, [⟨5, 5⟩]⟩, []) := by decide

/-- The exponent choice changes acceptance: ACK Delay 2^61 passes with the peer's exponent
0 (and is clamped to 0) but overflows with the long-header exponent 3. -/
theorem long_header_exponent :
    decodeAckFrame [5, 0xE0, 0, 0, 0, 0, 0, 0, 0, 0, 0] false 0 = .ok (⟨5, 0, [⟨5, 5⟩]⟩, []) ∧
    decodeAckFrame [5, 0xE0, 0, 0, 0, 0, 0, 0, 0, 0, 0] true 0 = .error .FRAME_ENCODING_ERROR := by
  decide

end QuicTest.Ack
