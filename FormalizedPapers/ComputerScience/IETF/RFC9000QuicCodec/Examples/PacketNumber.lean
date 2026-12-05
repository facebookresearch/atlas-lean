/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Relation.Varint
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Relation.PacketNumber
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Relation.Ack

/-! RFC 9000 Appendix A.2/A.3 examples, erratum 9281 boundaries and counterexamples. -/

namespace QuicTest.PacketNumber

attribute [local instance] Quic.Mvfst.decEqExcept

open Quic.Spec Quic.Mvfst Quic.Relation

/-- Appendix A.2: acked 0xabe8b3; 0xac5c02 needs 16 bits and 0xace8fe needs 24. -/
theorem rfc_encode_examples :
    encodedLength (0xac5c02 - 0xabe8b3) = 2 ∧ encodedLength (0xace8fe - 0xabe8b3) = 3 ∧
    encodePacketNumber 0xac5c02 0xabe8b3 = .ok ⟨0x5c02, 2⟩ ∧
    encodePacketNumber 0xace8fe 0xabe8b3 = .ok ⟨0xace8fe, 3⟩ := by decide

/-- Appendix A.3: largest 0xa82f30ea and 16-bit 0x9b32 decode to 0xa82f9b32. -/
theorem rfc_decode_example :
    Quic.Spec.decodePacketNumber 0xa82f30ea 0x9b32 16 = 0xa82f9b32 ∧
    Quic.Mvfst.decodePacketNumber 0x9b32 2 (0xa82f30ea + 1) = .ok 0xa82f9b32 ∧
    parsePacketNumber 0x41 [0x9b, 0x32, 0, 0] (0xa82f30ea + 1) = .ok (0xa82f9b32, 2) := by
  decide

/-- The window theorem's hypotheses hold on the A.3 example. -/
theorem window_example : Quic.Spec.decodePacketNumber 0xa82f30ea 0x9b32 16 = 0xa82f9b32 :=
  decodePacketNumber_eq_of_window _ _ _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- Erratum 9281: at 2^7, 2^15 and 2^23 unacknowledged packets the uncorrected A.2 gives
exactly twice the range; mvfst and the corrected text add a byte. 2^31 has no 4-byte
encoding and aborts. -/
theorem erratum_boundaries :
    encodePacketNumber 127 0 = .ok ⟨127, 1⟩ ∧ encodePacketNumber 128 0 = .ok ⟨128, 2⟩ ∧
    encodedLength 127 = 1 ∧ encodedLength 128 = 2 ∧ encodedLength 32768 = 3 ∧
    encodedLength 8388608 = 4 ∧ encodedLength 2147483648 = 5 ∧
    (encodePacketNumber 2147483647 0).map (·.length) = .ok 4 ∧
    encodePacketNumber 2147483648 0 = .error .checkFailed := by decide

/-- The decoder tie, for a one-byte field: A.3 returns 256, mvfst 0; both are 128 away. -/
theorem decode_tie_one_byte :
    Quic.Mvfst.decodePacketNumber 0 1 128 = .ok 0 ∧ Quic.Spec.decodePacketNumber 127 0 8 = 256 := by
  decide

/-- With no packet received yet the field is the full packet number. -/
theorem decode_first_packet : Quic.Mvfst.decodePacketNumber 5 1 0 = .ok 5 := by decide

/-- Past the last packet number (§12.3) both A.3 and mvfst return 2^62, outside the range;
mvfst has no receive-side check. Reaching it needs a peer that sent 2^62 - 1. -/
theorem decode_past_max :
    Quic.Mvfst.decodePacketNumber 0 1 4611686018427387904 = .ok 4611686018427387904 ∧
    Quic.Spec.decodePacketNumber 4611686018427387903 0 8 = 4611686018427387904 := by decide

/-- `getPacketNumberEncodingBase`: no acknowledgment gives 0; the reordering headroom can
pull the base below the largest acknowledged. A threshold of 2^30 would make the base
distance 2^31 and abort the encoder although the largest acknowledged is one below; the
field's only production writer copies a `uint16_t`, so production thresholds stay below 2^16. -/
theorem encoding_base_cases :
    getPacketNumberEncodingBase none 3 105 = 0 ∧
    getPacketNumberEncodingBase (some 100) 3 105 = 99 ∧
    getPacketNumberEncodingBase (some 2147483652) 1073741824 2147483653 = 5 ∧
    encodePacketNumber 2147483653 5 = .error .checkFailed := by decide

/-- Before any acknowledgment A.2 counts `full_pn + 1` packets; mvfst measures from base 0
and sends 127 in one byte where the corrected A.2 picks two. Both send the full number. -/
theorem no_ack_sample_length :
    encodedLength (numUnacked 127 none) = 2 ∧
    encodePacketNumber 127 (getPacketNumberEncodingBase none 3 127) = .ok ⟨127, 1⟩ := by
  decide

end QuicTest.PacketNumber
