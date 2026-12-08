/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Relation.Varint
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Relation.PacketNumber
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Relation.Ack

/-! RFC 9000 Appendix A.1 examples, Table 4 boundaries and mvfst cursor cases. -/

namespace QuicTest.Varint

attribute [local instance] Quic.Mvfst.decEqExcept

open Quic.Spec Quic.Mvfst

/-- Appendix A.1: the four sample encodings, plus the non-minimal 0x4025. -/
theorem rfc_examples :
    readVarint [0xc2, 0x19, 0x7c, 0x5e, 0xff, 0x14, 0xe8, 0x8c] = some (151288809941952652, []) ∧
    readVarint [0x9d, 0x7f, 0x3e, 0x7d] = some (494878333, []) ∧
    readVarint [0x7b, 0xbd] = some (15293, []) ∧
    readVarint [0x25] = some (37, []) ∧ readVarint [0x40, 0x25] = some (37, []) := by decide

theorem mvfst_rfc_examples :
    decodeQuicInteger [0xc2, 0x19, 0x7c, 0x5e, 0xff, 0x14, 0xe8, 0x8c] =
      some ((151288809941952652, 8), []) ∧
    decodeQuicInteger [0x9d, 0x7f, 0x3e, 0x7d] = some ((494878333, 4), []) ∧
    decodeQuicInteger [0x7b, 0xbd] = some ((15293, 2), []) ∧
    decodeQuicInteger [0x25] = some ((37, 1), []) ∧
    decodeQuicInteger [0x40, 0x25] = some ((37, 2), []) := by decide

/-- mvfst writes the A.1 samples back in their shortest form. -/
theorem mvfst_encodes_rfc_examples :
    encodeQuicInteger 151288809941952652 =
      .ok (8, [0xc2, 0x19, 0x7c, 0x5e, 0xff, 0x14, 0xe8, 0x8c]) ∧
    encodeQuicInteger 494878333 = .ok (4, [0x9d, 0x7f, 0x3e, 0x7d]) ∧
    encodeQuicInteger 15293 = .ok (2, [0x7b, 0xbd]) ∧
    encodeQuicInteger 37 = .ok (1, [0x25]) := by decide

/-- Table 4 row boundaries and the 2^62 limit. -/
theorem table4_boundaries :
    encodeQuicInteger 63 = .ok (1, [0x3f]) ∧ encodeQuicInteger 64 = .ok (2, [0x40, 0x40]) ∧
    encodeQuicInteger 16383 = .ok (2, [0x7f, 0xff]) ∧
    encodeQuicInteger 16384 = .ok (4, [0x80, 0x00, 0x40, 0x00]) ∧
    encodeQuicInteger 1073741823 = .ok (4, [0xbf, 0xff, 0xff, 0xff]) ∧
    encodeQuicInteger 1073741824 = .ok (8, [0xc0, 0, 0, 0, 0x40, 0, 0, 0]) ∧
    encodeQuicInteger 4611686018427387903 =
      .ok (8, [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]) ∧
    encodeQuicInteger 4611686018427387904 = .error .INTERNAL_ERROR ∧
    getQuicIntegerSize 4611686018427387903 = .ok 8 ∧
    getQuicIntegerSize 4611686018427387904 = .error .INTERNAL_ERROR := by decide

/-- Truncated input and the `atMost` bound leave the cursor unread. -/
theorem cursor_cases :
    decodeQuicInteger [] = none ∧ readVarint [] = none ∧
    decodeQuicInteger [0x7b] = none ∧ readVarint [0x7b] = none ∧
    decodeQuicInteger [0x7b, 0xbd, 0x25] = some ((15293, 2), [0x25]) ∧
    decodeQuicInteger [0x7b, 0xbd] 1 = none ∧ decodeQuicInteger [0x25] 1 = some ((37, 1), []) ∧
    decodeQuicInteger [0x25] 0 = none ∧ decodeQuicIntegerLength 0xc2 = 8 := by decide

/-- The fixed-size overload: a non-minimal length, a range `MVCHECK`, a bad size. -/
theorem sized_cases :
    encodeQuicIntegerSized 37 2 = .ok (.ok (2, [0x40, 0x25])) ∧
    encodeQuicIntegerSized 37 8 = .ok (.ok (8, [0xc0, 0, 0, 0, 0, 0, 0, 0x25])) ∧
    encodeQuicIntegerSized 64 1 = .error .checkFailed ∧
    encodeQuicIntegerSized 37 3 = .ok (.error .INTERNAL_ERROR) := by decide

end QuicTest.Varint
