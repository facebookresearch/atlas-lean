/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Spec.Varint
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Spec.Ric
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Spec.Table
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Varint
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Ric
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Table
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Relation.Varint
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Relation.Ric
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Relation.Table
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Spec.Instr
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Instr
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Relation.Instr
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Spec.Frame
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Frame
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Relation.Frame
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Spec.Capsule
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Capsule
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Relation.Capsule
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Spec.Datagram
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Datagram
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Relation.Datagram
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Spec.Bhttp
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Bhttp
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Relation.Bhttp

/-! RFC 9000 Appendix A.1 examples for the QUIC integer decoder. -/

namespace ProxygenH3.Test

attribute [local instance] Quic.Mvfst.decEqExcept

theorem rfc9000_a1_spec :
    Spec.varint [0xc2, 0x19, 0x7c, 0x5e, 0xff, 0x14, 0xe8, 0x8c] = some (151288809941952652, 8) ∧
    Spec.varint [0x9d, 0x7f, 0x3e, 0x7d] = some (494878333, 4) ∧
    Spec.varint [0x7b, 0xbd] = some (15293, 2) ∧
    Spec.varint [0x25] = some (37, 1) ∧
    Spec.varint [0x40, 0x25] = some (37, 2) := by decide

theorem rfc9000_a1_model :
    Model.decodeQuicInteger [0xc2, 0x19, 0x7c, 0x5e, 0xff, 0x14, 0xe8, 0x8c] 8 =
      some (151288809941952652, 8) ∧
    Model.decodeQuicInteger [0x9d, 0x7f, 0x3e, 0x7d] 8 = some (494878333, 4) ∧
    Model.decodeQuicInteger [0x7b, 0xbd] 8 = some (15293, 2) ∧
    Model.decodeQuicInteger [0x25] 8 = some (37, 1) ∧
    Model.decodeQuicInteger [0x40, 0x25] 8 = some (37, 2) := by decide

/-- Truncated integers and an exhausted `atMost` budget decode to nothing. -/
theorem varint_boundaries :
    Spec.varint [0xc2, 0x19] = none ∧ Model.decodeQuicInteger [0xc2, 0x19] 8 = none ∧
    Model.decodeQuicInteger [0x7b, 0xbd] 1 = none ∧ Model.decodeQuicInteger [0x25] 0 = none ∧
    Model.decodeQuicInteger [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] 8 =
      some (4611686018427387903, 8) := by decide

end ProxygenH3.Test
