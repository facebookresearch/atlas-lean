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
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Examples.Varint

/-! RFC 9204 instruction examples, static table boundaries, and the counterexamples for
divergences D5 and D12. -/

namespace ProxygenH3.Test

attribute [local instance] Quic.Mvfst.decEqExcept

/-- **D5.** An Insert Count Increment of `2^32 + 1` is applied as 1; §4.4.3 requires an error. -/
theorem d5_increment_wrap :
    Model.insertCountInc 10 5 4294967297 = .ok 6 ∧ Spec.insertCountInc 10 5 4294967297 = none := by decide

/-- §4.4.3: an increment of zero is an error. -/
theorem increment_zero : Model.insertCountInc 10 5 0 = .error .invalidAck ∧ Spec.insertCountInc 10 5 0 = none := by
  decide

/-- §4.3, §4.4, §4.5 dispatch on sample octets. -/
theorem dispatch_examples :
    Spec.encKind 0x3f = (.setCapacity, 5) ∧ Spec.encKind 0xc0 = (.insertNameRef, 6) ∧
    Spec.encKind 0x45 = (.insertLiteral, 5) ∧ Spec.encKind 0x01 = (.duplicate, 5) ∧
    Spec.decKind 0x81 = (.sectionAck, 7) ∧ Spec.decKind 0x41 = (.streamCancel, 6) ∧
    Spec.decKind 0x01 = (.insertCountInc, 6) ∧ Spec.lineKind 0xd1 = (.indexed, 6) ∧
    Spec.lineKind 0x10 = (.indexedPost, 4) ∧ Spec.lineKind 0x5f = (.literalNameRef, 4) ∧
    Spec.lineKind 0x23 = (.literalLiteral, 3) ∧ Spec.lineKind 0x07 = (.literalPostNameRef, 3) := by decide

/-- **D12.** Insert with Literal Name "X-A" stores "x-a" in Proxygen's table; §4.3.3 stores the
name as sent (and RFC 9114 §4.2 makes an uppercase field name malformed). -/
theorem d12_name_lowercased :
    (Model.encStep 64 ⟨⟨[], 0, 0, 64⟩, 0⟩
        (.insertLiteral [0x58, 0x2d, 0x41] [])).toOption.map (·.tbl.entries) =
      some [⟨[0x78, 0x2d, 0x61], []⟩] ∧
    (Spec.encStep 64 ⟨[], 0, 64⟩ (.insertLiteral [0x58, 0x2d, 0x41] [])).map
        (·.entries) = some [⟨[0x58, 0x2d, 0x41], []⟩] := by decide +kernel

/-- Appendix B.2: Set Dynamic Table Capacity 220, then Insert With Name Reference to static
entries 0 (`:authority`) and 1 (`:path`), leaves the same two entries in Proxygen's table
(106 octets) and in the RFC's. -/
theorem rfc9204_b2_static_inserts :
    (Model.encStep 220 ⟨⟨[], 0, 0, 0⟩, 0⟩ (.setCapacity 220) >>= fun t =>
      Model.encStep 220 t (.insertStatic 0 "www.example.com".toUTF8.toList) >>= fun t =>
      Model.encStep 220 t (.insertStatic 1 "/sample/path".toUTF8.toList)).toOption.map
        (fun t => (t.tbl.entries, t.tbl.bytes, t.insertCount)) =
      some ([⟨":path".toUTF8.toList, "/sample/path".toUTF8.toList⟩,
        ⟨":authority".toUTF8.toList, "www.example.com".toUTF8.toList⟩], 106, 2) ∧
    ((Spec.encStep 220 ⟨[], 0, 0⟩ (.setCapacity 220)).bind fun t =>
      (Spec.encStep 220 t (.insertStatic 0 "www.example.com".toUTF8.toList)).bind fun t =>
      Spec.encStep 220 t (.insertStatic 1 "/sample/path".toUTF8.toList)) =
      some ⟨[⟨":path".toUTF8.toList, "/sample/path".toUTF8.toList⟩,
        ⟨":authority".toUTF8.toList, "www.example.com".toUTF8.toList⟩], 2, 220⟩ := by
  decide +kernel

/-- §3.1: static index 98 is the last entry; index 99 is an error in Proxygen and in the RFC. -/
theorem static_index_bounds :
    Model.staticRef 98 = some ⟨"x-frame-options".toUTF8.toList, "sameorigin".toUTF8.toList⟩ ∧
    Spec.staticName 98 = some "x-frame-options".toUTF8.toList ∧
    Model.staticRef 99 = none ∧ Spec.staticName 99 = none := by
  decide +kernel

/-- §2.2.1: with room for one blocked stream, a second blocked section is an error. -/
theorem blocked_example :
    Model.admitSection 1 0 5 3 = .ok 1 ∧ Model.admitSection 1 1 5 3 = .error .tooManyBlocking ∧
    Spec.admitSection 1 1 5 3 = none ∧ Model.admitSection 1 1 3 3 = .ok 1 := by decide

end ProxygenH3.Test
