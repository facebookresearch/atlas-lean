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

/-! RFC 9204 examples, boundaries, counterexamples for divergences D1-D4, D11, D13 and D16, and
the D15 source observation. -/

namespace ProxygenH3.Test

attribute [local instance] Quic.Mvfst.decEqExcept

/-- §4.5.1.1: with a 100-octet table, Required Insert Count is encoded modulo 6; after 10
inserts, the encoded value 4 means 9. -/
theorem rfc9204_ric_example :
    Spec.decodeRic (100 / 32) 10 4 = some 9 ∧ Spec.encodeRic (100 / 32) 9 = 4 ∧
    Model.decodeRic 100 10 4 = .ok 9 := by decide

/-- §4.5.1.2: Required Insert Count 9, Sign 1 and Delta Base 2 give Base 6. -/
theorem rfc9204_base_example :
    Spec.decodeBase 9 true 2 = some 6 ∧ Model.decodeBase 9 true 2 = .ok 6 := by decide

/-- Encoded values above `2 * MaxEntries`, or any nonzero value with no dynamic table, are
errors; Sign 1 with Delta Base at least the Required Insert Count is an error. -/
theorem ric_boundaries :
    Spec.decodeRic 3 10 7 = none ∧ Model.decodeRic 100 10 7 = .error .invalidIndex ∧
    Spec.decodeRic 0 0 1 = none ∧ Model.decodeRic 0 0 1 = .error .invalidIndex ∧
    Spec.decodeBase 9 true 9 = none ∧ Model.decodeBase 9 true 9 = .error .invalidIndex ∧
    Model.decodeBase 9 false 4294967286 = .error .invalidIndex := by decide

/-- `prefix_roundtrip` needs its §4.5.1.1 window: with MaxEntries 1 (a 32-octet table),
Required Insert Count 2 is encoded as 1, which a decoder that has seen no inserts reads as 0. -/
theorem prefix_window_needed :
    (Model.encodePrefix 32 2 2).1 = 1 ∧ Model.decodeRic 32 0 1 = .ok 0 := by decide

/-- §4.5.1.2: with Required Insert Count 0, Proxygen sends Sign 0 and Delta Base 0 for any Base,
here Base 1, and the decoder reads Base 0; a field section without dynamic references can use any
Base. -/
theorem ric_zero_prefix :
    Model.encodePrefix 100 0 1 = (0, false, 0) ∧ Spec.decodeBase 0 false 0 = some 0 ∧
    Model.decodeBase 0 false 0 = .ok 0 := by decide

/-- **D11.** Required Insert Count 0, Sign 0 and Delta Base `2^32 - 1` give Base `2^32 - 1`, which
§4.5.1.2 allows for a field section without dynamic references; Proxygen rejects it. -/
theorem d11_base_limit :
    Spec.decodeBase 0 false 4294967295 = some 4294967295 ∧
    Model.decodeBase 0 false 4294967295 = .error .invalidIndex := by decide

/-- **D13.** With MaxEntries 2 and `2^32 - 1` inserts, encoded value 1 reconstructs to `2^32`;
§4.5.1.1 accepts it, and Proxygen, whose insert count is a `uint32_t`, rejects it. -/
theorem d13_ric_limit :
    Spec.decodeRic 2 4294967295 1 = some 4294967296 ∧
    Model.decodeRic 64 4294967295 1 = .error .invalidIndex := by decide

/-- **D15**, a source observation outside the proved bounds. When a header's name and value
lengths sum to `2^32 - 32`, `HPACKHeader::bytes()` wraps to 0 in `uint32_t`, so
`QPACKHeaderTable::add` inserts it into an empty table of capacity 0; §3.2.2 requires an error,
since its size is `2^32`. `qadd_spec` assumes `h.size < 2^32`. Whether string decoding, which is
not modeled, can deliver such a header is open. -/
theorem d15_size_wrap (h : Header) (hl : h.name.length + h.value.length = 2 ^ 32 - 32) :
    Model.bytes32 h = 0 ∧ (Model.qadd h ⟨⟨[], 0, 0, 0⟩, 0⟩).2 = true ∧
    Spec.qinsert ⟨[], 0, 0⟩ h = none := by
  have hb : Model.bytes32 h = 0 := by
    simp only [Model.bytes32, Model.headerBytes, hl]; decide
  refine ⟨hb, ?_, ?_⟩
  · simp [Model.qadd, Model.addQ, hb]
  · simp [Spec.qinsert, Header.size]

/-- **D16.** Proxygen stops inserting at insert count `2^32 - 1`, where its `uint32_t`
`insertCount_` would wrap: an entry of size 32 that fits an empty 32-octet table is refused by
`QPACKHeaderTable::add`, so the Insert with Literal Name that carries it fails with
INSERT_TOO_LARGE, while §3.2.2 and §4.3.3 insert it and the RFC's insert count reaches `2^32`. -/
theorem d16_insert_count_ceiling :
    (Model.qadd ⟨[], []⟩ ⟨⟨[], 0, 0, 32⟩, 0xFFFFFFFF⟩).2 = false ∧
    Spec.qinsert ⟨[], 4294967295, 32⟩ ⟨[], []⟩ = some ⟨[⟨[], []⟩], 4294967296, 32⟩ ∧
    Model.encStep 32 ⟨⟨[], 0, 0, 32⟩, 0xFFFFFFFF⟩ (.insertLiteral [] []) = .error .insertTooLarge ∧
    Spec.encStep 32 ⟨[], 4294967295, 32⟩ (.insertLiteral [] []) =
      some ⟨[⟨[], []⟩], 4294967296, 32⟩ := by
  decide +kernel

/-- **D1.** After no inserts, encoded value 1 with a 100-octet table decodes to 0 in Proxygen;
§4.5.1.1 requires an error. -/
theorem d1_ric_zero : Spec.decodeRic 3 0 1 = none ∧ Model.decodeRic 100 0 1 = .ok 0 := by decide

/-- Entry `n` of the test tables: name "a", value `n`. -/
def e (n : UInt8) : Header := ⟨[0x61], [n]⟩

/-- A decoder table after nine inserts, as the RFC holds it. -/
def s9 : Spec.QTable := ⟨[e 8, e 7, e 6, e 5, e 4, e 3, e 2, e 1, e 0], 9, 400⟩
/-- The same table as Proxygen holds it. -/
def m9 : Model.QTable := ⟨⟨[e 8, e 7, e 6, e 5, e 4, e 3, e 2, e 1, e 0], 306, 9, 400⟩, 9⟩

theorem m9_rel : Rel m9 s9 := ⟨⟨by decide, by decide, by decide, by decide⟩, rfl, rfl, rfl, by decide⟩

/-- §4.5.1.2: with Base 6, relative index 1 is the fifth entry inserted and post-Base index 1
the eighth. -/
theorem rfc9204_index_example :
    Spec.fieldRef s9 9 6 false 1 = some (e 4) ∧ Model.fieldRef m9 6 false 1 = some (e 4) ∧
    Spec.fieldRef s9 9 6 true 1 = some (e 7) ∧ Model.fieldRef m9 6 true 1 = some (e 7) := by decide

/-- §3.2.5: encoder instructions count back from the insert count. -/
theorem encoder_ref_example :
    Spec.encoderRef s9 0 = some (e 8) ∧ Model.encoderRef m9 0 = some (e 8) ∧
    Spec.encoderRef s9 9 = none ∧ Model.encoderRef m9 9 = none := by decide

/-- **D2.** With Required Insert Count 5, a reference to absolute index 5 is an error under
§2.2.3; Proxygen returns the entry. -/
theorem d2_ric_unchecked : Spec.fieldRef s9 5 6 false 0 = none ∧ Model.fieldRef m9 6 false 0 = some (e 5) := by
  decide

/-- **D3.** With Base 0, a relative reference names a negative index (§4.5.1.2); Proxygen reads
it relative to the insert count and returns the newest entry. -/
theorem d3_base_zero : Spec.fieldRef s9 9 0 false 0 = none ∧ Model.fieldRef m9 0 false 0 = some (e 8) := by
  decide

/-- **D4.** With Base 1, relative index `2^32 - 2` names a negative index; the `int64_t` index wraps
modulo `2^32` and Proxygen returns entry 2. -/
theorem d4_index_alias :
    Spec.fieldRef s9 9 1 false 4294967294 = none ∧ Model.fieldRef m9 1 false 4294967294 = some (e 2) := by
  decide +kernel

end ProxygenH3.Test
