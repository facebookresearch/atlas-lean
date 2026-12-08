/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Examples.Conformance
import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Proxygen.Rfc9651EncoderRelation
import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Proxygen.LegacyRelation

/-! The Proxygen models against the HTTPWG fixtures, and the divergence witnesses of the
RFC 9651 decoder. -/

namespace StructuredFieldsTest

open StructuredFields StructuredFields.Spec
open scoped StructuredFields

/-- The error code of a failed decode, if any. -/
def errorOf {α : Type} : Except Proxygen.Rfc9651.DecodeError α → Option Proxygen.Rfc9651.DecodeError
  | .error e => some e
  | .ok _ => none

/-- Proxygen's RFC 9651 decoders, on fresh result objects. -/
def proxygenParser : Parser :=
  ⟨fun s => (Proxygen.Rfc9651.decodeItem s).toOption, fun s => (Proxygen.Rfc9651.decodeList s).toOption,
    fun s => (Proxygen.Rfc9651.decodeDictionary s).toOption⟩

/-- Proxygen's RFC 9651 encoders. -/
def proxygenSerializer : Serializer :=
  ⟨fun i => (Proxygen.Rfc9651Enc.appendItem i).toOption, fun l => (Proxygen.Rfc9651Enc.encodeList l).toOption,
    fun d => (Proxygen.Rfc9651Enc.encodeDictionary d).toOption⟩

theorem proxygen_passes_httpwg : failures proxygenParser httpwg = [] := by decide +kernel

theorem proxygen_serializes_httpwg : serFailures proxygenSerializer httpwg = [] := by decide +kernel

/-- RFC-permitted divergence (Section 4.2.7, SHOULD NOT fail): folly's decoder rejects non-zero
pad bits, so the `can_fail` fixture `:iZ==:` fails, while the recommended decoder accepts it. -/
theorem proxygen_rejects_pad_bits :
    errorOf (Proxygen.Rfc9651.decodeItem (octets ":iZ==:")) = some .undecodeableByteSequence ∧
    parseItemField {} (octets ":iZ==:") = some ⟨.byteSeq [0x89], []⟩ ∧
    Proxygen.Rfc9651.decodeContent (octets "iZ==") = none ∧ rfcB64Decode (octets "iZ==") = some [0x89] := by
  decide +kernel

/-- Missing padding is synthesized, as Section 4.2.7 recommends. -/
theorem proxygen_synthesizes_padding :
    (Proxygen.Rfc9651.decodeItem (octets ":aGVsbG8:")).toOption = some ⟨.byteSeq (octets "hello"), []⟩ := by
  decide +kernel

/-- Control characters are rejected before parsing; the specification fails on them too. -/
theorem proxygen_control_chars :
    errorOf (Proxygen.Rfc9651.decodeItem (octets "\"a\x01b\"")) = some .invalidCharacter ∧
    parseItemField {} (octets "\"a\x01b\"") = none := by
  decide +kernel

end StructuredFieldsTest
