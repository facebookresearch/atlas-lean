/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5905Ntp.Relation.NtsKe

/-!
# NTS-KE request validation and record framing examples (RFC 8915 §4)

The `divergence_*` examples are the RFC divergences IMPLEMENTATION.md classifies.
-/

namespace NtpTest.NtsKe

open Ntp Ntp.Spec Ntp.Go Ntp.Relation

/-- A critical Next Protocol record. -/
def np (ids : List UInt8) : Record := ⟨true, 1, ids⟩
/-- An AEAD Algorithm Negotiation record without the Critical Bit, as meta/time's client
builds it (`NewAEADAlgorithm`, records.go:195-200). RFC 8915 §4.1.5: "The Critical Bit MAY be
set."; `aead_critical_bit` sends the same requests with it set. -/
def aead (ids : List UInt8) : Record := ⟨false, 4, ids⟩
/-- A critical End of Message record. -/
def eom : Record := ⟨true, 0, []⟩

/-- A chrony request (NTPv4; AEAD 15) gets 15; client order wins between 30 and 15. -/
theorem chrony_request : validateRequest defaultSupportedAEAD [np [0, 0], aead [0, 15], eom] = .ok (15, false) ∧
    validateRequest defaultSupportedAEAD [np [0, 0], aead [0, 30, 0, 15], eom] = .ok (30, false) ∧
    validateRequest defaultSupportedAEAD [np [0, 0], aead [0, 15, 0, 30], eom] = .ok (15, false) := by
  decide

/-- RFC 8915 §4.1.5: "The Critical Bit MAY be set." With the bit set on the AEAD record, the
requests of `chrony_request` get the same answers and one with no supported algorithm still
draws Error 1; the response's AEAD record goes out without the bit; Figure 2 framing keeps
it (`validateRequest_withAEADCritical` is the general statement). -/
theorem aead_critical_bit :
    validateRequest defaultSupportedAEAD [np [0, 0], ⟨true, 4, [0, 15]⟩, eom] = .ok (15, false) ∧
    validateRequest defaultSupportedAEAD [np [0, 0], ⟨true, 4, [0, 30, 0, 15]⟩, eom] =
      .ok (30, false) ∧
    validateRequest defaultSupportedAEAD [np [0, 0], ⟨true, 4, [0, 15, 0, 30]⟩, eom] =
      .ok (15, false) ∧
    validateRequest defaultSupportedAEAD [np [0, 0], ⟨true, 4, [0, 99]⟩, eom] = .error 1 ∧
    (buildResponse 15 false [] 0 [[1, 2]]).take 2 = [np [0, 0], aead [0, 15]] ∧
    marshalRecords [⟨true, 4, [0, 15]⟩] = .ok [0x80, 4, 0, 2, 0, 15] ∧
    parseRecords [0x80, 4, 0, 2, 0, 15] = .ok [⟨true, 4, [0, 15]⟩] := by
  decide +kernel

/-- §4.1.3 error 0 for an unrecognized critical record; a non-critical one is ignored. -/
theorem critical_unrecognized : validateRequest defaultSupportedAEAD [np [0, 0], ⟨true, 9, []⟩, aead [0, 15], eom] =
      .error 0 ∧
    validateRequest defaultSupportedAEAD [np [0, 0], ⟨false, 9, []⟩, aead [0, 15], eom] =
      .ok (15, false) := by decide

/-- Bad Request: two Next Protocol records, an odd-length body, no End of Message. -/
theorem bad_requests : validateRequest defaultSupportedAEAD [np [0, 0], np [0, 0], aead [0, 15], eom] = .error 1 ∧
    validateRequest defaultSupportedAEAD [np [0, 0, 0], aead [0, 15], eom] = .error 1 ∧
    validateRequest defaultSupportedAEAD [np [0, 0], aead [0, 15]] = .error 1 := by decide

/-- Divergence (§4.1.5): no mutually supported AEAD draws Error 1; the RFC's response is
an empty AEAD record. -/
theorem divergence_no_common_aead : validateRequest defaultSupportedAEAD [np [0, 0], aead [0, 99], eom] = .error 1 := by
  decide

/-- Divergence (§4.1.2): a request without NTPv4 draws Error 1; the RFC lets the response
list no protocol. -/
theorem divergence_no_ntpv4 : validateRequest defaultSupportedAEAD [np [0, 1], aead [0, 15], eom] = .error 1 := by
  decide

/-- Divergence (§4.1.3, §4.1.4, §4.1.6): Error, Warning and New Cookie records, which
clients MUST NOT send, are accepted. -/
theorem divergence_client_only_records : validateRequest defaultSupportedAEAD
    [np [0, 0], ⟨true, 2, [0, 1]⟩, ⟨true, 3, [0, 0]⟩, ⟨false, 5, [1, 2]⟩, aead [0, 15], eom] =
      .ok (15, false) := by decide

/-- Divergence (§4.1.1): an End of Message without the Critical Bit, or with a body, ends
the message and is accepted. -/
theorem divergence_eom_shape : readMessage [0x80, 1, 0, 2, 0, 0, 0, 4, 0, 2, 0, 15, 0, 0, 0, 1, 7] maxMessageSize =
      .ok ([np [0, 0], aead [0, 15], ⟨false, 0, [7]⟩], []) ∧
    validateRequest defaultSupportedAEAD [np [0, 0], aead [0, 15], ⟨false, 0, [7]⟩] = .ok (15, false) := by
  decide +kernel

/-- The End of Message and Next Protocol shapes one at a time: a non-critical empty End of
Message, a critical End of Message with a body, a non-critical Next Protocol record. -/
theorem divergence_record_flags :
    validateRequest defaultSupportedAEAD [np [0, 0], aead [0, 15], ⟨false, 0, []⟩] = .ok (15, false) ∧
    validateRequest defaultSupportedAEAD [np [0, 0], aead [0, 15], ⟨true, 0, [7, 7]⟩] = .ok (15, false) ∧
    validateRequest defaultSupportedAEAD [⟨false, 1, [0, 0]⟩, aead [0, 15], eom] = .ok (15, false) := by
  decide

/-- More Bad Request cases: an empty AEAD record, two AEAD records, an empty Next Protocol
record, no records at all; type 0x7FFF with the Critical Bit draws error 0. -/
theorem request_boundaries :
    validateRequest defaultSupportedAEAD [np [0, 0], aead [], eom] = .error 1 ∧
    validateRequest defaultSupportedAEAD [np [0, 0], aead [0, 15], aead [0, 15], eom] = .error 1 ∧
    validateRequest defaultSupportedAEAD [np [], aead [0, 15], eom] = .error 1 ∧
    validateRequest defaultSupportedAEAD [] = .error 1 ∧
    validateRequest defaultSupportedAEAD [np [0, 0], ⟨true, 0x7FFF, []⟩, aead [0, 15], eom] =
      .error 0 := by decide

/-- The size cap is inclusive: a 10-octet request reads under a 10-octet cap, not a 9-octet
one (`maxMessageSize` is 65536 with the same comparison). -/
theorem read_cap_boundary :
    readMessage [0x80, 1, 0, 2, 0, 0, 0x80, 0, 0, 0] 10 = .ok ([np [0, 0], eom], []) ∧
    readMessage [0x80, 1, 0, 2, 0, 0, 0x80, 0, 0, 0] 9 = .error .bodyTooLarge ∧
    maxMessageSize = 65536 := by decide +kernel

/-- §4.1.5's MUST holds only for configurations that list 15: `SupportedAEAD = [30]`
refuses a client that offers only AES-SIV-CMAC-256. -/
theorem mti_depends_on_config : validateRequest [30] [np [0, 0], aead [0, 15], eom] = .error 1 := by decide

/-- `readMessage` stops at the first End of Message and leaves the rest unread; it fails
on a truncated header or body and on a message over the cap it is given (8 octets here;
`read_cap_boundary` pins the comparison, and the server's cap is 64 KiB). -/
theorem read_message : readMessage ([0x80, 0, 0, 0] ++ [9, 9]) maxMessageSize = .ok ([eom], [9, 9]) ∧
    readMessage [0x80, 1, 0] maxMessageSize = .error .headerTruncated ∧
    readMessage [0x80, 1, 0, 4, 0] maxMessageSize = .error .bodyTruncated ∧
    readMessage [0, 1, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0] 8 = .error .bodyTooLarge := by decide +kernel

/-- Framing: Figure 2 for a critical Next Protocol record, and `Parse` failures. -/
theorem record_framing : marshalRecords [np [0, 0], eom] = .ok [0x80, 1, 0, 2, 0, 0, 0x80, 0, 0, 0] ∧
    parseRecords [0x80, 1, 0, 2, 0, 0, 0x80, 0, 0, 0] = .ok [np [0, 0], eom] ∧
    parseRecords [0x80, 1, 0, 3, 0, 0] = .error .bodyTruncated ∧
    marshalRecords [⟨false, 0x8000, []⟩] = .error .typeTooLarge := by decide +kernel

/-- §5.1 exporter contexts for AEAD 15. -/
theorem exporter_contexts : Go.exporterContext 15 0 = [0, 0, 0, 15, 0] ∧
    Go.exporterContext 15 1 = [0, 0, 0, 15, 1] := by
  decide

/-- §4.1.6 "SHOULD send eight": the server's cookie count defaults to 8 and is clamped to
1 to 32 (`cookieCount_range`). -/
theorem default_cookie_count : cookieCount 0 = 8 ∧ cookieCount 8 = 8 ∧ cookieCount 40 = 32 := by
  decide

/-- Divergence 15: an Error record without the Critical Bit and body, and a Warning record
with a 1-octet body (§4.1.3, §4.1.4 require critical 2-octet bodies), are ignored. -/
theorem divergence_error_warning_shape :
    validateRequest defaultSupportedAEAD
        [np [0, 0], aead [0, 15], ⟨false, 2, []⟩, ⟨true, 3, [1]⟩, eom] = .ok (15, false) := by
  decide

/-- Divergence 18: error precedence. A duplicate Next Protocol record before an unrecognized
critical record (type 9) draws error 1; the same records in the other order draw error 0. -/
theorem divergence_error_precedence :
    validateRequest defaultSupportedAEAD [np [0, 0], np [0, 0], ⟨true, 9, []⟩, aead [0, 15], eom] =
        .error 1 ∧
      validateRequest defaultSupportedAEAD [np [0, 0], ⟨true, 9, []⟩, np [0, 0], aead [0, 15], eom] =
        .error 0 := by decide

end NtpTest.NtsKe
