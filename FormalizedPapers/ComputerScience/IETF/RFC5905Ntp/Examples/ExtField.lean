/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5905Ntp.Relation.ExtField

/-!
# Extension-field framing examples (RFC 7822 §3, RFC 8915 §5)
-/

namespace NtpTest.ExtField

open Ntp Ntp.Spec Ntp.Go Ntp.Relation

/-- The fields of a chrony-shaped NTS request: Unique Identifier (32), cookie (100),
one placeholder (100), authenticator (16-octet nonce, 16-octet tag). -/
def requestFields : List ExtField :=
  [⟨0x0104, zeros 32⟩, ⟨0x0204, zeros 100⟩, ⟨0x0304, zeros 100⟩,
    ⟨0x0404, [0, 16, 0, 16] ++ zeros 32⟩]

/-- They frame to 36 + 104 + 104 + 40 octets, parse back, and meet RFC 7822's sizes. -/
theorem chrony_request_fields : (frames requestFields).length = 284 ∧
    ParseExtensionFields (frames requestFields) = .ok requestFields ∧
    TrailerReading (frames requestFields) requestFields [] := by decide +kernel

/-- A 5-octet value is padded to a 12-octet field with zero octets; the receiver sees an
8-octet body. -/
theorem padding_example : writeExtensionFields [⟨0x0001, [1, 2, 3, 4, 5]⟩] = [0, 1, 0, 12, 1, 2, 3, 4, 5, 0, 0, 0] ∧
    ParseExtensionFields [0, 1, 0, 12, 1, 2, 3, 4, 5, 0, 0, 0] = .ok [⟨1, [1, 2, 3, 4, 5, 0, 0, 0]⟩] := by
  decide

/-- Rejections: a Length that is not a multiple of 4, below 4, past the end, and a tail
shorter than a field header. -/
theorem parse_rejections : ParseExtensionFields [0, 1, 0, 6, 0, 0] = .error .lengthInvalid ∧
    ParseExtensionFields [0, 1, 0, 0] = .error .lengthInvalid ∧
    ParseExtensionFields [0, 1, 0, 8, 0, 0] = .error .truncated ∧
    ParseExtensionFields [0, 1, 0] = .error .truncated := by decide

/-- The strict encoder refuses 0xF000 to 0xFFFF, the range facebook/time treats as
reserved (its source cites RFC 9748); the faithful one, used to rebuild associated data,
writes it. -/
theorem reserved_types : marshalExtensionFields [⟨0xF000, zeros 4⟩] = .error .typeReserved ∧
    marshalExtensionFields [⟨0xFFFF, zeros 4⟩] = .error .typeReserved ∧
    marshalExtensionFields [⟨0xEFFF, zeros 4⟩] = .ok [0xEF, 0xFF, 0, 8, 0, 0, 0, 0] ∧
    encodeExtensionFields [⟨0xF000, zeros 4⟩] = .ok [0xF0, 0, 0, 8, 0, 0, 0, 0] := by decide

/-- Legacy MACs: a 4-octet crypto-NAK needs key ID 0; 20 and 24 octets always qualify. -/
theorem legacy_macs : isLegacyMAC (zeros 4) = true ∧ isLegacyMAC [0, 0, 0, 1] = false ∧
    isLegacyMAC (zeros 20) = true ∧ isLegacyMAC (zeros 24) = true ∧
    isLegacyMAC (zeros 16) = false := by decide

/-- A 24-octet SHA-1 MAC with key ID 1 does not frame (Length 1), so it is read whole. -/
theorem sha1_mac_whole : splitTrailer ([0, 0, 0, 1] ++ List.replicate 20 0xAB) =
    .ok ([], some ([0, 0, 0, 1] ++ List.replicate 20 0xAB)) := by decide

/-- A trailer that fails to frame inside an NTS field is an error, never a MAC. -/
theorem nts_trailer_error : splitTrailer ([0x01, 0x04, 0, 0x24] ++ zeros 16) = .error .truncated := by decide

/-- RFC 7822 §3 length boundaries: 12 is short, 16 and 65532 fit, 65536 overflows, 18 is
not a word multiple; a final field without a MAC needs 28 octets, 24 is short. -/
theorem length_boundaries :
    ¬ LengthOK 12 ∧ LengthOK 16 ∧ LengthOK 65532 ∧ ¬ LengthOK 65536 ∧ ¬ LengthOK 18 ∧
      ¬ LastFieldOK [⟨1, zeros 20⟩] ∧ LastFieldOK [⟨1, zeros 24⟩] := by decide

end NtpTest.ExtField
