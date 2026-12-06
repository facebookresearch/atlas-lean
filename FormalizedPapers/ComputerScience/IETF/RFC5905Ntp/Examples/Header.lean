/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5905Ntp.Relation.Header

/-!
# Header, settings octet and kiss-o'-death examples (RFC 5905 §7.3, §7.4)
-/

namespace NtpTest.Header

open Ntp Ntp.Spec Ntp.Go Ntp.Relation

/-- 0x1B: LI 0, VN 3, client (the RFC 4330-style SNTP request); 0x23: LI 0, VN 4, client;
0xE3: LI 3 (unsynchronized), VN 4, client. All three pass the settings-octet prefilter. -/
theorem settings_accepted : validSettingsFormat 0x1B = true ∧ validSettingsFormat 0x23 = true ∧
    validSettingsFormat 0xE3 = true := by decide

/-- Boundaries: VN 0 and VN 5 to 7, LI 1 and 2, and any mode but 3 are dropped. Dropping
LI 1 and 2 (leap-second warnings) is a divergence: RFC 5905 clients send their leap
indicator, and the reference server answers them. -/
theorem settings_rejected : validSettingsFormat 0x03 = false ∧ validSettingsFormat 0x2B = false ∧
    validSettingsFormat 0x33 = false ∧ validSettingsFormat 0x3B = false ∧
    validSettingsFormat 0x63 = false ∧ validSettingsFormat 0xA3 = false ∧
    (∀ m : Fin 8, m.val ≠ 3 → validSettingsFormat (UInt8.ofNat (0x20 + m.val)) = false) := by
  decide

/-- The reply to a VN 4 request is 0x24 (LI 0, VN 4, server), to VN 3 it is 0x1C. -/
theorem response_settings : responseSettings 0x23 = 0x24 ∧ responseSettings 0x1B = 0x1C ∧
    responseSettings 0xE3 = 0x24 := by decide

/-- A sample header round-trips through `putHeader`, the spec decoder and `readHeader`. -/
def sample : Packet :=
  ⟨0x24, 1, 3, 0xE0, 0, 1, 0x41544F4D, 0xEC6A1F80, 0, 7, 9, 0xEC6A2000, 0x80000000,
    0xEC6A2000, 0x80000001, [], none⟩

theorem sample_roundtrip : sample.putHeader.length = 48 ∧
    decodeHeader sample.putHeader = some (Packet.toSpec sample) ∧
    (Packet.zero.readHeader sample.putHeader).putHeader = sample.putHeader := by decide

/-- `IsKoD` on the sample header with stratum `s` and Reference ID `r`. -/
def kod (s : UInt8) (r : Nat) : Option Bool :=
  (decodeHeader { sample with stratum := s, referenceID := r }.putHeader).map
    (fun h => decide (Header.IsKoD h))

/-- §7.4: a kiss-o'-death packet has stratum 0 and a kiss code, ASCII, left-justified and
zero-filled; "NTSN" is 0x4E54534E. Kiss codes: `NTSN`, `ABC` then a zero, `A` then three
zeros. Not kiss codes: the stratum-1 sample, a zero Reference ID, `A`, zero, `B`, zero (a
zero inside the code), a code with a non-ASCII octet (0xC1). -/
theorem kod_marker : kissNTSN = 0x4E54534E ∧
    kod 0 kissNTSN = some true ∧ kod 0 0x41424300 = some true ∧ kod 0 0x41000000 = some true ∧
    (decodeHeader sample.putHeader).map (fun h => decide (Header.IsKoD h)) = some false ∧
    kod 0 0 = some false ∧ kod 0 0x41004200 = some false ∧ kod 0 0x4E5453C1 = some false := by
  decide

/-- A 47-octet datagram is not an NTP packet; exactly 48 carries no fields. -/
theorem datagram_lengths : unmarshalBinary (zeros 47) = .error .tooShort ∧
    (unmarshalBinary (zeros 48)).map Packet.extensionFields = .ok [] := by decide

/-- The spec's encoder and Go's `putHeader` write the same 48 octets for the sample. -/
theorem encode_sample : Header.encode (Packet.toSpec sample) = sample.putHeader := by decide

end NtpTest.Header
