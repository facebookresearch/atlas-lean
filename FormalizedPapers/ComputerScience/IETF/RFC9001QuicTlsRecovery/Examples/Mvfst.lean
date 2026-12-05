/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9001QuicTlsRecovery.Examples.Vectors
import FormalizedPapers.ComputerScience.IETF.RFC9001QuicTlsRecovery.Relation.Initial
import FormalizedPapers.ComputerScience.IETF.RFC9001QuicTlsRecovery.Relation.HeaderProtection
import FormalizedPapers.ComputerScience.IETF.RFC9001QuicTlsRecovery.Relation.KeyUpdate

/-!
# RFC 9001 Appendix A vectors against the mvfst model
-/

namespace Quic9002Test

open Quic9002 Quic9002.Mvfst

/-- Fizz's encoding of the A.1 "client in" label. -/
example : encodeHkdfLabel 32 kClientInitialLabel [] kHkdfLabelPrefix =
    [0x00, 0x20, 0x0f, 0x74, 0x6c, 0x73, 0x31, 0x33, 0x20, 0x63, 0x6c, 0x69, 0x65, 0x6e,
     0x74, 0x20, 0x69, 0x6e, 0x00] := by decide

/-- With a recording HKDF, every Initial key mvfst derives for QUIC version 1 has the
spec's inputs (an instance of `initialKeys_eq_spec`). -/
example : initialKeys recordingHkdf dcidA QuicVersion.quicV1 .server =
    Spec.initialKeys recordingHkdf Spec.v1 dcidA .server := by decide

/-- A.2 through mvfst's receive path: header form long, 4-byte packet number. -/
example : (removeHeaderProtection maskA2 0xc0 [0x7b, 0x9a, 0xec, 0x34]).toOption =
    some (0xc3, [0x00, 0x00, 0x00, 0x02]) := by decide
example : longHeaderSample packetA2 18 = some [0xd1, 0xb1, 0xc9, 0x8d, 0xd7, 0x68, 0x9f, 0xb8,
    0xec, 0x11, 0xd2, 0x42, 0xb1, 0x23, 0xdc, 0x9b] := by decide

/-- A.3: only the first two of the four bytes are unmasked. -/
example : (removeHeaderProtection maskA3 0xcf [0xc0, 0xd9, 0x5a, 0x48]).toOption =
    some (0xc1, [0x00, 0x01, 0x5a, 0x48]) := by decide

/-- A.5 through mvfst's short header path, empty DCID. -/
example : (removeHeaderProtection maskA5 0x4c [0xfe, 0x41, 0x89, 0x65]).toOption =
    some (0x42, [0x00, 0xbf, 0xf4, 0x65]) := by decide
example : shortHeaderSample packetA5 0 = some [0x5e, 0x5c, 0xd5, 0x5c, 0x41, 0xf6, 0x90, 0x80,
    0x57, 0x5d, 0x79, 0x99, 0xc2, 0x5a, 0x5b, 0xfb] := by decide

/-- A.4: mvfst's pseudo-packet for the RFC's Retry (first byte `ff`) is the RFC's. -/
example : pseudoRetryPacket 0xff scidA4 [] dcidA QuicVersion.quicV1 tokenA4 =
    Spec.retryPseudoPacket dcidA (Spec.retryWithoutTag 0xff Spec.version1 [] scidA4 tokenA4) := by
  decide

/-- A.4: the AEAD inputs of the version 1 tag are §5.8's key and nonce. -/
example : retryPacketKey QuicVersion.quicV1 = Spec.v1.retryKey ∧
    createIV 0 (retryPacketNonce QuicVersion.quicV1) = Spec.v1.retryNonce := by decide

/-- A packet with the current Key Phase uses the current cipher; a peer key update with a
higher packet number uses the next one. -/
example : oneRttReadCipherToUse Quic9002.Relation.reorderedState true 3 = some .current := by decide
example : oneRttReadCipherToUse Quic9002.Relation.reorderedState false 11 = some .next := by decide

end Quic9002Test
