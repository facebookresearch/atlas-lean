/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9846Tls13.Spec.KeySchedule
import FormalizedPapers.ComputerScience.IETF.RFC9846Tls13.Spec.Record
import FormalizedPapers.ComputerScience.IETF.RFC9846Tls13.Spec.Handshake

/-! RFC 9846 examples: the closed forms of the A.1/A.2 languages, a nonce, an HkdfLabel and
key-schedule domain separation. -/

set_option autoImplicit false

namespace Tls13Test

open Tls13

open Spec.ClientMsg in
/-- The thirteen A.1 receive-side sequences from START to CONNECTED; the client's final flight
after the server Finished is not among the events. -/
theorem client_words : Spec.Client.init.completions =
    [[clientHello true, serverHello true, encryptedExtensions false, finished],
     [clientHello true, serverHello true, encryptedExtensions true, finished],
     [clientHello true, serverHello false, encryptedExtensions false, certificate, certificateVerify, finished],
     [clientHello true, serverHello false, encryptedExtensions false, certificateRequest, certificate,
      certificateVerify, finished],
     [clientHello true, helloRetryRequest, serverHello true, encryptedExtensions false, finished],
     [clientHello true, helloRetryRequest, serverHello false, encryptedExtensions false, certificate,
      certificateVerify, finished],
     [clientHello true, helloRetryRequest, serverHello false, encryptedExtensions false,
      certificateRequest, certificate, certificateVerify, finished],
     [clientHello false, serverHello true, encryptedExtensions false, finished],
     [clientHello false, serverHello false, encryptedExtensions false, certificate, certificateVerify, finished],
     [clientHello false, serverHello false, encryptedExtensions false, certificateRequest, certificate,
      certificateVerify, finished],
     [clientHello false, helloRetryRequest, serverHello true, encryptedExtensions false, finished],
     [clientHello false, helloRetryRequest, serverHello false, encryptedExtensions false, certificate,
      certificateVerify, finished],
     [clientHello false, helloRetryRequest, serverHello false, encryptedExtensions false,
      certificateRequest, certificate, certificateVerify, finished]] := by
  decide +kernel

open Spec.ServerMsg in
/-- The nine A.2 handshake sequences from START to CONNECTED. -/
theorem server_words : Spec.Server.init.completions =
    [[negotiate false false false, finished], [negotiate true false false, finished],
     [negotiate false false true, certificate true, finished],
     [negotiate false false true, certificate false, certificateVerify, finished],
     [negotiate true true false, endOfEarlyData, finished],
     [helloRetry, negotiate false false false, finished], [helloRetry, negotiate true false false, finished],
     [helloRetry, negotiate false false true, certificate true, finished],
     [helloRetry, negotiate false false true, certificate false, certificateVerify, finished]] := by
  decide +kernel

/-- A 12-byte IV and sequence number 0x0102: only the last two bytes change (§5.3). -/
theorem nonce_example :
    Spec.nonce [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] 0x0102 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 9] := by
  decide

/-- §7.1 HkdfLabel for "key", 16 bytes, empty context; an empty Label is out of range. -/
theorem hkdfLabel_examples :
    Spec.hkdfLabel 16 [107, 101, 121] [] = some [0, 16, 9, 116, 108, 115, 49, 51, 32, 107, 101, 121, 0] ∧
    Spec.hkdfLabel 32 [] [] = none := by
  decide

/-- Domain separation in the symbolic schedule. -/
theorem separated :
    Spec.binderKey true ≠ Spec.binderKey false ∧
    Spec.clientHandshakeTrafficSecret true true ≠ Spec.serverHandshakeTrafficSecret true true ∧
    Spec.clientAppTrafficSecret false true 0 ≠ Spec.clientAppTrafficSecret false true 1 := by
  decide

end Tls13Test
