/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-! Vocabulary of the RFC 9846 slice: alerts, traffic-key phases and the records a handshake
step writes. -/

set_option autoImplicit false

namespace Tls13

/-- The RFC 9846 alert descriptions (§6, B.2) that occur in this slice. -/
inductive Alert where
  | closeNotify | unexpectedMessage | badRecordMac | handshakeFailure | badCertificate
  | illegalParameter | decodeError | decryptError | unsupportedExtension | certificateRequired
  deriving DecidableEq, Repr

/-- Wire values from RFC 9846 Appendix B.2. -/
def Alert.code : Alert → Nat
  | .closeNotify => 0 | .unexpectedMessage => 10 | .badRecordMac => 20
  | .handshakeFailure => 40 | .badCertificate => 42 | .illegalParameter => 47
  | .decodeError => 50 | .decryptError => 51 | .unsupportedExtension => 110 | .certificateRequired => 116

/-- The secret protecting one direction (RFC 9846 Appendix A `K_send`/`K_recv`, §7.3 Table 3).
`app n` is generation `n` of the application traffic secret (§7.2). -/
inductive Key where
  | plaintext | early | handshake | app (generation : Nat)
  deriving DecidableEq, Repr

/-- An application traffic key of any generation. -/
def Key.isApp : Key → Bool
  | .app _ => true
  | _ => false

/-- The next application generation after a KeyUpdate (§7.2); other phases are unchanged. -/
def Key.next : Key → Key
  | .app n => .app (n + 1)
  | k => k

@[simp] theorem Key.isApp_next (k : Key) : k.next.isApp = k.isApp := by cases k <;> rfl

@[simp] theorem Key.isApp_app (n : Nat) : (Key.app n).isApp = true := rfl

/-- Content of a record a state-machine step writes. -/
inductive Content where
  | clientHello | helloRetryRequest | serverHello | encryptedExtensions | certificateRequest
  | certificate | certificateVerify | finished | endOfEarlyData | newSessionTicket
  | keyUpdate (requested : Bool) | appData | alert (a : Alert)
  deriving DecidableEq, Repr

/-- One written record and the key phase it is written under. -/
structure Write where
  /-- What the record carries. -/
  content : Content
  /-- The key the record is written under (`K_send`); `plaintext` means no protection. -/
  key : Key
  deriving DecidableEq, Repr

end Tls13
