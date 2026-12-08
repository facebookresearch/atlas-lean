/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9846Tls13.Basic

/-! # RFC 9846 §7.1-§7.3 key schedule structure

HKDF and the transcript hash are uninterpreted: `Secret` is the free term algebra over
HKDF-Extract and HKDF-Expand-Label, so equal terms mean the same derivation and the theorems
say nothing about cryptographic strength. Transcripts are named by their last message. -/

set_option autoImplicit false

namespace Tls13.Spec

/-- The handshake prefix a Transcript-Hash covers. -/
inductive Transcript where
  | empty | clientHello | serverHello | serverFinished | clientFinished
  deriving DecidableEq, Repr

/-- The Context argument of HKDF-Expand-Label. -/
inductive Context where
  | empty | hash (t : Transcript) | ticketNonce (n : List UInt8)
  deriving DecidableEq, Repr

/-- The output length: Hash.length, key_length or iv_length (§7.3). -/
inductive Length where
  | hash | key | iv
  deriving DecidableEq, Repr

/-- Symbolic secrets: "0" (Hash.length zero bytes), the two input secrets (§7.1), HKDF-Extract
(salt, IKM), and HKDF-Expand-Label. -/
inductive Secret where
  | zero | psk | dhe
  | extract (salt ikm : Secret)
  | expandLabel (secret : Secret) (label : String) (context : Context) (length : Length)
  deriving DecidableEq, Repr

/-- Derive-Secret (§7.1). -/
def deriveSecret (s : Secret) (label : String) (t : Transcript) : Secret :=
  .expandLabel s label (.hash t) .hash

/-- Figure 5. A missing input secret is replaced by "0" (§7.1). -/
def earlySecret (psk : Bool) : Secret := .extract .zero (if psk then .psk else .zero)

/-- Handshake Secret: HKDF-Extract with salt Derive-Secret(Early Secret, "derived", "") and the
(EC)DHE input, or "0" without one. -/
def handshakeSecret (psk dhe : Bool) : Secret :=
  .extract (deriveSecret (earlySecret psk) "derived" .empty) (if dhe then .dhe else .zero)

/-- Main Secret: HKDF-Extract with salt Derive-Secret(Handshake Secret, "derived", "") and
input "0". -/
def mainSecret (psk dhe : Bool) : Secret :=
  .extract (deriveSecret (handshakeSecret psk dhe) "derived" .empty) .zero

/-- binder_key: "ext binder" for external PSKs, "res binder" for resumption PSKs. -/
def binderKey (external : Bool) : Secret :=
  deriveSecret (earlySecret true) (if external then "ext binder" else "res binder") .empty

/-- client_early_traffic_secret: Derive-Secret(Early Secret, "c e traffic", ClientHello), with a
PSK. -/
def clientEarlyTrafficSecret : Secret := deriveSecret (earlySecret true) "c e traffic" .clientHello
/-- early_exporter_secret: Derive-Secret(Early Secret, "e exp master", ClientHello), with a PSK. -/
def earlyExporterSecret : Secret := deriveSecret (earlySecret true) "e exp master" .clientHello

/-- client_handshake_traffic_secret: Derive-Secret(Handshake Secret, "c hs traffic",
ClientHello...ServerHello). -/
def clientHandshakeTrafficSecret (psk dhe : Bool) : Secret :=
  deriveSecret (handshakeSecret psk dhe) "c hs traffic" .serverHello

/-- server_handshake_traffic_secret: Derive-Secret(Handshake Secret, "s hs traffic",
ClientHello...ServerHello). -/
def serverHandshakeTrafficSecret (psk dhe : Bool) : Secret :=
  deriveSecret (handshakeSecret psk dhe) "s hs traffic" .serverHello

/-- exporter_secret: Derive-Secret(Main Secret, "exp master", ClientHello...server Finished). -/
def exporterSecret (psk dhe : Bool) : Secret :=
  deriveSecret (mainSecret psk dhe) "exp master" .serverFinished

/-- resumption_secret: Derive-Secret(Main Secret, "res master", ClientHello...client Finished). -/
def resumptionSecret (psk dhe : Bool) : Secret :=
  deriveSecret (mainSecret psk dhe) "res master" .clientFinished

/-- application_traffic_secret_N+1 (§7.2). -/
def nextTrafficSecret (s : Secret) : Secret := .expandLabel s "traffic upd" .empty .hash

/-- `n` KeyUpdates applied to a traffic secret. -/
def updates : Nat → Secret → Secret
  | 0, s => s
  | n + 1, s => nextTrafficSecret (updates n s)

/-- client/server_application_traffic_secret_N. -/
def clientAppTrafficSecret (psk dhe : Bool) (n : Nat) : Secret :=
  updates n (deriveSecret (mainSecret psk dhe) "c ap traffic" .serverFinished)

/-- server_application_traffic_secret_N: Derive-Secret(Main Secret, "s ap traffic",
ClientHello...server Finished) after `n` KeyUpdates (§7.2). -/
def serverAppTrafficSecret (psk dhe : Bool) (n : Nat) : Secret :=
  updates n (deriveSecret (mainSecret psk dhe) "s ap traffic" .serverFinished)

/-- [sender]_write_key and [sender]_write_iv (§7.3). -/
def trafficKey (s : Secret) : Secret × Secret :=
  (.expandLabel s "key" .empty .key, .expandLabel s "iv" .empty .iv)

/-- The PSK of a ticket (§4.7.1). -/
def ticketPsk (resumption : Secret) (nonce : List UInt8) : Secret :=
  .expandLabel resumption "resumption" (.ticketNonce nonce) .hash

/-- Every label RFC 9846 passes to HKDF-Expand-Label (§7.1-§7.5, §4.5.3, §4.7.1). -/
def labels : List String :=
  ["ext binder", "res binder", "c e traffic", "e exp master", "derived", "c hs traffic",
   "s hs traffic", "c ap traffic", "s ap traffic", "exp master", "res master", "traffic upd",
   "key", "iv", "finished", "resumption", "exporter"]

/-- The serialized HkdfLabel (§7.1) for an ASCII label given as bytes: uint16 length,
`opaque label<7..255> = "tls13 " + Label`, `opaque context<0..255>`, each vector with a
one-byte length prefix (§3.4). `none` when a field is out of range. -/
def hkdfLabel (length : Nat) (label context : List UInt8) : Option (List UInt8) :=
  let l := [116, 108, 115, 49, 51, 32] ++ label
  if length < 2 ^ 16 ∧ 7 ≤ l.length ∧ l.length ≤ 255 ∧ context.length ≤ 255 then
    some ([(length / 256).toUInt8, (length % 256).toUInt8, l.length.toUInt8] ++ l ++
      [context.length.toUInt8] ++ context)
  else none

/-- Distinct generations of a traffic secret are distinct derivations (`updates` only grows). -/
theorem updates_injective (s : Secret) {m n : Nat} (h : updates m s = updates n s) : m = n := by
  have step : ∀ k, sizeOf (updates k s) < sizeOf (updates (k + 1) s) := fun k => by
    simp [updates, nextTrafficSecret]; omega
  have mono : ∀ k j, sizeOf (updates k s) < sizeOf (updates (k + j + 1) s) := by
    intro k j; induction j with
    | zero => exact step k
    | succ j ih => exact Nat.lt_trans ih (step _)
  rcases Nat.lt_trichotomy m n with hmn | rfl | hmn
  · have := mono m (n - m - 1); rw [show m + (n - m - 1) + 1 = n by omega, ← h] at this; omega
  · rfl
  · have := mono n (m - n - 1); rw [show n + (m - n - 1) + 1 = m by omega, h] at this; omega

end Tls13.Spec
