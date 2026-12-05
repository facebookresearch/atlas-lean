/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5905Ntp.Relation.Nts

/-!
# NTS request scan, authenticator body and response examples (RFC 8915 §5)
-/

namespace NtpTest.Nts

open Ntp Ntp.Spec Ntp.Go Ntp.Relation

/-- A Unique Identifier field with a 32-octet body. -/
def uid : ExtField := ⟨0x0104, zeros 32⟩
/-- A cookie field with a 100-octet body. -/
def cookie : ExtField := ⟨0x0204, zeros 100⟩
/-- A cookie placeholder with an `n`-octet body. -/
def placeholder (n : Nat) : ExtField := ⟨0x0304, zeros n⟩
/-- An authenticator with a 16-octet nonce and a 16-octet ciphertext. -/
def auth16 : ExtField := ⟨0x0404, [0, 16, 0, 16] ++ zeros 32⟩

/-- Identifier, cookie, placeholders, authenticator (the order chrony sends, per the external
evidence in IMPLEMENTATION.md), with two valid placeholders and one of the wrong length:
accepted, authenticator at index 5, two valid placeholders counted. -/
theorem chrony_scan : scan [uid, cookie, placeholder 100, placeholder 100, placeholder 96, auth16] =
    .ok (⟨zeros 32, zeros 100, 2, true, true⟩, 5) := by decide

/-- Fields after the first authenticator are not looked at, a second authenticator included
(divergence 8). -/
theorem after_authenticator : scan [uid, cookie, auth16, uid, ⟨0x9999, zeros 4⟩] =
    .ok (⟨zeros 32, zeros 100, 0, true, true⟩, 2) := by decide

/-- Rejections: a second identifier, a 31-octet one, no cookie, no authenticator, a
placeholder before the cookie, no fields at all. The second identifier breaks §5.7's
exactly-one rule; the placeholder before the cookie (like `order_rejected`'s cookie before
the identifier) is the order rule facebook/time adds. -/
theorem scan_rejections : scan [uid, uid, cookie, auth16] = .error .extensionOrder ∧
    scan [⟨0x0104, zeros 31⟩, cookie, auth16] = .error .shortUniqueID ∧
    scan [uid, auth16] = .error .missingCookie ∧
    scan [uid, cookie] = .error .missingAuth ∧
    scan [uid, placeholder 100, cookie, auth16] = .error .extensionOrder ∧
    scan [] = .error .noExtensionFields := by decide

/-- A constructed Figure 4 example (the RFC gives no byte vector): lengths, nonce and
ciphertext padded to words. -/
theorem authenticator_layout : marshalAuthenticatorBody [1, 2, 3] [4, 5, 6, 7, 8] =
      .ok [0, 3, 0, 5, 1, 2, 3, 0, 4, 5, 6, 7, 8, 0, 0, 0] ∧
    parseAuthenticatorBody [0, 3, 0, 5, 1, 2, 3, 0, 4, 5, 6, 7, 8, 0, 0, 0] =
      .ok ([1, 2, 3], [4, 5, 6, 7, 8]) ∧
    parseAuthenticatorBody [0, 3, 0, 5, 1, 2, 3, 0, 4, 5, 6, 7] = .error .truncated := by decide

/-- §5.6: N_REQ is 16 for the AES-SIV-CMAC ids (15 to 17) and 12 for the GCM-SIV ids (30, 31); a 16-octet nonce
needs no Additional Padding, a 12-octet one does under AES-SIV. -/
theorem padding_rule : nReq 15 = 16 ∧ nReq 16 = 16 ∧ nReq 17 = 16 ∧ nReq 30 = 12 ∧ nReq 31 = 12 ∧
    PaddingOK 15 auth16.body ∧
    PaddingOK 30 ([0, 12, 0, 16] ++ zeros 28) ∧ ¬ PaddingOK 15 ([0, 12, 0, 16] ++ zeros 28) := by
  decide

/-- The nonce checks of `Open`: GCM-SIV needs exactly 12 octets, AES-SIV at least one. -/
theorem nonce_sizes : nonceSizeOK 30 (zeros 12) = true ∧ nonceSizeOK 30 (zeros 16) = false ∧
    nonceSizeOK 30 (zeros 11) = false ∧ nonceSizeOK 30 (zeros 13) = false ∧
    nonceSizeOK 30 [] = false ∧
    nonceSizeOK 15 [] = false ∧ nonceSizeOK 17 [0] = true := by decide

/-- §5.6 boundaries for AES-SIV with a 4-octet nonce (N_LEN 4, so 12 octets of padding are
needed). Bodies come in words, so the adjacent cases a receiver can see are 8 octets of
padding (rejected) and 12 (exact). -/
theorem padding_boundaries :
    ¬ PaddingOK 15 ([0, 4, 0, 16] ++ zeros 4 ++ zeros 16 ++ zeros 8) ∧
      PaddingOK 15 ([0, 4, 0, 16] ++ zeros 4 ++ zeros 16 ++ zeros 12) := by decide

/-- Divergence (§5.3): a Unique Identifier sent without NTS, which the RFC allows, is read
as an NTS request with no cookie, so an NTS-enabled server drops it. -/
theorem divergence_standalone_uid :
    hasNTSField [uid] = true ∧ scan [uid] = .error .missingCookie := by decide

/-- A stand-in cipher that accepts everything and seals like AES-SIV (16-octet nonce,
16-octet tag before the plaintext), with 100-octet cookies. -/
def toy : Crypto where
  openCookie _ := some (15, zeros 32, zeros 32)
  sealCookie _ _ _ := zeros 100
  aeadOpen _ _ _ _ _ := some []
  aeadSeal _ _ _ pt := (zeros 16, zeros 16 ++ pt)

/-- A zero packet carrying the given extension fields. -/
def request (efs : List ExtField) : Packet := { Packet.zero with extensionFields := efs }

/-- Two valid placeholders: the response is the identifier echo and an authenticator
carrying three 104-octet cookie fields (4 + 16 + 16 + 312 octets of body). -/
theorem response_cookies : (processNTSRequest toy (request [uid, cookie, placeholder 100, placeholder 100, auth16])
    Packet.zero).map (fun efs => efs.map (fun e => (e.type, e.body.length))) =
      .ok [(0x0104, 32), (0x0404, 348)] := by decide +kernel

/-- The same response's extension fields octet for octet (the fields, not the serialized
packet): the echoed identifier, then an authenticator whose
nonce is the toy cipher's 16 zero octets and whose ciphertext is its 16-octet tag followed
by the three cookie fields (Nonce Length 16, Ciphertext Length 328 = 0x0148). -/
theorem response_bytes :
    processNTSRequest toy (request [uid, cookie, placeholder 100, placeholder 100, auth16])
        Packet.zero =
      .ok [⟨0x0104, zeros 32⟩,
        ⟨0x0404, [0, 16, 0x01, 0x48] ++ zeros 16 ++ zeros 16 ++
          ([0x02, 0x04, 0, 104] ++ zeros 100) ++ ([0x02, 0x04, 0, 104] ++ zeros 100) ++
          ([0x02, 0x04, 0, 104] ++ zeros 100)⟩] := by decide +kernel

/-- A cipher that tells its arguments apart: it opens only when the nonce argument is the
authenticator's 16-octet nonce and the associated-data argument is the packet prefix (at least
the 48-octet header). -/
def strict : Crypto :=
  { toy with aeadOpen := fun _ _ ad nonce _ => if nonce.length = 16 ∧ 48 ≤ ad.length then some [] else none }

/-- The request path passes the associated data, the nonce and the ciphertext in `aeadOpen`'s
order, which is Go's `AEAD.Open(ad, nonce, ciphertext)`. -/
theorem open_argument_order :
    (processNTSRequest strict (request [uid, cookie, placeholder 100, placeholder 100, auth16])
      Packet.zero).toOption.isSome = true := by
  decide +kernel

end NtpTest.Nts
