/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Model.FizzExportedAuthenticator
import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Relation.FizzHkdf

/-!
# Fizz exported authenticators against RFC 9261

The signed and MACed octets match §5.2.2, §5.2.3 and §6, and Fizz's re-encoded CertificateVerify
is the §5.2 handshake message. Scheme selection conforms when the request and the signer share a
scheme; otherwise Fizz signs with a scheme the request did not offer, and for spontaneous
authentication it consults its own list rather than the peer's ClientHello. `validate` verifies
the signature under whatever algorithm the CertificateVerify names without checking that the
request offered it, and ignores trailing octets.
-/

namespace Hkdf.Relation.Fizz.ExportedAuthenticator

open Hkdf.Spec.ExportedAuthenticator Hkdf.Model.Fizz Hkdf.Model.Fizz.ExportedAuthenticator

/-- The CertificateVerify input is RFC 9261 §5.2.2's. -/
theorem cvInput_eq (h : HashFn) (hc req cert : Bytes) : cvInput h hc req cert = cvContent h hc req cert := rfl

/-- Finished is RFC 9261 §5.2.3's. -/
theorem finishedOf_eq {h : HashFn} (hw : h.WF) (hB : h.B ≤ kHashMaxBlockSize) (fk hc req cert cv : Bytes) :
    finishedOf h fk hc req cert cv = .ok (finished h fk hc req cert cv) := by
  simp [finishedOf, getFinishedData, Relation.Fizz.hmac_eq hw hB, finished, computeTranscriptHash,
    computeTranscript]

/-- Fizz's `encodeHandshake` of a CertificateVerify whose signature fits its 2-octet length is
RFC 9261 §5.2's encoded message. -/
theorem encodeCertificateVerify_eq (a : Nat) {s : Bytes} (hs : s.length < 2 ^ 16) :
    encodeCertificateVerify a s = .ok (certificateVerifyMsg a s) := by
  simp [encodeCertificateVerify, certificateVerifyMsg, Nat.not_le.mpr hs]

/-- On a well-formed CertificateVerify, Fizz's `validate` hashes `Received.certificateVerify`:
when it accepts, the Certificate has an entry, the signature verified, and Finished is
RFC 9261 §5.2.3's over the encoded CertificateVerify. -/
theorem validate_sound {h : HashFn} (hw : h.WF) (hB : h.B ≤ kHashMaxBlockSize) {fk hc req : Bytes}
    {r : Received} {sigOk : Nat → Bool} (hr : r.WellFormed) (hv : validate h fk hc req r sigOk = .ok true) :
    0 < r.entries ∧ sigOk r.cvAlgorithm = true ∧
      r.finishedData = finished h fk hc req r.certificate r.certificateVerify := by
  unfold validate at hv
  by_cases he : r.entries = 0
  · simp [he] at hv
  · by_cases hs : sigOk r.cvAlgorithm = true
    · simp [he, hs, encodeCertificateVerify_eq _ hr.2, finishedOf_eq hw hB, bind, Except.bind,
        pure, Except.pure] at hv
      exact ⟨Nat.pos_of_ne_zero he, hs, hv⟩
    · simp [he, hs] at hv

/-- With the checks RFC 9261 adds (a TLS 1.3 scheme the request allowed, nothing after
Finished), Fizz's acceptance of a well-formed CertificateVerify implies RFC 9261 validity. -/
theorem validate_refines {h : HashFn} (hw : h.WF) (hB : h.B ≤ kHashMaxBlockSize) {fk hc req : Bytes}
    {allowed : List Nat} {r : Received} {sigOk : Nat → Bool} (hr : r.WellFormed)
    (hv : validate h fk hc req r sigOk = .ok true) (ht : r.cvAlgorithm ∈ tls13Schemes)
    (ha : r.cvAlgorithm ∈ allowed) (hn : r.trailing = []) : valid h fk hc req allowed r sigOk = true := by
  obtain ⟨he, hs, hf⟩ := validate_sound hw hB hr hv
  simp [valid, hr, he, hs, hf, ht, ha, hn]

/-- The empty authenticator is RFC 9261 §6's. -/
theorem emptyFinishedOf_eq {h : HashFn} (hw : h.WF) (hB : h.B ≤ kHashMaxBlockSize) (fk hc req empty : Bytes) :
    emptyFinishedOf h fk hc req empty = .ok (emptyFinished h fk hc req empty) := by
  simp [emptyFinishedOf, getFinishedData, Relation.Fizz.hmac_eq hw hB, emptyFinished,
    computeTranscriptHash, computeTranscript]

theorem find?_mem {p : Nat → Bool} {l : List Nat} {s : Nat} (h : l.find? p = some s) : s ∈ l ∧ p s :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

/-- When the request and the signer share a scheme and Fizz's supported list holds only TLS 1.3
schemes (true of Fizz's server defaults: ECDSA P-256/384/521 and `rsa_pss_sha256`), Fizz's
choice conforms. -/
theorem getSignatureScheme_conforms {supported cert req : List Nat}
    (htls : ∀ s ∈ supported, s ∈ tls13Schemes) (hshared : ∃ s ∈ supported, s ∈ cert ∧ s ∈ req)
    (chlo : List Nat) :
    ∃ s, getSignatureScheme supported cert (some req) = some s ∧
      ConformingChoice (allowedSchemes (some req) chlo) cert (some s) ∧ s ∈ supported := by
  obtain ⟨s0, hs0, hc0, hr0⟩ := hshared
  cases hf : supported.find? (fun s => decide (s ∈ cert ∧ s ∈ req)) with
  | none =>
    have := List.find?_eq_none.mp hf s0 hs0
    simp [hc0, hr0] at this
  | some s =>
    obtain ⟨hm, hp⟩ := find?_mem hf
    simp only [decide_eq_true_eq] at hp
    exact ⟨s, by simp only [getSignatureScheme, hf], ⟨hp.2, hp.1, htls s hm⟩, hm⟩

/-- Latent divergence: neither `getSignatureScheme` nor `validate` checks a scheme against the
TLS 1.3 list that RFC 9261 §5.2.2 requires, shown here with `rsa_pkcs1_sha256` (0x0401). Neither
gap is reachable with that scheme today: selection draws from scheme lists of Fizz's
`SignatureScheme` enum (`record/Types.h:263-281`), which has no RSASSA-PKCS1-v1_5 value, and
`validate` hands the decoded algorithm to `peerCert->verify`, whose `CertUtils::verify` accepts only
the schemes it implements and returns "Unsupported signature scheme" otherwise
(`CertUtils-inl.h:43-131`), so Fizz's `sigOk 0x0401` is false. This is the absence of the check,
not a reachable signature. -/
theorem non_tls13_scheme {h : HashFn} (hw : h.WF) (hB : h.B ≤ kHashMaxBlockSize)
    (fk hc req cert sig : Bytes) (hs : sig.length < 2 ^ 16) :
    let r : Received :=
      ⟨cert, 1, 0x0401, sig, finished h fk hc req cert (certificateVerifyMsg 0x0401 sig), []⟩
    getSignatureScheme [0x0401] [0x0401] (some [0x0401]) = some 0x0401 ∧
      ¬ ConformingChoice (allowedSchemes (some [0x0401]) []) [0x0401] (some 0x0401) ∧
      validate h fk hc req r (fun _ => true) = .ok true ∧
      valid h fk hc req [0x0401] r (fun _ => true) = false := by
  refine ⟨by decide, by simp [ConformingChoice, allowedSchemes, tls13Schemes], ?_⟩
  simp [validate, encodeCertificateVerify_eq _ hs, finishedOf_eq hw hB, valid, tls13Schemes, bind,
    Except.bind, pure, Except.pure]

/-- Divergence (conformance): the request offers only `ecdsa_secp384r1_sha384`; the signer
has a P-256 certificate. RFC 9261 allows no authenticator (no conforming scheme); Fizz signs
with `ecdsa_secp256r1_sha256`, which the request did not offer. -/
theorem fallback_unoffered :
    getSignatureScheme [0x0403] [0x0403] (some [0x0503]) = some 0x0403 ∧
      ¬ ConformingChoice (allowedSchemes (some [0x0503]) []) [0x0403] (some 0x0403) ∧
      ConformingChoice (allowedSchemes (some [0x0503]) []) [0x0403] none := by
  refine ⟨by decide, ?_, ?_⟩ <;> simp [ConformingChoice, allowedSchemes]

/-- Divergence (conformance): spontaneous server authentication must use a scheme from the
peer's ClientHello; Fizz picks from its own supported list (`getSupportedSigSchemes()` is
the server's configuration), here a scheme the client never offered. -/
theorem spontaneous_ignores_clientHello :
    getSignatureScheme [0x0403, 0x0804] [0x0403] none = some 0x0403 ∧
      ¬ ConformingChoice (allowedSchemes none [0x0807]) [0x0403, 0x0804] (some 0x0403) := by
  refine ⟨by decide, ?_⟩
  simp [ConformingChoice, allowedSchemes]

/-- Divergence (conformance): `validate` accepts a CertificateVerify whose algorithm the
request did not offer (`ecdsa_secp256r1_sha256` against a request for
`ecdsa_secp384r1_sha384`); RFC 9261 §5.2.2 rejects it. -/
theorem validate_unoffered_algorithm {h : HashFn} (hw : h.WF) (hB : h.B ≤ kHashMaxBlockSize)
    (fk hc req cert sig : Bytes) (hs : sig.length < 2 ^ 16) :
    let r : Received :=
      ⟨cert, 1, 0x0403, sig, finished h fk hc req cert (certificateVerifyMsg 0x0403 sig), []⟩
    validate h fk hc req r (fun _ => true) = .ok true ∧
      valid h fk hc req [0x0503] r (fun _ => true) = false := by
  simp [validate, encodeCertificateVerify_eq _ hs, finishedOf_eq hw hB, valid, tls13Schemes, bind,
    Except.bind, pure, Except.pure]

/-- Divergence (conformance): `validate` accepts octets after Finished; RFC 9261 §5.2.4
requires the authenticator to be exactly Certificate, CertificateVerify and Finished. -/
theorem validate_trailing {h : HashFn} (hw : h.WF) (hB : h.B ≤ kHashMaxBlockSize)
    (fk hc req cert sig : Bytes) (hs : sig.length < 2 ^ 16) :
    let r : Received :=
      ⟨cert, 1, 0x0403, sig, finished h fk hc req cert (certificateVerifyMsg 0x0403 sig), [0xff]⟩
    validate h fk hc req r (fun _ => true) = .ok true ∧
      valid h fk hc req [0x0403] r (fun _ => true) = false := by
  simp [validate, encodeCertificateVerify_eq _ hs, finishedOf_eq hw hB, valid, tls13Schemes, bind,
    Except.bind, pure, Except.pure]

end Hkdf.Relation.Fizz.ExportedAuthenticator
