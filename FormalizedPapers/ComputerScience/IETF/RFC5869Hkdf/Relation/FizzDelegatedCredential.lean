/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Model.FizzDelegatedCredential

/-!
# Fizz delegated credentials against RFC 9345

The signed octets match §4 exactly. Fizz's checks imply the RFC's §4.1.3 time, scheme,
certificate and signature checks; RFC 9345 additionally requires the algorithm rules of
§4.1.1 and the `rsa_pss_rsae_*` exclusion, which Fizz does not check, and the
`illegal_parameter` alert where Fizz sends `certificate_expired`. Fizz's decoder enforces §4's
integer widths and length ceilings but not its `<1..>` floors: it rejects an empty key in
`makeCredential` and leaves an empty signature to the delegation-signature check, both with
`illegal_parameter` where RFC 8446 §6 requires `decode_error`.
-/

namespace Hkdf.Relation.Fizz.DelegatedCredential

open Hkdf.Spec.DelegatedCredential Hkdf.Model.Fizz.DelegatedCredential

/-- For a public key within RFC 9345's `<1..2^24-1>` bound, the octets Fizz signs and verifies
are §4's. -/
theorem signedContent_eq (role : Role) (cert : Bytes) {dc : DelegatedCredential}
    (h : dc.cred.spki.length < 2 ^ 24) :
    (prepareSignatureBuffer dc cert).map (prepareSignData (label role)) =
      some (signedContent role cert dc) := by
  have hn : ¬ 2 ^ 24 ≤ dc.cred.spki.length := Nat.not_le.mpr h
  cases role <;> simp [prepareSignatureBuffer, hn, prepareSignData, label, signedContent,
    contextString, Credential.encode]

/-- Beyond that bound Fizz throws; the RFC field cannot encode such a key. -/
theorem prepareSignatureBuffer_long_key (cert : Bytes) {dc : DelegatedCredential}
    (h : 2 ^ 24 ≤ dc.cred.spki.length) : prepareSignatureBuffer dc cert = none := by
  simp [prepareSignatureBuffer, h]

theorem maxLifetime_eq : kMaxDelegatedCredentialLifetime = maxValidity := rfl

theorem checkTime_ok {nb na now : Int} {vt : Nat}
    (h : checkCredentialTimeValidity nb na now vt = .ok ()) :
    now < nb + vt ∧ nb + vt - now ≤ kMaxDelegatedCredentialLifetime ∧ nb + vt < na := by
  unfold checkCredentialTimeValidity at h
  by_cases t1 : now ≥ nb + vt
  · simp [t1] at h
  · by_cases t2 : nb + vt - now > (kMaxDelegatedCredentialLifetime : Int)
    · simp [t1, t2] at h
    · by_cases t3 : nb + vt ≥ na
      · simp [t1, t2, t3] at h
      · exact ⟨Int.not_le.mp t1, Int.not_lt.mp t2, Int.not_le.mp t3⟩

theorem checkExtensions_ok {a b : Bool} : checkExtensions a b = .ok () ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> simp [checkExtensions]

theorem verifyCredential_ok {dc : DelegatedCredential} {p : Peer} :
    verifyCredential dc p = .ok () ↔
      p.cvAlgorithm = dc.cred.dcCertVerifyAlgorithm ∧
      checkExtensions p.hasDelegationUsage p.hasDigitalSignature = .ok () ∧
      checkCredentialTimeValidity p.notBefore p.notAfter p.now dc.cred.validTime = .ok () ∧
      p.signatureValid = true := by
  unfold verifyCredential
  by_cases h1 : p.cvAlgorithm ≠ dc.cred.dcCertVerifyAlgorithm
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    cases he : checkExtensions p.hasDelegationUsage p.hasDigitalSignature with
    | error e => simp
    | ok u =>
      cases ht : checkCredentialTimeValidity p.notBefore p.notAfter p.now dc.cred.validTime with
      | error e => simp
      | ok v => cases hv : p.signatureValid <;> simp_all

/-- Soundness for the checks Fizz makes: if `verifyCredential` accepts, then RFC 9345's time, scheme,
certificate and signature checks hold. -/
theorem verifyCredential_sound {dc : DelegatedCredential} {p : Peer} (h : verifyCredential dc p = .ok ()) :
    timeValid dc p ∧ dc.cred.dcCertVerifyAlgorithm = p.cvAlgorithm ∧ p.hasDelegationUsage ∧
      p.hasDigitalSignature ∧ p.signatureValid := by
  obtain ⟨h1, h2, h3, h4⟩ := verifyCredential_ok.mp h
  obtain ⟨hd, hs⟩ := checkExtensions_ok.mp h2
  obtain ⟨t1, t2, t3⟩ := checkTime_ok h3
  refine ⟨?_, h1.symm, hd, hs, h4⟩
  have e1 : p.now ≤ p.notBefore + dc.cred.validTime := by omega
  have e2 : p.notBefore + dc.cred.validTime ≤ p.now + maxValidity := by
    unfold maxValidity; unfold kMaxDelegatedCredentialLifetime at t2; omega
  simp [timeValid, expiry, e1, e2, t3]

/-- For a well-formed credential, with the algorithm rules RFC 9345 adds, Fizz's acceptance
implies RFC 9345 validity. -/
theorem verifyCredential_refines {dc : DelegatedCredential} {p : Peer} (h : verifyCredential dc p = .ok ())
    (hw : dc.WellFormed) (ha : dc.algorithm ∈ p.sigAlgs) (hd : dc.cred.dcCertVerifyAlgorithm ∈ p.dcSigAlgs)
    (hr : dc.cred.dcCertVerifyAlgorithm ∉ rsaeSchemes) : validate dc p = .ok () := by
  obtain ⟨ht, hc, hu, hs, hv⟩ := verifyCredential_sound h
  simp [validate, hw, ← hc, ht, hu, hs, hv, ha, hd, hr]

/-- Fizz's decoder enforces RFC 9345 §4's integer widths and length ceilings but not its `<1..>`
floors: `WellFormed` is `Decoded` plus a non-empty key and a non-empty signature. -/
theorem wellFormed_iff_decoded {dc : DelegatedCredential} :
    dc.WellFormed ↔ Decoded dc ∧ dc.cred.spki ≠ [] ∧ dc.signature ≠ [] :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
    ⟨⟨h1, h2, h4, h5, h7⟩, List.ne_nil_of_length_pos h3, List.ne_nil_of_length_pos h6⟩,
   fun ⟨⟨h1, h2, h4, h5, h7⟩, hk, hs⟩ =>
    ⟨h1, h2, List.length_pos_iff.mpr hk, h4, h5, List.length_pos_iff.mpr hs, h7⟩⟩

/-- `makeCredential` accepts exactly the non-empty keys (a non-empty key is assumed to parse). -/
theorem makeCredential_ok {dc : DelegatedCredential} : makeCredential dc = .ok () ↔ dc.cred.spki ≠ [] := by
  unfold makeCredential
  cases dc.cred.spki <;> simp

/-- The whole receive path: a credential Fizz decodes, builds (`makeCredential`) and accepts
(`verifyCredential`) is RFC 9345-valid given a non-empty signature, which Fizz leaves to the
delegation-signature check, and the algorithm rules RFC 9345 adds. -/
theorem received_refines {dc : DelegatedCredential} {p : Peer} (hd : Decoded dc)
    (hm : makeCredential dc = .ok ()) (h : verifyCredential dc p = .ok ()) (hs : dc.signature ≠ [])
    (ha : dc.algorithm ∈ p.sigAlgs) (hdc : dc.cred.dcCertVerifyAlgorithm ∈ p.dcSigAlgs)
    (hr : dc.cred.dcCertVerifyAlgorithm ∉ rsaeSchemes) : validate dc p = .ok () :=
  verifyCredential_refines h (wellFormed_iff_decoded.mpr ⟨hd, makeCredential_ok.mp hm, hs⟩) ha hdc hr

/-- A delegated credential on its last valid second (`now = expiry`). -/
def boundaryDc : DelegatedCredential := ⟨⟨3600, 0x0403, [0x30]⟩, 0x0403, [0x01]⟩

/-- A peer whose clock reads the expiry time of `boundaryDc`. -/
def boundaryPeer : Peer :=
  ⟨3600, 0, 86400 * 365, 0x0403, [0x0403], [0x0403], true, true, true⟩

/-- Divergence (conformance, at one instant): at `now = expiry` RFC 9345 §4.1.3 accepts ("the
current time does not exceed the expiry time"); Fizz rejects (`now >= credentialExpiresTime`)
and sends `certificate_expired`. -/
theorem expiry_instant :
    validate boundaryDc boundaryPeer = .ok () ∧
      verifyCredential boundaryDc boundaryPeer = .error .certificateExpired := by
  decide

/-- Conformance at the certificate's expiry: with `expiry = notAfter` both reject. RFC 9345
§4.1.3 step 2 requires "that the expiry time is less than the certificate's expiry_time", and Fizz
rejects `credentialExpiresTime >= notAfterTime` with `illegal_parameter`. -/
theorem notAfter_boundary :
    validate boundaryDc { boundaryPeer with now := 0, notAfter := 3600 } = .error .illegalParameter ∧
      verifyCredential boundaryDc { boundaryPeer with now := 0, notAfter := 3600 } =
        .error .illegalParameter := by
  decide

/-- Divergence (conformance, alert code): an expired credential draws `certificate_expired`
from Fizz; RFC 9345 §4.1.3 requires `illegal_parameter`. -/
theorem expired_alert :
    validate boundaryDc { boundaryPeer with now := 3601 } = .error .illegalParameter ∧
      verifyCredential boundaryDc { boundaryPeer with now := 3601 } = .error .certificateExpired := by
  decide

/-- Divergence (conformance): Fizz accepts a credential whose `algorithm` the peer never
advertised in `signature_algorithms` (§4.1.1: "MUST be of a type advertised"). -/
theorem unadvertised_algorithm :
    verifyCredential boundaryDc { boundaryPeer with now := 0, sigAlgs := [0x0804] } = .ok () ∧
      validate boundaryDc { boundaryPeer with now := 0, sigAlgs := [0x0804] } = .error .illegalParameter := by
  decide

/-- Divergence (conformance): Fizz accepts a `dc_cert_verify_algorithm` that is not in the
peer's `delegated_credential` SignatureSchemeList. -/
theorem unadvertised_dc_algorithm :
    verifyCredential boundaryDc { boundaryPeer with now := 0, dcSigAlgs := [0x0807] } = .ok () ∧
      validate boundaryDc { boundaryPeer with now := 0, dcSigAlgs := [0x0807] } = .error .illegalParameter := by
  decide

/-- An RSA credential with `rsa_pss_rsae_sha256`, the only RSA scheme Fizz offers
(`CertUtils::getSigSchemes<KeyType::RSA>`). -/
def rsaeDc : DelegatedCredential := ⟨⟨3600, 0x0804, [0x30]⟩, 0x0804, [0x01]⟩

/-- Divergence (conformance): RFC 9345 §4 forbids `rsa_pss_rsae_*` for delegated
credentials; Fizz accepts one. -/
theorem rsae_accepted :
    verifyCredential rsaeDc
        { boundaryPeer with now := 0, cvAlgorithm := 0x0804, sigAlgs := [0x0804], dcSigAlgs := [0x0804] } =
      .ok () ∧
      validate rsaeDc
        { boundaryPeer with now := 0, cvAlgorithm := 0x0804, sigAlgs := [0x0804], dcSigAlgs := [0x0804] } =
        .error .illegalParameter := by
  decide

/-- `boundaryDc` with an empty `ASN1_subjectPublicKeyInfo`. -/
def emptyKeyDc : DelegatedCredential := ⟨⟨3600, 0x0403, []⟩, 0x0403, [0x01]⟩

/-- Divergence (conformance, alert code): Fizz decodes a credential with an empty key and
`makeCredential` rejects it with `illegal_parameter`; the length is out of range for
`<1..2^24-1>`, which RFC 8446 §6 answers with `decode_error`. -/
theorem empty_key_alert :
    Decoded emptyKeyDc ∧ makeCredential emptyKeyDc = .error .illegalParameter ∧
      validate emptyKeyDc boundaryPeer = .error .decodeError := by
  decide

/-- `boundaryDc` with an empty `signature`. -/
def emptySignatureDc : DelegatedCredential := ⟨⟨3600, 0x0403, [0x30]⟩, 0x0403, []⟩

/-- Divergence (conformance, alert code): Fizz decodes a credential with an empty signature and
`makeCredential` accepts it; only the delegation-signature check (`signatureValid`, an input)
rejects it, with `illegal_parameter`. The length is out of range for `<1..2^16-1>`, which
RFC 8446 §6 answers with `decode_error`. -/
theorem empty_signature_alert :
    Decoded emptySignatureDc ∧ makeCredential emptySignatureDc = .ok () ∧
      verifyCredential emptySignatureDc { boundaryPeer with now := 0, signatureValid := false } =
        .error .illegalParameter ∧
      validate emptySignatureDc { boundaryPeer with now := 0 } = .error .decodeError := by
  decide

end Hkdf.Relation.Fizz.DelegatedCredential
