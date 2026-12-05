/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Bytes

/-!
# RFC 9345 delegated credentials

The `Credential` and `DelegatedCredential` encodings (§4), the octets the delegation
signature covers (§4), and the validity decision of §4.1.1-§4.1.3 and §4.2. Signature
verification is an input (`Peer.signatureValid`); times are seconds.

RFC 9345 §4 declares the wire format:

```
   struct {
     uint32 valid_time;
     SignatureScheme dc_cert_verify_algorithm;
     opaque ASN1_subjectPublicKeyInfo<1..2^24-1>;
   } Credential;

   struct {
     Credential cred;
     SignatureScheme algorithm;
     opaque signature<1..2^16-1>;
   } DelegatedCredential;
```

These are the declarations of the published RFC (the RFC Editor plain text, SHA-256
`42817f99b19f29ebe8cf1c4b3976d3d908cd3605d2846a763fba04aa09f73b1f`); the working-group draft
(draft-ietf-tls-subcerts, tlswg/tls-subcerts) declared `opaque signature<0..2^16-1>`, and the RFC
gives the signature a floor of one octet. `SignatureScheme` is the RFC 8446 §4.2.3 enumeration,
whose maximal value `(0xFFFF)` makes it two octets (RFC 8446 §3.5: "An enumerated occupies as
much space in the byte stream as would its maximal defined ordinal value."). The fields here are
`Nat` and `Bytes`; `DelegatedCredential.WellFormed` is the range the declarations allow, and it
holds exactly of the credentials that some octet string decodes to
(`DelegatedCredential.wellFormed_iff`). On well-formed credentials the encoders lose nothing
(`DelegatedCredential.decode?_encode`); `validate` rejects every other credential with
`decode_error`.
-/

namespace Hkdf.Spec.DelegatedCredential

/-- §4 `Credential`. -/
structure Credential where
  /-- `uint32 valid_time`: seconds after the certificate's notBefore. -/
  validTime : Nat
  /-- `SignatureScheme dc_cert_verify_algorithm`. -/
  dcCertVerifyAlgorithm : Nat
  /-- `opaque ASN1_subjectPublicKeyInfo<1..2^24-1>`. -/
  spki : Bytes
  deriving DecidableEq, Repr

/-- §4 `DelegatedCredential`. -/
structure DelegatedCredential where
  /-- The `Credential`. -/
  cred : Credential
  /-- `SignatureScheme algorithm`. -/
  algorithm : Nat
  /-- `opaque signature<1..2^16-1>`. -/
  signature : Bytes
  deriving DecidableEq, Repr

/-- §4 field ranges, from the presentation-language declarations: `uint32 valid_time`, two-octet
`SignatureScheme` fields, `opaque ASN1_subjectPublicKeyInfo<1..2^24-1>` and, in `struct {
Credential cred; SignatureScheme algorithm; opaque signature<1..2^16-1>; } DelegatedCredential;`,
a signature of at least one octet. -/
def DelegatedCredential.WellFormed (dc : DelegatedCredential) : Prop :=
  dc.cred.validTime < 2 ^ 32 ∧ dc.cred.dcCertVerifyAlgorithm < 2 ^ 16 ∧
    1 ≤ dc.cred.spki.length ∧ dc.cred.spki.length < 2 ^ 24 ∧ dc.algorithm < 2 ^ 16 ∧
    1 ≤ dc.signature.length ∧ dc.signature.length < 2 ^ 16

/-- `WellFormed` is a conjunction of comparisons, so `validate` can test it. -/
instance DelegatedCredential.decidableWellFormed (dc : DelegatedCredential) :
    Decidable dc.WellFormed := by
  unfold DelegatedCredential.WellFormed; infer_instance

/-- §4 `Credential` in the TLS presentation language. -/
def Credential.encode (c : Credential) : Bytes :=
  be c.validTime 4 ++ be c.dcCertVerifyAlgorithm 2 ++ be c.spki.length 3 ++ c.spki

/-- §4 `DelegatedCredential` in the TLS presentation language: `cred`, `algorithm`, then
`signature` with its 2-octet length. -/
def DelegatedCredential.encode (dc : DelegatedCredential) : Bytes :=
  dc.cred.encode ++ be dc.algorithm 2 ++ be dc.signature.length 2 ++ dc.signature

/-- Reads a §4 `Credential` off the front of `bs` and returns the octets after it: `none` when
`bs` ends early or the key is empty (below `<1..2^24-1>`). -/
def Credential.decode? (bs : Bytes) : Option (Credential × Bytes) :=
  let len := ofBe ((bs.drop 6).take 3)
  if 9 + len ≤ bs.length ∧ 0 < len then
    some (⟨ofBe (bs.take 4), ofBe ((bs.drop 4).take 2), (bs.drop 9).take len⟩, bs.drop (9 + len))
  else none

/-- Reads exactly one §4 `DelegatedCredential`: `none` when the octets end early or run on, or
when the key or the signature is empty. -/
def DelegatedCredential.decode? (bs : Bytes) : Option DelegatedCredential :=
  match Credential.decode? bs with
  | none => none
  | some (c, rest) =>
    let len := ofBe ((rest.drop 2).take 2)
    if rest.length = 4 + len ∧ 0 < len then some ⟨c, ofBe (rest.take 2), rest.drop 4⟩ else none

/-- In range, `Credential.encode` loses nothing: decoding returns the credential and the octets
after it. -/
theorem Credential.decode?_encode {c : Credential} (h1 : c.validTime < 2 ^ 32)
    (h2 : c.dcCertVerifyAlgorithm < 2 ^ 16) (h3 : 1 ≤ c.spki.length) (h4 : c.spki.length < 2 ^ 24)
    (rest : Bytes) : Credential.decode? (c.encode ++ rest) = some (c, rest) := by
  have e6 : (be c.validTime 4 ++ (be c.dcCertVerifyAlgorithm 2 ++
      (be c.spki.length 3 ++ (c.spki ++ rest)))).drop 6 = be c.spki.length 3 ++ (c.spki ++ rest) := by
    rw [← List.append_assoc]; exact List.drop_left' (by simp)
  have e9 : (be c.validTime 4 ++ (be c.dcCertVerifyAlgorithm 2 ++
      (be c.spki.length 3 ++ (c.spki ++ rest)))).drop 9 = c.spki ++ rest := by
    rw [← List.append_assoc, ← List.append_assoc]; exact List.drop_left' (by simp)
  have eL : ofBe (be c.spki.length 3) = c.spki.length := ofBe_be_of_lt (by simpa using h4)
  simp only [Credential.decode?, Credential.encode, List.append_assoc, e6, e9,
    List.take_left' (length_be _ 3), eL]
  rw [ite_eq_left ⟨by simp; omega, by omega⟩]
  have eN : (be c.validTime 4 ++ (be c.dcCertVerifyAlgorithm 2 ++
      (be c.spki.length 3 ++ (c.spki ++ rest)))).drop (9 + c.spki.length) = rest := by
    rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
    exact List.drop_left' (by simp; omega)
  rw [eN, List.take_left' (length_be _ 4), List.drop_left' (length_be _ 4),
    List.take_left' (length_be _ 2), List.take_left' rfl, ofBe_be_of_lt (by simpa using h1),
    ofBe_be_of_lt (by simpa using h2)]

/-- On a well-formed credential, `DelegatedCredential.encode` loses nothing: no length or integer
field is truncated, and decoding returns the credential. -/
theorem DelegatedCredential.decode?_encode {dc : DelegatedCredential} (h : dc.WellFormed) :
    DelegatedCredential.decode? dc.encode = some dc := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hc := Credential.decode?_encode h1 h2 h3 h4
    (be dc.algorithm 2 ++ (be dc.signature.length 2 ++ dc.signature))
  have hs : ofBe (be dc.signature.length 2) = dc.signature.length :=
    ofBe_be_of_lt (by simpa using h7)
  simp only [DelegatedCredential.encode, List.append_assoc] at hc ⊢
  rw [DelegatedCredential.decode?, hc]
  simp only
  rw [List.drop_left' (length_be _ 2), List.take_left' (length_be _ 2), hs,
    ite_eq_left ⟨by simp; omega, by omega⟩, List.take_left' (length_be _ 2),
    ofBe_be_of_lt (by simpa using h5)]
  rw [show 4 = (be dc.algorithm 2 ++ be dc.signature.length 2).length by simp, ← List.append_assoc,
    List.drop_left' rfl]

/-- A decoded `Credential` is within the §4 ranges. -/
theorem Credential.ranges_of_decode? {bs rest : Bytes} {c : Credential}
    (h : Credential.decode? bs = some (c, rest)) :
    c.validTime < 2 ^ 32 ∧ c.dcCertVerifyAlgorithm < 2 ^ 16 ∧ 1 ≤ c.spki.length ∧
      c.spki.length < 2 ^ 24 := by
  unfold Credential.decode? at h
  dsimp only at h
  split at h
  · rename_i hc
    obtain ⟨hl, hp⟩ := hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have a := ofBe_lt (bs.take 4)
    have b := ofBe_lt ((bs.drop 4).take 2)
    have d := ofBe_lt ((bs.drop 6).take 3)
    simp only [List.length_take, List.length_drop] at a b d ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : min 4 bs.length = 4 := by omega
      rw [this] at a; simpa using a
    · have : min 2 (bs.length - 4) = 2 := by omega
      rw [this] at b; simpa using b
    · omega
    · have : min 3 (bs.length - 6) = 3 := by omega
      rw [this] at d
      have : min (ofBe (List.take 3 (List.drop 6 bs))) (bs.length - 9) =
          ofBe (List.take 3 (List.drop 6 bs)) := by omega
      rw [this]; simpa using d
  · simp at h

/-- The decoder only returns well-formed credentials. -/
theorem DelegatedCredential.wellFormed_of_decode? {bs : Bytes} {dc : DelegatedCredential}
    (h : DelegatedCredential.decode? bs = some dc) : dc.WellFormed := by
  unfold DelegatedCredential.decode? at h
  split at h
  · simp at h
  · rename_i c rest hc
    obtain ⟨h1, h2, h3, h4⟩ := Credential.ranges_of_decode? hc
    dsimp only at h
    split at h
    · rename_i hr
      obtain ⟨hl, hp⟩ := hr
      simp only [Option.some.injEq] at h
      subst h
      have a := ofBe_lt (rest.take 2)
      have d := ofBe_lt ((rest.drop 2).take 2)
      simp only [List.length_take, List.length_drop] at a d
      have e1 : min 2 rest.length = 2 := by omega
      have e2 : min 2 (rest.length - 2) = 2 := by omega
      rw [e1] at a; rw [e2] at d
      refine ⟨h1, h2, h3, h4, by simpa using a, ?_, ?_⟩ <;> simp only [List.length_drop] <;>
        simp at d <;> omega
    · simp at h

/-- `WellFormed` is exactly decodability: the credentials the §4 wire format can carry. -/
theorem DelegatedCredential.wellFormed_iff {dc : DelegatedCredential} :
    dc.WellFormed ↔ ∃ bs, DelegatedCredential.decode? bs = some dc :=
  ⟨fun h => ⟨dc.encode, DelegatedCredential.decode?_encode h⟩,
    fun ⟨_, h⟩ => DelegatedCredential.wellFormed_of_decode? h⟩

/-- Which side presents the credential. -/
inductive Role where
  | server | client
  deriving DecidableEq, Repr

/-- §4 item 2: the context string. -/
def contextString : Role → Bytes
  | .server => utf8 "TLS, server delegated credentials"
  | .client => utf8 "TLS, client delegated credentials"

/-- §4 items 1-6: 64 spaces, the context string, `0x00`, the DER end-entity certificate,
`DelegatedCredential.cred` and `DelegatedCredential.algorithm`. -/
def signedContent (role : Role) (eeCert : Bytes) (dc : DelegatedCredential) : Bytes :=
  List.replicate 64 0x20 ++ contextString role ++ [0x00] ++ eeCert ++ dc.cred.encode ++
    be dc.algorithm 2

/-- §4.1.3: the default maximum validity, 7 days. -/
def maxValidity : Nat := 7 * 24 * 60 * 60

/-- §4: "When using RSA, the public key MUST NOT use the rsaEncryption OID. As a result, the
following algorithms are not allowed for use with delegated credentials: rsa_pss_rsae_sha256,
rsa_pss_rsae_sha384, and rsa_pss_rsae_sha512." The exclusion is unconditional: RFC 8446 §4.2.3
defines the `rsae` schemes only for rsaEncryption keys. -/
def rsaeSchemes : List Nat := [0x0804, 0x0805, 0x0806]

/-- What the validating peer knows. -/
structure Peer where
  /-- The current time, in seconds. -/
  now : Int
  /-- The end-entity certificate's notBefore. -/
  notBefore : Int
  /-- The end-entity certificate's expiry_time. -/
  notAfter : Int
  /-- `CertificateVerify.algorithm`. -/
  cvAlgorithm : Nat
  /-- The validator's own `signature_algorithms` (ClientHello or CertificateRequest). -/
  sigAlgs : List Nat
  /-- The validator's `delegated_credential` SignatureSchemeList. -/
  dcSigAlgs : List Nat
  /-- §4.2 certificate requirements: the DelegationUsage extension. -/
  hasDelegationUsage : Bool
  /-- §4.2 certificate requirements: the digitalSignature KeyUsage. -/
  hasDigitalSignature : Bool
  /-- §4.1.3 step 5: the end-entity key verifies `signature` over `signedContent`. -/
  signatureValid : Bool
  deriving DecidableEq, Repr

/-- Alerts named by RFC 9345 and RFC 8446. `validate` sends `illegal_parameter` for a credential
that fails §4.1.3, and `decode_error` for one outside the §4 syntax, per RFC 8446 §6: "Peers
which receive a message which cannot be parsed according to the syntax (e.g., have a length
extending beyond the message boundary or contain an out-of-range length) MUST terminate the
connection with a "decode_error" alert." `certificate_expired` is what Fizz sends instead of
`illegal_parameter`, and `unexpected_message` is §4.1.1's alert for an unsolicited credential, a
handshake rule outside `validate`. -/
inductive Alert where
  | illegalParameter | certificateExpired | unexpectedMessage | decodeError
  deriving DecidableEq, Repr

/-- Expiry time: notBefore plus `valid_time`. -/
def expiry (dc : DelegatedCredential) (p : Peer) : Int := p.notBefore + dc.cred.validTime

/-- §4.1.3 steps 1-2, with expiry time "the delegation certificate's notBefore value plus
DelegatedCredential.cred.valid_time": step 1 asserts "that the current time does not exceed the
expiry time", and step 2 "that the expiry time does not exceed the current time plus the maximum
validity period (7 days by default) and that the expiry time is less than the certificate's
expiry_time". The last comparison is strict. -/
def timeValid (dc : DelegatedCredential) (p : Peer) : Bool :=
  decide (p.now ≤ expiry dc p) && decide (expiry dc p ≤ p.now + maxValidity) &&
    decide (expiry dc p < p.notAfter)

/-- §4.1.3 steps 1-5 and the §4.1.1/§4.1.2 algorithm rules: any failure means the
credential is not valid and the peer MUST send `illegal_parameter`. First, a credential outside
the §4 ranges (`WellFormed`) is not the decoding of any octet string (`wellFormed_iff`): an empty
key or signature is an out-of-range length, so it draws `decode_error` (RFC 8446 §6, `Alert`). -/
def validate (dc : DelegatedCredential) (p : Peer) : Except Alert Unit :=
  if ¬ dc.WellFormed then .error .decodeError
  else if timeValid dc p &&
      decide (dc.cred.dcCertVerifyAlgorithm = p.cvAlgorithm) &&
      decide (dc.cred.dcCertVerifyAlgorithm ∉ rsaeSchemes) &&
      p.hasDelegationUsage && p.hasDigitalSignature && p.signatureValid &&
      decide (dc.algorithm ∈ p.sigAlgs) && decide (dc.cred.dcCertVerifyAlgorithm ∈ p.dcSigAlgs)
  then .ok () else .error .illegalParameter

end Hkdf.Spec.DelegatedCredential
