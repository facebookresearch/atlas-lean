/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Spec.Hmac

/-!
# RFC 9261 exported authenticators

The CertificateVerify content (§5.2.2), Finished (§5.2.3), the empty authenticator (§6)
and the rule for which signature schemes an authenticator may use (§5.2.2). The hash is
opaque; the request and the Certificate are their encoded octets, a received CertificateVerify
is its parsed fields; signature verification is an input, a function of the CertificateVerify
algorithm.

RFC 9261 §5.2: "An authenticator is formed from the concatenation of TLS 1.3 Certificate,
CertificateVerify, and Finished messages [RFC8446]. These messages are encoded as TLS handshake
messages, including length and type fields." §5.2.3 MACs the encoded CertificateVerify: "An HMAC
[HMAC] over the hashed authenticator transcript is the concatenation of the Handshake Context,
authenticator request (if present), Certificate, and CertificateVerify."

```
   Finished = HMAC(Finished MAC Key, Hash(Handshake Context ||
        authenticator request || Certificate || CertificateVerify))
```

A received CertificateVerify keeps its parsed fields (`Received.cvAlgorithm`,
`Received.signature`), the signature being what `sigOk` verifies; `Received.certificateVerify`
is the message encoded as a handshake message (`certificateVerifyMsg`), the octets the Finished
transcript hashes.
-/

namespace Hkdf.Spec.ExportedAuthenticator

/-- §5.2.2: 64 spaces, `"Exported Authenticator"`, `0x00`, then
`Hash(Handshake Context || authenticator request || Certificate)`. -/
def cvContent (h : HashFn) (handshakeContext request certificate : Bytes) : Bytes :=
  List.replicate 64 0x20 ++ utf8 "Exported Authenticator" ++ [0x00] ++
    h.H (handshakeContext ++ request ++ certificate)

/-- §5.2.3: `HMAC(Finished MAC Key, Hash(Handshake Context || authenticator request ||
Certificate || CertificateVerify))`, over the encoded Certificate and CertificateVerify
handshake messages. -/
def finished (h : HashFn) (finishedKey handshakeContext request certificate certificateVerify : Bytes) :
    Bytes :=
  hmac h finishedKey (h.H (handshakeContext ++ request ++ certificate ++ certificateVerify))

/-- §6: the empty authenticator's Finished, over a Certificate with no entries and no
CertificateVerify. -/
def emptyFinished (h : HashFn) (finishedKey handshakeContext request emptyCertificate : Bytes) : Bytes :=
  hmac h finishedKey (h.H (handshakeContext ++ request ++ emptyCertificate))

/-- §5.2: the CertificateVerify message "encoded as TLS handshake messages, including length and
type fields": RFC 8446 §4's `HandshakeType msg_type` (`certificate_verify(15)`, one octet) and
`uint24 length`, then the §5.2.2 body

```
   struct {
      SignatureScheme algorithm;
      opaque signature<0..2^16-1>;
   } CertificateVerify;
```

that is, the two-octet `SignatureScheme`, the signature's 2-octet length, and the signature. -/
def certificateVerifyMsg (algorithm : Nat) (signature : Bytes) : Bytes :=
  [15] ++ be (signature.length + 4) 3 ++ be algorithm 2 ++ be signature.length 2 ++ signature

/-- Reads one CertificateVerify handshake message, returning `(algorithm, signature)`: `none`
unless the type is `certificate_verify` and both lengths match the octets exactly. -/
def certificateVerifyMsg? (bs : Bytes) : Option (Nat × Bytes) :=
  if bs.take 1 = [15] ∧ 8 ≤ bs.length ∧ ofBe ((bs.drop 1).take 3) + 4 = bs.length ∧
      ofBe ((bs.drop 6).take 2) + 8 = bs.length then
    some (ofBe ((bs.drop 4).take 2), bs.drop 8)
  else none

/-- Within RFC 8446's ranges the encoding loses nothing: decoding returns the algorithm and the
signature. -/
theorem certificateVerifyMsg?_certificateVerifyMsg {a : Nat} {s : Bytes} (ha : a < 2 ^ 16)
    (hs : s.length < 2 ^ 16) : certificateVerifyMsg? (certificateVerifyMsg a s) = some (a, s) := by
  have e1 : ([15] ++ (be (s.length + 4) 3 ++ (be a 2 ++ (be s.length 2 ++ s)))).drop 1 =
      be (s.length + 4) 3 ++ (be a 2 ++ (be s.length 2 ++ s)) := List.drop_left' rfl
  have e4 : ([15] ++ (be (s.length + 4) 3 ++ (be a 2 ++ (be s.length 2 ++ s)))).drop 4 =
      be a 2 ++ (be s.length 2 ++ s) := by
    rw [← List.append_assoc]; exact List.drop_left' (by simp)
  have e6 : ([15] ++ (be (s.length + 4) 3 ++ (be a 2 ++ (be s.length 2 ++ s)))).drop 6 =
      be s.length 2 ++ s := by
    rw [← List.append_assoc, ← List.append_assoc]; exact List.drop_left' (by simp)
  have e8 : ([15] ++ (be (s.length + 4) 3 ++ (be a 2 ++ (be s.length 2 ++ s)))).drop 8 = s := by
    rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
    exact List.drop_left' (by simp)
  have l1 : ofBe (be (s.length + 4) 3) = s.length + 4 := ofBe_be_of_lt (by simp; omega)
  have l2 : ofBe (be s.length 2) = s.length := ofBe_be_of_lt (by simpa using hs)
  simp only [certificateVerifyMsg?, certificateVerifyMsg, List.append_assoc, e1, e4, e6, e8,
    List.take_left' (length_be _ 3), List.take_left' (length_be _ 2), l1, l2,
    ofBe_be_of_lt (show a < 256 ^ 2 by simpa using ha)]
  rw [ite_eq_left ⟨rfl, by simp; omega, by simp; omega, by simp; omega⟩]

/-- §5.2.2: "The signature scheme MUST be a valid signature scheme for TLS 1.3", which excludes
RSASSA-PKCS1-v1_5 and ECDSA/hash pairs TLS 1.3 does not define. These are the RFC 8446 §4.2.3
TLS 1.3 schemes (ECDSA with its curve's hash, RSASSA-PSS, EdDSA): a snapshot of the RFC 8446
registry, which later IANA registrations extend. -/
def tls13Schemes : List Nat :=
  [0x0403, 0x0503, 0x0603, 0x0804, 0x0805, 0x0806, 0x0807, 0x0808, 0x0809, 0x080a, 0x080b]

/-- §5.2.2: with an authenticator request, the schemes in its `signature_algorithms`;
without one (spontaneous server authentication), the peer's ClientHello
`signature_algorithms`. -/
def allowedSchemes (requestSigAlgs : Option (List Nat)) (clientHelloSigAlgs : List Nat) : List Nat :=
  requestSigAlgs.getD clientHelloSigAlgs

/-- §5.2.2: a scheme choice conforms when it is a TLS 1.3 scheme, allowed, and supported by the
signer; when no such scheme exists, "no authenticator should be constructed" (`none`). -/
def ConformingChoice (allowed ours : List Nat) : Option Nat → Prop
  | some s => s ∈ allowed ∧ s ∈ ours ∧ s ∈ tls13Schemes
  | none => ∀ s ∈ ours, s ∈ tls13Schemes → s ∉ allowed

/-- What a validator receives in a non-empty authenticator, with the CertificateVerify parsed. -/
structure Received where
  /-- The encoded Certificate handshake message. -/
  certificate : Bytes
  /-- Its number of certificate entries. -/
  entries : Nat
  /-- `CertificateVerify.algorithm`. -/
  cvAlgorithm : Nat
  /-- `CertificateVerify.signature`; whether it verifies under `cvAlgorithm` is the input
  `sigOk`. -/
  signature : Bytes
  /-- The Finished verify data. -/
  finishedData : Bytes
  /-- Octets after Finished. -/
  trailing : Bytes

/-- The received CertificateVerify as the encoded handshake message (type, length, algorithm and
signature), the octets the §5.2.3 Finished transcript hashes. -/
def Received.certificateVerify (r : Received) : Bytes :=
  certificateVerifyMsg r.cvAlgorithm r.signature

/-- RFC 8446 §4.4.3 ranges of the parsed CertificateVerify: a two-octet `SignatureScheme` and
`opaque signature<0..2^16-1>`. Outside them the fields have no encoding: `certificateVerifyMsg`
would truncate them. -/
def Received.WellFormed (r : Received) : Prop :=
  r.cvAlgorithm < 2 ^ 16 ∧ r.signature.length < 2 ^ 16

/-- `Received.WellFormed` is a conjunction of comparisons, so `valid` can test it. -/
instance Received.decidableWellFormed (r : Received) : Decidable r.WellFormed := by
  unfold Received.WellFormed; infer_instance

/-- The cryptographic and framing checks of §5.2.4 and §5.2.2: the CertificateVerify is within
RFC 8446's ranges, the Certificate has an entry, the algorithm is a TLS 1.3 scheme the request
allowed, the signature verifies under that algorithm (`sigOk`), Finished matches over the encoded
CertificateVerify (`Received.certificateVerify`), and the authenticator is exactly
`Certificate || CertificateVerify || Finished`. The §5.2.1 Certificate requirements (the echoed
`certificate_request_context`, permitted extensions, certificate constraints) are not
represented in `Received`; a caller must establish them separately. -/
def valid (h : HashFn) (finishedKey handshakeContext request : Bytes) (allowed : List Nat)
    (r : Received) (sigOk : Nat → Bool) : Bool :=
  decide r.WellFormed && decide (0 < r.entries) && decide (r.cvAlgorithm ∈ tls13Schemes) &&
    decide (r.cvAlgorithm ∈ allowed) && sigOk r.cvAlgorithm &&
    decide (r.finishedData =
      finished h finishedKey handshakeContext request r.certificate r.certificateVerify) &&
    r.trailing.isEmpty

end Hkdf.Spec.ExportedAuthenticator
