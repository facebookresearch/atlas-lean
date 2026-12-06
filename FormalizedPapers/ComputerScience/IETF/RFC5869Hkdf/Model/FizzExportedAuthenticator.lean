/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `fizz/extensions/exportedauth/ExportedAuthenticator.cpp` and `fizz/record/Types-inl.h` from Fizz (https://github.com/facebookincubator/fizz), commit `b5e2f12e37a62dd7982c00b921bf69753aafa1bb`, distributed under the BSD License by Facebook, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Model.FizzHkdf
import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Spec.ExportedAuthenticator

/-!
# Fizz exported authenticators (model)

Transcribed from Fizz's `extensions/exportedauth/ExportedAuthenticator.cpp`
(`makeAuthenticator`, `validate`, `getSignatureScheme`, `getEmptyAuthenticator`,
`computeTranscript`, `getFinishedData`) and `record/Types-inl.h` (`encodeHandshake` of a
`CertificateVerify`). The credit block above names the revision. Handshake decoding is
outside the model: the Certificate is its encoded octets, and a decoded CertificateVerify is its
`algorithm` and `signature` (`Received`), which `validate` re-encodes for the Finished transcript.
-/

namespace Hkdf.Model.Fizz.ExportedAuthenticator

open Hkdf.Spec.ExportedAuthenticator (Received)

/-- `computeTranscript`: concatenation. -/
def computeTranscript (a b c : Bytes) : Bytes := a ++ b ++ c

/-- `computeTranscriptHash`. -/
def computeTranscriptHash (h : HashFn) (x : Bytes) : Bytes := h.H x

/-- `getFinishedData`: `fizz::hmac` keyed with the finished MAC key. -/
def getFinishedData (h : HashFn) (finishedMacKey transcript : Bytes) : Outcome Bytes :=
  Fizz.hmac h finishedMacKey transcript

/-- `certverify::prepareSignData` with `CertificateVerifyContext::Authenticator`. -/
def authSignData (toBeSigned : Bytes) : Bytes :=
  List.replicate 64 32 ++ utf8 "Exported Authenticator" ++ [0] ++ toBeSigned

/-- `getSignatureScheme`: the first of `supportedSchemes` that the certificate supports and
the request's `signature_algorithms` lists; failing that (or with no such extension), the
first that the certificate supports. -/
def getSignatureScheme (supportedSchemes certSchemes : List Nat) (requested : Option (List Nat)) :
    Option Nat :=
  let fallback := supportedSchemes.find? (· ∈ certSchemes)
  match requested with
  | some req =>
    match supportedSchemes.find? (fun s => s ∈ certSchemes ∧ s ∈ req) with
    | some s => some s
    | none => fallback
  | none => fallback

/-- `encodeHandshake` of a `CertificateVerify`: `encode<CertificateVerify>` writes `algorithm` (a
`uint16_t` enum) and the signature with `writeBuf<uint16_t>`, whose `folly::to<uint16_t>` throws
at `2^16` octets or more; then `handshake_type` (`certificate_verify`, 15) and `writeBits24` of
the body length go in front. -/
def encodeCertificateVerify (algorithm : Nat) (signature : Bytes) : Outcome Bytes :=
  if 2 ^ 16 ≤ signature.length then .error (.exception "folly::to<uint16_t> overflow")
  else .ok ([15] ++ be (signature.length + 4) 3 ++ be algorithm 2 ++ be signature.length 2 ++ signature)

/-- `makeAuthenticator` after scheme selection: the CertificateVerify input and the
Finished input, from the encoded Certificate and CertificateVerify. -/
def cvInput (h : HashFn) (handshakeContext request certificate : Bytes) : Bytes :=
  authSignData (computeTranscriptHash h (computeTranscript handshakeContext request certificate))

/-- The Finished data over the transcript through CertificateVerify. -/
def finishedOf (h : HashFn) (finishedMacKey handshakeContext request certificate certificateVerify : Bytes) :
    Outcome Bytes :=
  getFinishedData h finishedMacKey (computeTranscriptHash h
    (computeTranscript handshakeContext request certificate ++ certificateVerify))

/-- `getEmptyAuthenticator`: Finished over a Certificate with no entries. -/
def emptyFinishedOf (h : HashFn) (finishedMacKey handshakeContext request emptyCertificate : Bytes) :
    Outcome Bytes :=
  getFinishedData h finishedMacKey (computeTranscriptHash h
    (computeTranscript handshakeContext request emptyCertificate))

/-- `validate` for a non-empty authenticator: no entries is invalid; `peerCert->verify` checks
the decoded `certVerify->signature` under `certVerify->algorithm` (`sigOk r.cvAlgorithm`); then
Finished is compared, over the transcript extended with `encodeHandshake(std::move(*certVerify))`,
the re-encoded CertificateVerify message. The algorithm is not checked against the request's
`signature_algorithms` or the TLS 1.3 list, and octets after Finished are not examined. Only
the trace in which the three messages decode with the expected types is modeled; decode failures
and `Status` errors are not. -/
def validate (h : HashFn) (finishedMacKey handshakeContext request : Bytes) (r : Received)
    (sigOk : Nat → Bool) : Outcome Bool :=
  if r.entries = 0 then .ok false
  else if !sigOk r.cvAlgorithm then .ok false
  else do
    let encodedCertVerify ← encodeCertificateVerify r.cvAlgorithm r.signature
    let verifyData ← finishedOf h finishedMacKey handshakeContext request r.certificate encodedCertVerify
    pure (decide (r.finishedData = verifyData))

end Hkdf.Model.Fizz.ExportedAuthenticator
