/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `fizz/extensions/delegatedcred/DelegatedCredentialUtils.cpp`, `fizz/extensions/delegatedcred/PeerDelegatedCredential-inl.h`, `fizz/extensions/delegatedcred/DelegatedCredentialFactory.cpp`, `fizz/record/Types.h`, `fizz/record/Types.cpp` and `fizz/protocol/Certificate.cpp` from Fizz (https://github.com/facebookincubator/fizz), commit `b5e2f12e37a62dd7982c00b921bf69753aafa1bb`, distributed under the BSD License by Facebook, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Spec.DelegatedCredential

/-!
# Fizz delegated credentials (model)

Transcribed from Fizz's `extensions/delegatedcred/DelegatedCredentialUtils.cpp`
(`checkExtensions`, `prepareSignatureBuffer`, `checkCredentialTimeValidity`),
`PeerDelegatedCredential-inl.h` (`verify`), `DelegatedCredentialFactory.cpp`
(`makeCredential`), `Types.cpp`/`Types.h` (`getExtension<DelegatedCredential>`) and
`protocol/Certificate.cpp` (`certverify::prepareSignData`). The credit block above names the revision. Time points are seconds; X.509 parsing and signature verification are inputs.

A received credential goes through `getExtension` (decoding, `Decoded`), `makeCredential` when the
Certificate arrives, then `verify`'s credential checks (`verifyCredential`) at the
CertificateVerify.
-/

namespace Hkdf.Model.Fizz.DelegatedCredential

open Hkdf.Spec.DelegatedCredential

/-- The credentials `getExtension<DelegatedCredential>` can return: `valid_time` is a `uint32_t`
and the two schemes are `SignatureScheme`, a `uint16_t` enum (`delegatedcred/Types.h:17-25`,
`record/Types.h:285`); the key is read with `readBuf<bits24>` and the signature with
`readBuf<uint16_t>`, each length as read, with no lower bound (`delegatedcred/Types.cpp:27-37`). -/
def Decoded (dc : DelegatedCredential) : Prop :=
  dc.cred.validTime < 2 ^ 32 ∧ dc.cred.dcCertVerifyAlgorithm < 2 ^ 16 ∧
    dc.cred.spki.length < 2 ^ 24 ∧ dc.algorithm < 2 ^ 16 ∧ dc.signature.length < 2 ^ 16

/-- `Decoded` is a conjunction of comparisons. -/
instance decidableDecoded (dc : DelegatedCredential) : Decidable (Decoded dc) := by
  unfold Decoded; infer_instance

/-- `makeCredential`: `d2i_PUBKEY` parses the credential's key, and a failure is
`illegal_parameter`. Zero octets never parse (a DER SubjectPublicKeyInfo is a SEQUENCE, so it has
at least a tag and a length octet); whether a non-empty key parses is X.509 parsing, outside the
model, and here it does. -/
def makeCredential (dc : DelegatedCredential) : Except Alert Unit :=
  if dc.cred.spki.isEmpty then .error .illegalParameter else .ok ()

/-- `prepareSignatureBuffer`: the DER certificate, `valid_time`, `expected_verify_scheme`,
`public_key` with a 24-bit length, `credential_scheme`. `writeBuf<bits24>` returns an error
`Status` from `writeBits24`'s `checkWithin24bits` at `2^24` octets or more (`none`). -/
def prepareSignatureBuffer (dc : DelegatedCredential) (certData : Bytes) : Option Bytes :=
  if 2 ^ 24 ≤ dc.cred.spki.length then none
  else some (certData ++ be dc.cred.validTime 4 ++ be dc.cred.dcCertVerifyAlgorithm 2 ++
    be dc.cred.spki.length 3 ++ dc.cred.spki ++ be dc.algorithm 2)

/-- `kServerDelegatedCredLabel` and `kClientDelegatedCredLabel`. -/
def label : Role → Bytes
  | .server => utf8 "TLS, server delegated credentials"
  | .client => utf8 "TLS, client delegated credentials"

/-- `certverify::prepareSignData`: 64 octets `0x20`, the label, `0x00`, the data. -/
def prepareSignData (lbl toBeSigned : Bytes) : Bytes :=
  List.replicate 64 32 ++ lbl ++ [0] ++ toBeSigned

/-- `kMaxDelegatedCredentialLifetime`: `std::chrono::hours(24 * 7)`. -/
def kMaxDelegatedCredentialLifetime : Nat := 24 * 7 * 60 * 60

/-- `checkCredentialTimeValidity`, with the alert each failure carries. -/
def checkCredentialTimeValidity (notBefore notAfter now : Int) (validTime : Nat) : Except Alert Unit :=
  let credentialExpiresTime := notBefore + validTime
  if now ≥ credentialExpiresTime then .error .certificateExpired
  else if credentialExpiresTime - now > kMaxDelegatedCredentialLifetime then .error .illegalParameter
  else if credentialExpiresTime ≥ notAfter then .error .illegalParameter
  else .ok ()

/-- `checkExtensions`: the DelegationUsage extension, then the KeyUsage extension with
digitalSignature (the two KeyUsage checks are one flag here). -/
def checkExtensions (hasDelegationUsage hasDigitalSignature : Bool) : Except Alert Unit :=
  if !hasDelegationUsage then .error .illegalParameter
  else if !hasDigitalSignature then .error .illegalParameter
  else .ok ()

/-- The credential checks of `PeerDelegatedCredentialImpl::verify`, in source order: the scheme
match, `checkExtensions`, `checkCredentialTimeValidity` (each through `FIZZ_RETURN_ON_ERROR`),
then the delegation signature. `verify` then calls `openssl::CertUtils::verify` on the
CertificateVerify itself with the credential's key (lines 99-107); that TLS 1.3
CertificateVerify check (RFC 8446 §4.4.3) is not modeled, so `.ok` here means the credential
passed, not that `verify` returned `Success`. `verify` runs only on a credential that
`makeCredential` accepted, so its key is non-empty. -/
def verifyCredential (dc : DelegatedCredential) (p : Peer) : Except Alert Unit :=
  if p.cvAlgorithm ≠ dc.cred.dcCertVerifyAlgorithm then .error .illegalParameter
  else match checkExtensions p.hasDelegationUsage p.hasDigitalSignature with
    | .error e => .error e
    | .ok () =>
      match checkCredentialTimeValidity p.notBefore p.notAfter p.now dc.cred.validTime with
      | .error e => .error e
      | .ok () => if !p.signatureValid then .error .illegalParameter else .ok ()

end Hkdf.Model.Fizz.DelegatedCredential
