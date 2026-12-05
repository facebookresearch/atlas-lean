/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC7636Pkce.Spec

/-!
# RFC 7636 Appendix B

SHA-256 is opaque, so the hash of the Appendix B verifier is supplied from the RFC.
-/

namespace Rfc7636Test

open Rfc7636.Pkce

/-! ## RFC 7636 Appendix B -/

/-- RFC 7636 Appendix B: the 32 random octets of the code verifier. -/
def verifierOctets : List UInt8 :=
  [116, 24, 223, 180, 151, 153, 224, 37, 79, 250, 96, 125, 216, 173, 187, 186, 22, 212, 37, 77,
   105, 214, 191, 240, 91, 88, 5, 88, 83, 132, 141, 121]

/-- RFC 7636 Appendix B: the SHA-256 hash of the code verifier. -/
def challengeOctets : List UInt8 :=
  [19, 211, 30, 150, 26, 26, 216, 236, 47, 22, 177, 12, 76, 152, 46, 8, 118, 168, 120, 173, 109,
   241, 68, 86, 110, 225, 137, 74, 203, 112, 249, 195]

/-- RFC 7636 Appendix B: the code verifier. -/
def verifierB : List Char := (lit "dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk")
/-- RFC 7636 Appendix B: the code challenge. -/
def challengeB : List Char := (lit "E9Melhoa2OwvFrEMTJguCHaoeK1t8URWbuGJSstw-cM")

example : b64UrlNoPad verifierOctets = verifierB := by decide
example : b64UrlNoPad challengeOctets = challengeB := by decide

/-- SHA-256 on the Appendix B verifier. -/
def shaB (m : List UInt8) : List UInt8 := if m = ascii verifierB then challengeOctets else []

/-- The Appendix B code verifier, which is in the §4.1 grammar. -/
def vB : Verifier := ⟨verifierB, by decide⟩

example : verify shaB (some .s256) challengeB vB = true := by decide
example : verify shaB (some .plain) challengeB vB = false := by decide
example : verifierOk (List.replicate 42 'a') = false ∧ verifierOk (List.replicate 43 'a') = true ∧
    verifierOk (List.replicate 128 'a') = true ∧ verifierOk (List.replicate 129 'a') = false := by
  decide
example : verifierOk (lit "dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjX+") = false := by decide

/-! ## The §4.6 check -/

/-- §4.6: the Appendix B verifier matches under `S256`, so the token endpoint continues processing. -/
example : pkceCheck shaB (some .s256) challengeB vB = .proceed := by decide

/-- §4.6, a well-formed mismatch: under `plain` the Appendix B verifier is compared with the
challenge directly, and they differ. -/
example : pkceCheck shaB (some .plain) challengeB vB = .error (lit "invalid_grant") := by decide

/-- §4.6, a well-formed mismatch under `S256`: the stored challenge is the verifier itself. -/
example : pkceCheck shaB (some .s256) verifierB vB = .error (lit "invalid_grant") := by decide

/-- A malformed code verifier: the Appendix B verifier with its last character replaced by `+`,
which is not `unreserved`. -/
def verifierBad : List Char := lit "dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjX+"

/-- A hash, not SHA-256, under which the `S256` transform of `verifierBad` is the Appendix B
challenge. -/
def shaBad (m : List UInt8) : List UInt8 := if m = ascii verifierBad then challengeOctets else []

/-- §4.1 and §4.6: the malformed verifier's `S256` transform equals the challenge, but it is not a
`Verifier`, so it gets no PKCE result, in particular not the `invalid_grant` of a mismatch. -/
example : transform shaBad .s256 verifierBad = challengeB ∧ verifierOk verifierBad = false ∧
    Verifier.ofChars? verifierBad = none := by
  decide

end Rfc7636Test
