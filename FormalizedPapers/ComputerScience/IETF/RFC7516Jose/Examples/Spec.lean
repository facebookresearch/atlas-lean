/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC7516Jose.Spec.Kdf
import FormalizedPapers.ComputerScience.IETF.RFC7516Jose.Spec.Jwe
import FormalizedPapers.ComputerScience.IETF.RFC7516Jose.Spec.Jwk
import FormalizedPapers.ComputerScience.IETF.RFC7516Jose.Spec.Dpop

/-! RFC examples and boundary cases for the specification modules. -/

namespace Jose.Test

/-! RFC 7518 Appendix C: ECDH-ES with A128GCM, `apu` = "Alice", `apv` = "Bob". -/

/-- `Z` of Appendix C. -/
def appCZ : List UInt8 :=
  [158, 86, 217, 29, 129, 113, 53, 211, 114, 131, 66, 131, 191, 132, 38, 156, 251, 49, 110,
   163, 218, 128, 106, 72, 246, 218, 167, 121, 140, 254, 144, 196]

/-- The `OtherInfo` value of Appendix C. -/
def appCOtherInfo : List UInt8 :=
  [0, 0, 0, 7, 65, 49, 50, 56, 71, 67, 77, 0, 0, 0, 5, 65, 108, 105, 99, 101, 0, 0, 0, 3, 66,
   111, 98, 0, 0, 0, 128]

example : B64.decode (octets "QWxpY2U") = some (octets "Alice") := by decide
example : B64.decode (octets "Qm9i") = some (octets "Bob") := by decide
example : Kdf.otherInfo (octets "A128GCM") (octets "Alice") (octets "Bob") 128 =
    appCOtherInfo := by decide
/-- The round-1 hash input of Appendix C. -/
example : Kdf.roundInput 1 appCZ appCOtherInfo =
    [0, 0, 0, 1] ++ appCZ ++ appCOtherInfo := rfl
/-- One SHA-256 round gives the 128-bit key: the first 16 octets of `H(round input)`. -/
example (H : List UInt8 → List UInt8) :
    Kdf.concatKdf H appCZ appCOtherInfo 128 = (H (Kdf.roundInput 1 appCZ appCOtherInfo)).take 16 :=
  Kdf.concatKdf_single H _ _ (by decide) (by decide)
/-- The derived key of Appendix C, base64url-encoded. -/
example : B64.encode [86, 170, 141, 234, 248, 35, 109, 32, 92, 34, 40, 205, 113, 167, 16, 26] =
    octets "VqqN6vgjbSBcIijNcacQGg" := by decide
example : Kdf.reps 256 = 1 ∧ Kdf.reps 257 = 2 ∧ Kdf.reps 0 = 0 := by decide

/-! RFC 7516 §7.1: five segments; a sixth period or a missing one is not a compact JWE. -/

example : splitDots (octets "a..b.c.d") = [octets "a", [], octets "b", octets "c", octets "d"] := by
  decide
example : (splitDots (octets "a.b.c.d")).length = 4 := by decide
example : (splitDots (octets "a.b.c.d.e.f")).length = 6 := by decide

/-! RFC 7515 §7.1: three base64url segments; padding or non-canonical bits in any is not a
compact JWS. -/

example : Jwt.compactJws (octets "e30.e30.AA") = some (octets "e30", octets "e30", octets "AA") :=
  by decide
example : Jwt.compactJws (octets "e30.e30.AB") = none := by decide
example : Jwt.compactJws (octets "e30.e30.AA==") = none := by decide
example : Jwt.compactJws (octets "e30.e30.AA.x") = none := by decide

/-! RFC 7519 §2: a NumericDate need not be an integer (`1.5` is `15 · 10^-1`). -/

example : Jwt.after (.num 15 (-1)) 1 := ⟨15, 10, rfl, by decide⟩
example : ¬Jwt.after (.num 15 (-1)) 2 := by
  rintro ⟨p, q, h, hlt⟩
  simp only [Jwt.numVal, show ¬((0 : Int) ≤ -1) by decide, ↓reduceIte, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  revert hlt; decide
example : Jwt.timeOk 1 (some (.num 15 (-1))) none :=
  ⟨fun v e => by cases e; exact ⟨15, 10, rfl, by decide⟩, fun v e => by cases e⟩
example : Jwt.after (.int 5) 4 := Jwt.after_int.2 (by decide)

/-! RFC 7515 §2: no padding, no characters outside the alphabet, canonical pad bits. -/

example : B64.decode (octets "QQ") = some [0x41] := by decide
example : B64.decode (octets "QR") = none := by decide
example : B64.decode (octets "QQ==") = none := by decide
example : B64.decode (octets "Q") = none := by decide

/-! RFC 9449 Figure 4: the thumbprint input of the example proof key (RFC 7638 §3.2). -/

example : Jwk.ecThumbprintInput (octets "P-256")
    (octets "l8tFrhx-34tV3hRICRDY9zCkDlpBhF42UQUfWVAWBFs")
    (octets "9VE4jf_Ok_o64zbTTlcuNJajHmt6v9TDVrU0CdvGRDA") =
    octets ("{\"crv\":\"P-256\",\"kty\":\"EC\",\"x\":\"l8tFrhx-34tV3hRICRDY9zCkDlpBhF42UQUfWVAWBFs\"," ++
      "\"y\":\"9VE4jf_Ok_o64zbTTlcuNJajHmt6v9TDVrU0CdvGRDA\"}") := by decide

example : Dpop.asymmetric (octets "ES256") = true ∧ Dpop.asymmetric (octets "HS256") = false ∧
    Dpop.asymmetric (octets "none") = false := by decide

/-! RFC 8037 §3.1 and RFC 7518 §6.2.1.2: EdDSA keys are Ed25519 or Ed448 (not the X25519
key-agreement curve), and EC coordinates are full-length base64url. -/

example : Dpop.keyFor (octets "EdDSA") [(octets "kty", .str (octets "OKP")),
    (octets "crv", .str (octets "Ed25519")), (octets "x", .str (B64.encode (List.replicate 32 1)))] := by
  simp (config := {decide := true}) only [Dpop.keyFor, ↓reduceIte]
  exact ⟨rfl, Or.inl ⟨rfl, _, List.replicate 32 1, rfl, by decide, rfl⟩⟩
example : ¬Dpop.keyFor (octets "EdDSA") [(octets "kty", .str (octets "OKP")),
    (octets "crv", .str (octets "X25519")), (octets "x", .str (B64.encode (List.replicate 32 1)))] := by
  simp (config := {decide := true}) [Dpop.keyFor, Jwt.lookup]
example : ¬Dpop.keyFor (octets "ES256") [(octets "kty", .str (octets "EC")),
    (octets "crv", .str (octets "P-256")), (octets "x", .str (octets "AA")),
    (octets "y", .str (B64.encode (List.replicate 32 1)))] := by
  simp (config := {decide := true}) [Dpop.keyFor, Jwt.lookup, Dpop.coordinate]

/-! RFC 7518 §5.3 and §6.2.1: `enc` key sizes and coordinate lengths. -/

example : Jwe.Enc.ofName (octets "A192GCM") = some .a192 ∧ Jwe.Enc.ofName (octets "a128gcm") = none :=
  by decide
example : Jwe.coordBytes (octets "P-521") = some 66 ∧ Jwe.coordBytes (octets "secp256k1") = none :=
  by decide

/-! RFC 9449 §4.3: a valid DPoP proof is accepted, and a proof with the wrong `typ` is not. -/

/-- An ES256 proof key: P-256 coordinates of zeros. -/
def dpopJwk : List (List UInt8 × Jwt.JVal) :=
  [(octets "kty", .str (octets "EC")),
   (octets "crv", .str (octets "P-256")),
   (octets "x", .str (B64.encode (List.replicate 32 0))),
   (octets "y", .str (B64.encode (List.replicate 32 0)))]

/-- A proof header with `typ`, `alg` and the proof key. -/
def dpopHdr : List (List UInt8 × Jwt.JVal) :=
  [(octets "typ", .str (octets "dpop+jwt")),
   (octets "alg", .str (octets "ES256")),
   (octets "jwk", .obj dpopJwk)]

/-- The same header with the wrong `typ`. -/
def dpopHdrWrongTyp : List (List UInt8 × Jwt.JVal) :=
  [(octets "typ", .str (octets "jwt")),
   (octets "alg", .str (octets "ES256")),
   (octets "jwk", .obj dpopJwk)]

/-- Claims matching the request, with `iat` inside the window. -/
def dpopClaims : List (List UInt8 × Jwt.JVal) :=
  [(octets "htm", .str (octets "GET")),
   (octets "htu", .str (octets "https://example.com")),
   (octets "iat", .int 1000),
   (octets "jti", .str (octets "id1"))]

/-- The request the proof is checked against; no access token, so no `ath` is needed. -/
def dpopReq : Dpop.Request :=
  ⟨octets "GET", octets "https://example.com", 1000, 60, none⟩

/-- A valid proof is accepted for any signing input: the toy verifier accepts every
signature, and the only input-dependent check is the signature itself. -/
theorem dpop_accepts_any_input (input : List UInt8) :
    Dpop.accepts (fun _ => []) (fun _ _ _ _ => true) (fun _ => true) dpopReq dpopHdr
      dpopClaims input (List.replicate 64 0) := by
  unfold Dpop.accepts
  refine ⟨?_, ⟨octets "ES256", dpopJwk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · decide
  · rfl
  · refine Or.inl ⟨rfl, ⟨octets "P-256", rfl⟩, ⟨B64.encode (List.replicate 32 0), rfl⟩,
      ⟨B64.encode (List.replicate 32 0), rfl⟩, rfl⟩
  · simp only [Dpop.keyFor, ↓reduceIte]
    exact ⟨rfl, rfl,
      ⟨B64.encode (List.replicate 32 0), List.replicate 32 0, rfl, by decide, rfl⟩,
      ⟨B64.encode (List.replicate 32 0), List.replicate 32 0, rfl, by decide, rfl⟩⟩
  · exact ⟨by decide, by decide, by decide⟩
  · rfl
  · rfl
  · rfl
  · exact ⟨.int 1000, rfl, 1000, 1, rfl, by decide, by decide⟩
  · exact ⟨octets "id1", rfl, rfl⟩
  · intro tok h; cases h

/-- A proof with the wrong `typ` is rejected. -/
theorem dpop_rejects_wrong_typ (input : List UInt8) :
    ¬Dpop.accepts (fun _ => []) (fun _ _ _ _ => true) (fun _ => true) dpopReq dpopHdrWrongTyp
      dpopClaims input (List.replicate 64 0) := by
  intro h
  unfold Dpop.accepts at h
  obtain ⟨h1, -⟩ := h
  have hr : Jwt.lookup dpopHdrWrongTyp "typ" = some (.str (octets "jwt")) := rfl
  rw [hr] at h1
  simp only [Option.some.injEq, Jwt.JVal.str.injEq] at h1
  exact absurd h1 (by decide)

/-- A toy parser returning the proof header and claims for fixed byte strings. -/
def dpopParse : List UInt8 → Option (List (List UInt8 × Jwt.JVal))
  | b => if b = octets "hdr" then some dpopHdr
    else if b = octets "claims" then some dpopClaims else none

/-- A compact proof built from the fixed header and claims byte strings. -/
def dpopToken : List UInt8 :=
  B64.encode (octets "hdr") ++ dot ::
    (B64.encode (octets "claims") ++ dot :: B64.encode (List.replicate 64 0))

/-- The compact proof is accepted: its segments decode, parse, and verify. -/
example : Dpop.acceptsCompact (fun _ => []) (fun _ _ _ _ => true) (fun _ => true) dpopReq
    dpopParse dpopToken := by
  refine ⟨B64.encode (octets "hdr"), B64.encode (octets "claims"),
    B64.encode (List.replicate 64 0), dpopHdr, dpopClaims, List.replicate 64 0,
    ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · rw [show B64.decode (B64.encode (octets "hdr")) = some (octets "hdr") from
      Jose.B64.decodeWith_encode true _]
    rfl
  · rw [show B64.decode (B64.encode (octets "claims")) = some (octets "claims") from
      Jose.B64.decodeWith_encode true _]
    rfl
  · rw [show B64.decode (B64.encode (List.replicate 64 0)) = some (List.replicate 64 0) from
      Jose.B64.decodeWith_encode true _]
  · exact dpop_accepts_any_input _

/-- A token with the wrong number of segments is rejected. -/
example : ¬Dpop.acceptsCompact (fun _ => []) (fun _ _ _ _ => true) (fun _ => true) dpopReq
    dpopParse (octets "a.b") := by
  rintro ⟨h, c, s, hdr, claims, sig, hcomp, -, -, -, -⟩
  rw [show Jwt.compactJws (octets "a.b") = none from by decide] at hcomp
  cases hcomp

/-! RFC 7516 §5.2: ECDH-ES decryption with toy cryptography. -/

/-- A protected header for ECDH-ES with A128GCM and a P-256 ephemeral key. -/
def jweHdr : Jwe.Header :=
  { alg := octets "ECDH-ES", enc := octets "A128GCM",
    epk := some [(octets "kty", octets "EC"), (octets "crv", octets "P-256"),
      (octets "x", B64.encode (List.replicate 32 0)),
      (octets "y", B64.encode (List.replicate 32 0))] }

/-- Toy cryptography: a constant header parser and digest, and an AEAD that always opens. -/
def jweCrypto : Jwe.Crypto :=
  { parseHeader := fun _ => some jweHdr, sha256 := fun _ => List.replicate 32 0,
    aeadOpen := fun _ _ _ _ _ _ => some (octets "hello") }

/-- A valid decoded JWE: empty encrypted key, a 12-octet IV and a 16-octet tag. -/
def jweParts : Jwe.Parts :=
  { h := B64.encode (octets "hdr"), hdr := jweHdr, ek := [], iv := List.replicate 12 0,
    ct := [1, 2, 3], tag := List.replicate 16 0, x := List.replicate 32 0,
    y := List.replicate 32 0, apu := [], apv := [] }

/-- The key agreement always returns the Appendix C-sized shared secret. -/
def jweAgree : Jwe.Header → List UInt8 → Option (List UInt8) :=
  fun _ _ => some (List.replicate 32 0)

/-- A valid JWE decrypts to the toy plaintext. -/
example : Jwe.semantic jweCrypto jweAgree jweParts = some (octets "hello") := by decide

/-- A JWE with the wrong `alg` decrypts to nothing. -/
example : Jwe.semantic jweCrypto jweAgree
    { jweParts with hdr := { jweHdr with alg := octets "RS256" } } = none := by decide

/-- A compact JWE built from the decoded parts. -/
def jweToken : List UInt8 :=
  B64.encode (octets "hdr") ++ dot ::
    (B64.encode [] ++ dot ::
      (B64.encode (List.replicate 12 0) ++ dot ::
        (B64.encode [1, 2, 3] ++ dot :: B64.encode (List.replicate 16 0))))

/-- The compact JWE decrypts to the toy plaintext. -/
example : Jwe.decrypt jweCrypto jweAgree jweToken = some (octets "hello") := by decide

/-- A token with the wrong number of segments decrypts to nothing. -/
example : Jwe.decrypt jweCrypto jweAgree (octets "a.b.c.d") = none := by decide

end Jose.Test
