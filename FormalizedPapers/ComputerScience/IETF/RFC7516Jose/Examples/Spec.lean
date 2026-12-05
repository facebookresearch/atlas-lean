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

end Jose.Test
