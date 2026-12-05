/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC7516Jose.Base64Url
import FormalizedPapers.ComputerScience.IETF.RFC7516Jose.Spec.Kdf

/-!
# JWE compact decryption for ECDH-ES with AES GCM (RFC 7516 §5.2, §7.1; RFC 7518 §4.6, §5.3)

The spec decrypts a compact JWE whose `alg` is `ECDH-ES` (Direct Key Agreement) and whose `enc`
is an AES GCM algorithm. JSON parsing of the protected header, the recipient's ECDH, SHA-256
and AES GCM are parameters: the spec fixes what they are applied to, not how they compute.
`decodeParts` is RFC 7516 §5.2 steps 1–3 (exactly four periods, base64url per RFC 7515 §2);
`semantic` is steps 5–16 on the decoded values.
-/

namespace Jose.Jwe

/-- The string members of a JSON object as the parser returns them (RFC 7516 §4: names are
unique; the parser resolves duplicates, and `Obj.get` reads the first member). -/
abbrev Obj := List (List UInt8 × List UInt8)

/-- The value of member `k`. -/
def Obj.get (o : Obj) (k : String) : Option (List UInt8) :=
  (o.find? (·.1 = octets k)).map (·.2)

/-- The protected-header members this profile reads (RFC 7516 §4.1, RFC 7518 §4.6.1). -/
structure Header where
  /-- `alg` (RFC 7516 §4.1.1). -/
  alg : List UInt8
  /-- `enc` (RFC 7516 §4.1.2). -/
  enc : List UInt8
  /-- `kid` (RFC 7516 §4.1.6), if present. -/
  kid : Option (List UInt8) := none
  /-- `epk`, the ephemeral public key (RFC 7518 §4.6.1.1), if present. -/
  epk : Option Obj := none
  /-- `apu`, base64url-encoded (RFC 7518 §4.6.1.2), if present. -/
  apu : Option (List UInt8) := none
  /-- `apv`, base64url-encoded (RFC 7518 §4.6.1.3), if present. -/
  apv : Option (List UInt8) := none
  /-- `zip` (RFC 7516 §4.1.3), if present. -/
  zip : Option (List UInt8) := none
  /-- `crit` (RFC 7516 §4.1.13), if present. -/
  crit : Option (List (List UInt8)) := none

/-- RFC 7518 §5.3 `enc` values. -/
inductive Enc | a128 | a192 | a256
  deriving DecidableEq, Repr

/-- The `enc` value that names the algorithm. -/
def Enc.name : Enc → List UInt8
  | .a128 => octets "A128GCM" | .a192 => octets "A192GCM" | .a256 => octets "A256GCM"

/-- Key length in octets. -/
def Enc.keyBytes : Enc → Nat | .a128 => 16 | .a192 => 24 | .a256 => 32

/-- The algorithm an `enc` value names, if any. -/
def Enc.ofName (s : List UInt8) : Option Enc :=
  if s = Enc.a128.name then some .a128 else if s = Enc.a192.name then some .a192
  else if s = Enc.a256.name then some .a256 else none

/-- RFC 7518 §6.2.1.1–6.2.1.3: the coordinate length of each curve. -/
def coordBytes (crv : List UInt8) : Option Nat :=
  if crv = octets "P-256" then some 32 else if crv = octets "P-384" then some 48
  else if crv = octets "P-521" then some 66 else none

/-- The parameters: header parsing (a valid JSON object, RFC 7516 §5.2 step 3), SHA-256 (a
32-octet digest, which the KDF's key length relies on), and AES GCM decryption with `(key, iv,
ciphertext, tag, aad)`, `none` when the tag fails. -/
structure Crypto where
  /-- Parses the decoded protected header. -/
  parseHeader : List UInt8 → Option Header
  /-- SHA-256. -/
  sha256 : List UInt8 → List UInt8
  /-- AES GCM decryption with `(key, iv, ciphertext, tag, aad)`; `none` when the tag fails. -/
  aeadOpen : Enc → (key iv ct tag aad : List UInt8) → Option (List UInt8)

/-- A compact JWE after decoding: the encoded protected header (the AAD), the parsed header,
the decoded segments, the `epk` coordinates, and the party infos (`[]` when absent). -/
structure Parts where
  /-- The encoded protected header, which is the AAD. -/
  h : List UInt8
  /-- The parsed protected header. -/
  hdr : Header
  /-- The decoded JWE Encrypted Key. -/
  ek : List UInt8
  /-- The decoded initialization vector. -/
  iv : List UInt8
  /-- The decoded ciphertext. -/
  ct : List UInt8
  /-- The decoded authentication tag. -/
  tag : List UInt8
  /-- The decoded `x` coordinate of `epk`. -/
  x : List UInt8
  /-- The decoded `y` coordinate of `epk`. -/
  y : List UInt8
  /-- The decoded `apu`; `[]` when absent. -/
  apu : List UInt8
  /-- The decoded `apv`; `[]` when absent. -/
  apv : List UInt8

/-- Decode an optional base64url member; absent means empty (RFC 7518 §4.6.2). -/
def decodeInfo (dec : List UInt8 → Option (List UInt8)) : Option (List UInt8) →
    Option (List UInt8)
  | none => some []
  | some a => dec a

/-- RFC 7516 §5.2 steps 1–3: exactly four periods, every segment and member base64url. -/
def decodeParts (c : Crypto) (t : List UInt8) : Option Parts :=
  match splitDots t with
  | [h, ek, iv, ct, tag] => do
    let hdr ← c.parseHeader (← B64.decode h)
    let epk ← hdr.epk
    let x ← B64.decode (← epk.get "x")
    let y ← B64.decode (← epk.get "y")
    let apu ← decodeInfo B64.decode hdr.apu
    let apv ← decodeInfo B64.decode hdr.apv
    pure ⟨h, hdr, ← B64.decode ek, ← B64.decode iv, ← B64.decode ct, ← B64.decode tag,
      x, y, apu, apv⟩
  | _ => none

/-- RFC 7518 §4.6.1.1: `epk` MUST contain only public key parameters. -/
def epkPublicOnly (hdr : Header) : Prop := ∀ o, hdr.epk = some o → o.get "d" = none

/-- RFC 7518 §4.6.2: the `apu` and `apv` values MUST be distinct, when used. -/
def partyInfoDistinct (p : Parts) : Prop :=
  p.hdr.apu.isSome → p.hdr.apv.isSome → p.apu ≠ p.apv

instance instDecidableEpkPublicOnly (hdr : Header) : Decidable (epkPublicOnly hdr) :=
  match h : hdr.epk with
  | none => isTrue (fun o e => by simp [h] at e)
  | some o =>
    if hd : o.get "d" = none then isTrue (fun o' e => by simp [h] at e; subst e; exact hd)
    else isFalse (fun f => hd (f o h))

instance instDecidablePartyInfoDistinct (p : Parts) : Decidable (partyInfoDistinct p) := by
  unfold partyInfoDistinct; infer_instance

/-- RFC 7516 §5.2 steps 5–16 for `alg = ECDH-ES`. `agree hdr point` is the recipient's key
agreement with the sender's uncompressed point `04 ‖ x ‖ y` (SEC1 §2.3.3), for the key the
header names (step 7); its output is `Z` (RFC 7518 §4.6.2). The party infos must fit the
Concat KDF's 32-bit length fields. -/
def semantic (c : Crypto) (agree : Header → List UInt8 → Option (List UInt8)) (p : Parts) :
    Option (List UInt8) := do
  guard (p.hdr.alg = octets "ECDH-ES")
  let enc ← Enc.ofName p.hdr.enc
  guard (p.hdr.zip = none ∧ p.hdr.crit = none)
  let epk ← p.hdr.epk
  guard (epk.get "kty" = some (octets "EC"))
  let n ← coordBytes (← epk.get "crv")
  guard (p.x.length = n ∧ p.y.length = n)
  guard (epkPublicOnly p.hdr ∧ partyInfoDistinct p)
  guard (p.apu.length < 2 ^ 32 ∧ p.apv.length < 2 ^ 32)
  guard (p.ek = [] ∧ p.iv.length = 12 ∧ p.tag.length = 16)
  let z ← agree p.hdr (0x04 :: p.x ++ p.y)
  let k := 8 * enc.keyBytes
  c.aeadOpen enc (Kdf.concatKdf c.sha256 z (Kdf.otherInfo p.hdr.enc p.apu p.apv k) k)
    p.iv p.ct p.tag p.h

/-- Compact JWE decryption: the plaintext, or `none` when the JWE is invalid. -/
def decrypt (c : Crypto) (agree : Header → List UInt8 → Option (List UInt8))
    (t : List UInt8) : Option (List UInt8) :=
  (decodeParts c t).bind (semantic c agree)

end Jose.Jwe
