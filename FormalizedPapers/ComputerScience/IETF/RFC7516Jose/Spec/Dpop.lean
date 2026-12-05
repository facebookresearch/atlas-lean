/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC7516Jose.Spec.Jwt

/-!
# DPoP proofs (RFC 9449 §4.2–4.3)

`accepts` is checks 3–9, 11 and 12 of §4.3 on a decoded proof (`hdr`, `claims`, its JWS Signing
Input and the decoded signature), and `acceptsCompact` applies it to a compact proof, with the
signature check over that proof's own first two segments: the required members present
(check 3), `typ` = `dpop+jwt` (4), an asymmetric
`alg` that is not `none` (5), the signature verifying with the `jwk` (6), a `jwk` that is a
well-formed public key of the type and curve `alg` needs (7; RFC 7518 §6.2.1, RFC 8037 §2),
`htm` and `htu` matching the request (8, 9; the target URI without query and fragment), `iat`
within the acceptance window (11, §11.1), and, with an access token, `ath` its base64url SHA-256
(12; confirming the token's key binding is the caller's). Check 2 (a well-formed JWT) is
`Jwt.compactJws` plus the JSON parser; check 1 (a single DPoP header) belongs to the HTTP layer
and check 10 applies only to servers that issue nonces. The signature check (alone judging a
non-ECDSA signature's shape), SHA-256 and the replay policy `fresh` are parameters (§11.1 lets
a server store `jti`s; `fun _ => true` stores none); `jti` uniqueness is the client's duty.
-/

namespace Jose.Dpop

open Jwt

/-- The request a proof is checked against; `accessToken` is the token presented with the
proof, if any. -/
structure Request where
  /-- The HTTP method of the request, compared with `htm`. -/
  method : List UInt8
  /-- The HTTP target URI of the request, compared with `htu`. -/
  uri : List UInt8
  /-- The current time, in seconds since the epoch. -/
  now : Int
  /-- The acceptance window for `iat` around `now`, in seconds (§11.1). -/
  window : Nat
  /-- The access token presented with the proof, if any. -/
  accessToken : Option (List UInt8)

/-- Registered JWS asymmetric signature algorithms of RFC 7518 §3.1 and RFC 8037 (a profile:
algorithms registered later, such as `ES256K`, are outside it). -/
def asymmetric (alg : List UInt8) : Bool :=
  [ "RS256", "RS384", "RS512", "ES256", "ES384", "ES512", "PS256", "PS384", "PS512",
    "EdDSA" ].any (fun a => octets a = alg)

/-- The member `k` is a string. -/
def strMember (jwk : List (List UInt8 × JVal)) (k : String) : Prop :=
  ∃ s, lookup jwk k = some (.str s)

/-- RFC 7518 §6.2.1 / §6.3.1 and RFC 8037 §2: the members a public key of its `kty` requires
are strings (RSA's Base64urlUInt syntax is left to `verify`), and no private-key member is
present (check 7). -/
def publicJwk (jwk : List (List UInt8 × JVal)) : Prop :=
  (lookup jwk "kty" = some (.str (octets "EC")) ∧ strMember jwk "crv" ∧ strMember jwk "x" ∧
    strMember jwk "y" ∧ lookup jwk "d" = none) ∨
  (lookup jwk "kty" = some (.str (octets "RSA")) ∧ strMember jwk "n" ∧ strMember jwk "e" ∧
    lookup jwk "d" = none ∧ lookup jwk "p" = none ∧ lookup jwk "q" = none ∧
    lookup jwk "dp" = none ∧ lookup jwk "dq" = none ∧ lookup jwk "qi" = none ∧
    lookup jwk "oth" = none) ∨
  (lookup jwk "kty" = some (.str (octets "OKP")) ∧ strMember jwk "crv" ∧ strMember jwk "x" ∧
    lookup jwk "d" = none)

/-- RFC 7518 §6.2.1.2–6.2.1.3: the member `k` is the full-length base64url encoding of an
`n`-octet coordinate. -/
def coordinate (jwk : List (List UInt8 × JVal)) (k : String) (n : Nat) : Prop :=
  ∃ s b, lookup jwk k = some (.str s) ∧ B64.decode s = some b ∧ b.length = n

/-- RFC 7518 §3.1 / §3.4 / §6.2.1 and RFC 8037 §2 / §3.1: the key type, curve and coordinate
lengths each `alg` uses (EdDSA signs with Ed25519 or Ed448); for RSA only `kty`. -/
def keyFor (alg : List UInt8) (jwk : List (List UInt8 × JVal)) : Prop :=
  let ec := fun crv n => lookup jwk "kty" = some (.str (octets "EC")) ∧
    lookup jwk "crv" = some (.str (octets crv)) ∧ coordinate jwk "x" n ∧ coordinate jwk "y" n
  if alg = octets "ES256" then ec "P-256" 32
  else if alg = octets "ES384" then ec "P-384" 48
  else if alg = octets "ES512" then ec "P-521" 66
  else if alg = octets "EdDSA" then lookup jwk "kty" = some (.str (octets "OKP")) ∧
    (lookup jwk "crv" = some (.str (octets "Ed25519")) ∧ coordinate jwk "x" 32 ∨
      lookup jwk "crv" = some (.str (octets "Ed448")) ∧ coordinate jwk "x" 57)
  else lookup jwk "kty" = some (.str (octets "RSA"))

/-- RFC 7518 §3.4: an ECDSA signature is `R ‖ S` of exactly twice the coordinate size (other
signatures' shapes are left to `verify`). -/
def sigLength (alg sig : List UInt8) : Prop :=
  (alg = octets "ES256" → sig.length = 64) ∧ (alg = octets "ES384" → sig.length = 96) ∧
  (alg = octets "ES512" → sig.length = 132)

/-- RFC 9449 §4.3 checks 3–9, 11 and 12's `ath` on a decoded proof: `hdr` and `claims` are its
protected header and claims, `input` its JWS Signing Input and `sig` its signature.
`verify alg jwk input sig` is the JWS signature check over `input` (check 6). -/
def accepts (H : List UInt8 → List UInt8)
    (verify : List UInt8 → List (List UInt8 × JVal) → List UInt8 → List UInt8 → Bool)
    (fresh : List UInt8 → Bool) (req : Request)
    (hdr claims : List (List UInt8 × JVal)) (input sig : List UInt8) : Prop :=
  lookup hdr "typ" = some (.str (octets "dpop+jwt")) ∧
  (∃ alg jwk, lookup hdr "alg" = some (.str alg) ∧ asymmetric alg ∧
    lookup hdr "jwk" = some (.obj jwk) ∧ publicJwk jwk ∧ keyFor alg jwk ∧ sigLength alg sig ∧
    verify alg jwk input sig) ∧
  lookup claims "htm" = some (.str req.method) ∧
  lookup claims "htu" = some (.str req.uri) ∧
  (∃ iat, lookup claims "iat" = some iat ∧ within iat req.now req.window) ∧
  (∃ jti, lookup claims "jti" = some (.str jti) ∧ fresh jti) ∧
  (∀ tok, req.accessToken = some tok → lookup claims "ath" = some (.str (B64.encode (H tok))))

/-- Checks 2–9, 11 and 12 on a compact proof `t`: `Jwt.compactJws` splits it into its encoded
segments `h`, `c`, `s` (check 2's JWS form), the JSON parser `parse` reads the protected header
and the claims from the decoded `h` and `c`, and the signature check covers `h ++ dot :: c`,
the JWS Signing Input of `t` itself (`compactJws_eq`). -/
def acceptsCompact (H : List UInt8 → List UInt8)
    (verify : List UInt8 → List (List UInt8 × JVal) → List UInt8 → List UInt8 → Bool)
    (fresh : List UInt8 → Bool) (req : Request)
    (parse : List UInt8 → Option (List (List UInt8 × JVal))) (t : List UInt8) : Prop :=
  ∃ h c s hdr claims sig, compactJws t = some (h, c, s) ∧
    (B64.decode h).bind parse = some hdr ∧ (B64.decode c).bind parse = some claims ∧
    B64.decode s = some sig ∧ accepts H verify fresh req hdr claims (h ++ dot :: c) sig

end Jose.Dpop
