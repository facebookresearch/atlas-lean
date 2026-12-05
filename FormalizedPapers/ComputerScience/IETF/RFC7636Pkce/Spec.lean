/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC7516Jose.Base64Url

/-!
# PKCE (RFC 7636 §4)

SHA-256 is opaque (`sha256 : List UInt8 → List UInt8`). `ascii v` is the octet string
`ASCII(code_verifier)` of §4.2; the verifier grammar is ASCII.

`pkceCheck` is the token endpoint's PKCE check. Its result is not the endpoint's response to the
token request: §4.6 fixes that response only for unequal values.

> If the values are equal, the token endpoint MUST continue processing
> as normal (as defined by OAuth 2.0 [RFC6749]).  If the values are not
> equal, an error response indicating "invalid_grant" as described in
> Section 5.2 of [RFC6749] MUST be returned.

The check takes a `Verifier`, a string in the §4.1 grammar. RFC 7636 does not say whether the token
endpoint rejects a `code_verifier` outside that grammar before comparing, so such a string gets no
result here, in particular not the `invalid_grant` of a mismatch.
-/

namespace Rfc7636.Pkce

/-- The characters of an ASCII string literal, one per octet. -/
def lit (s : String) : List Char := s.toUTF8.data.toList.map fun b => Char.ofNat b.toNat

/-- RFC 3986 §2.3 `unreserved`, the §4.1 verifier alphabet (ASCII letters, digits, `-`, `.`, `_`,
`~`). -/
def unreserved (c : Char) : Bool :=
  c.isAlphanum || c == '-' || c == '.' || c == '_' || c == '~'

/-- Base64url without padding (Appendix A), read as characters: the RFC 7516 development's encoder
`Jose.B64.encode`, one character per output octet. -/
def b64UrlNoPad (bs : List UInt8) : List Char := (Jose.B64.encode bs).map fun b => Char.ofNat b.toNat

/-- Every character of an encoding is `unreserved`, so an `S256` challenge has the alphabet §4.2
gives `code-challenge`. -/
theorem b64UrlNoPad_unreserved (bs : List UInt8) : ∀ c ∈ b64UrlNoPad bs, unreserved c = true := by
  intro c hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
  obtain ⟨v, hv, rfl⟩ := Jose.B64.mem_encode hb
  have k : ∀ i : Fin 64, unreserved (Char.ofNat (Jose.B64.char i.val).toNat) = true := by
    decide +kernel
  exact k ⟨v, hv⟩

/-- RFC 7636 §4.1 `code-verifier = 43*128unreserved`. §4.2 gives `code-challenge` the same
grammar. -/
def verifierOk (v : List Char) : Bool :=
  decide (43 ≤ v.length) && decide (v.length ≤ 128) && v.all unreserved

/-- A `code_verifier` in the §4.1 grammar `code-verifier = 43*128unreserved`: the input of the §4.6
check. -/
abbrev Verifier : Type := {v : List Char // verifierOk v = true}

/-- A received `code_verifier` as a `Verifier`, or `none` when it is outside the §4.1 grammar. -/
def Verifier.ofChars? (v : List Char) : Option Verifier :=
  if h : verifierOk v = true then some ⟨v, h⟩ else none

/-- `Verifier.ofChars?` refuses exactly the strings outside the §4.1 grammar. -/
theorem Verifier.ofChars?_eq_none_iff (v : List Char) :
    Verifier.ofChars? v = none ↔ verifierOk v = false := by
  unfold Verifier.ofChars?
  split <;> simp_all

/-- `Verifier.ofChars? v` is `some w` exactly when `w` is the string `v`. -/
theorem Verifier.ofChars?_eq_some_iff (v : List Char) (w : Verifier) :
    Verifier.ofChars? v = some w ↔ w.val = v := by
  unfold Verifier.ofChars?
  split
  · constructor
    · rintro ⟨⟩
      rfl
    · obtain ⟨u, hu⟩ := w
      rintro rfl
      rfl
  · constructor
    · rintro ⟨⟩
    · obtain ⟨u, hu⟩ := w
      rintro rfl
      contradiction

/-- `ASCII(s)`: one octet per character. -/
def ascii (s : List Char) : List UInt8 := s.map fun c => UInt8.ofNat c.toNat

/-- §4.3 `code_challenge_method`: "S256" or "plain". -/
inductive Method where
  | plain
  | s256
  deriving DecidableEq, Repr

/-- §4.2: `plain` is the identity; `S256` is `BASE64URL-ENCODE(SHA256(ASCII(code_verifier)))`,
base64url without padding (Appendix A). -/
def transform (sha256 : List UInt8 → List UInt8) : Method → List Char → List Char
  | .plain, v => v
  | .s256, v => b64UrlNoPad (sha256 (ascii v))

/-- §4.6 with the §4.3 default: whether the verifier, transformed under the method bound to the
code, equals the stored challenge; an absent method means `plain`. -/
def verify (sha256 : List UInt8 → List UInt8) (m : Option Method) (challenge : List Char)
    (verifier : Verifier) : Bool :=
  transform sha256 (m.getD .plain) verifier.val == challenge

/-- §4.6: unequal values are answered with the RFC 6749 §5.2 error `invalid_grant`. -/
def mismatchError : List Char := lit "invalid_grant"

/-- The result of the PKCE check (§4.6), not the token endpoint's response to the token request.
Only `error` fixes that response; after `proceed`, the rest of the RFC 6749 processing decides it,
including whether a token is issued. -/
inductive PkceResult where
  /-- The values are equal: "the token endpoint MUST continue processing as normal (as defined by
  OAuth 2.0 [RFC6749])". -/
  | proceed
  /-- The values are not equal: "an error response indicating "invalid_grant" as described in
  Section 5.2 of [RFC6749] MUST be returned", with this `error` code. -/
  | error (code : List Char)
  deriving DecidableEq, Repr

/-- The §4.6 PKCE check of a §4.1 verifier: `proceed` when the values are equal, the error
`invalid_grant` when they are not. -/
def pkceCheck (sha256 : List UInt8 → List UInt8) (m : Option Method) (challenge : List Char)
    (verifier : Verifier) : PkceResult :=
  if verify sha256 m challenge verifier then .proceed else .error mismatchError

/-- §4.6: the PKCE check lets the request proceed exactly when the transformed verifier equals the
stored challenge. -/
theorem pkceCheck_eq_proceed_iff (sha256 : List UInt8 → List UInt8) (m : Option Method)
    (challenge : List Char) (verifier : Verifier) :
    pkceCheck sha256 m challenge verifier = .proceed ↔
      transform sha256 (m.getD .plain) verifier.val = challenge := by
  unfold pkceCheck verify
  split <;> simp_all

/-- §4.6: the PKCE check returns `invalid_grant` exactly when the transformed verifier differs from
the stored challenge. -/
theorem pkceCheck_eq_error_iff (sha256 : List UInt8 → List UInt8) (m : Option Method)
    (challenge : List Char) (verifier : Verifier) :
    pkceCheck sha256 m challenge verifier = .error mismatchError ↔
      transform sha256 (m.getD .plain) verifier.val ≠ challenge := by
  unfold pkceCheck verify
  split <;> simp_all

end Rfc7636.Pkce
