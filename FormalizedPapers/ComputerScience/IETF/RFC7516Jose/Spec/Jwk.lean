/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC7516Jose.Base64Url

/-!
# JWK thumbprints of EC public keys (RFC 7638 §3; RFC 7518 §6.2.1)

The hash input is the JSON object of the required members `crv`, `kty`, `x`, `y`, in that
(lexicographic) order, with no whitespace, and values written without escaping (§3.3: a value
that needs escaping has no thumbprint). The digest is a parameter (SHA-256 in practice), and
the thumbprint is its base64url encoding.
-/

namespace Jose.Jwk

/-- A JSON string written without escaping. -/
def jsonStr (s : List UInt8) : List UInt8 := 0x22 :: s ++ [0x22]

/-- No quotation mark, reverse solidus or control character (RFC 7638 §3.3, RFC 7159 §7); octets
above 0x7f are not checked for UTF-8 validity. -/
def unescaped (s : List UInt8) : Bool := s.all fun c => c ≠ 0x22 && c ≠ 0x5c && 0x20 ≤ c

/-- The RFC 7638 §3.2–3.3 hash input of an EC public key. -/
def ecThumbprintInput (crv x y : List UInt8) : List UInt8 :=
  octets "{\"crv\":" ++ jsonStr crv ++ octets ",\"kty\":\"EC\",\"x\":" ++ jsonStr x ++
    octets ",\"y\":" ++ jsonStr y ++ octets "}"

/-- The thumbprint, when defined. -/
def ecThumbprint (H : List UInt8 → List UInt8) (crv x y : List UInt8) : Option (List UInt8) :=
  if unescaped crv && unescaped x && unescaped y then
    some (B64.encode (H (ecThumbprintInput crv x y)))
  else none

private theorem unescaped_char : ∀ v : Fin 64, (B64.char v.val ≠ 0x22 && B64.char v.val ≠ 0x5c &&
    decide (0x20 ≤ B64.char v.val)) = true := by decide

/-- Base64url text never needs JSON escaping. -/
theorem unescaped_encode (bs : List UInt8) : unescaped (B64.encode bs) = true := by
  unfold unescaped
  rw [List.all_eq_true]
  intro c hc
  obtain ⟨v, hv, rfl⟩ := B64.mem_encode hc
  exact unescaped_char ⟨v, hv⟩

/-- The members a private EC key adds (RFC 7518 §6.2.2): a JWK with `d` is a private key. -/
def isPrivateEc (members : List (List UInt8)) : Bool := members.any (· = octets "d")

end Jose.Jwk
