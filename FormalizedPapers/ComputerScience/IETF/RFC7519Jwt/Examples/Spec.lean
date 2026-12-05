/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC7519Jwt.Spec

/-! Kernel-checked cases for the compact split and the acceptance rules. -/

namespace JwtTest

open Jose Rfc7519.Jwt Rfc7519.Jwt.Spec

/-- RFC 7515 §5.2 step 1: exactly two periods give three segments, an empty one included (an
unsecured JWS has an empty signature); one or three periods do not. -/
theorem compact_split_cases :
    compactSplit (octets "aaa.bbb.ccc") = some (octets "aaa", octets "bbb", octets "ccc") ∧
    compactSplit (octets "a.b.") = some (octets "a", octets "b", []) ∧
    compactSplit (octets "aaa.bbb") = none ∧ compactSplit (octets "a.b.c.d") = none := by
  decide +kernel

/-- The split is linear in its input: a 300-octet first segment splits in the kernel. -/
theorem compact_split_long_header :
    (compactSplit (List.replicate 300 0x61 ++ octets ".b.c")).isSome = true := by
  decide +kernel

/-- RFC 7519 §4.1.4: accepted before `exp`, and within the leeway after it; an absent `exp`
passes. -/
theorem exp_cases :
    expOk 10 0 (some 11) = true ∧ expOk 11 0 (some 11) = false ∧ expOk 11 5 (some 11) = true ∧
    expOk 10 0 none = true := by
  decide

/-- RFC 7519 §4.1.5: accepted at or after `nbf`, and within the leeway before it; an absent
`nbf` passes. -/
theorem nbf_cases :
    nbfOk 10 0 (some 10) = true ∧ nbfOk 9 0 (some 10) = false ∧ nbfOk 9 1 (some 10) = true ∧
    nbfOk 9 0 none = true := by
  decide

/-- RFC 7519 §4.1.3: the principal must be one of the audiences; one with no identity is
rejected. -/
theorem aud_cases :
    audOk (some (octets "me")) [octets "you", octets "me"] = true ∧
    audOk (some (octets "me")) [octets "you"] = false ∧ audOk none [octets "me"] = false := by
  decide +kernel

/-- RFC 7519 §2: a value without a colon is any string, and a value with one must be a URI, so
`:foo` (no scheme) and the relative reference `//a.example:80` are not StringOrURI values. -/
theorem string_or_uri_cases :
    stringOrURI (octets "foo") = true ∧ stringOrURI (octets "https://a.example") = true ∧
    stringOrURI (octets "urn:example:aud") = true ∧ stringOrURI (octets ":foo") = false ∧
    stringOrURI (octets "//a.example:80") = false := by
  decide +kernel

/-- RFC 7519 §4.1.3 with §2: an `aud` value that is not a StringOrURI rejects the JWT, even when
it is the principal's identity. -/
theorem aud_string_or_uri_cases :
    audOk (some (octets "https://a.example")) [octets "https://a.example"] = true ∧
    audOk (some (octets ":foo")) [octets ":foo"] = false ∧
    audOk (some (octets "me")) [octets "me", octets ":foo"] = false := by
  decide +kernel

/-- RFC 8725 §3.1: the header's `alg` must be the expected one, so `none` is refused. -/
theorem alg_cases :
    algOk (octets "RS256") ⟨octets "none", none⟩ = false ∧
    algOk (octets "RS256") ⟨octets "RS256", none⟩ = true := by
  decide +kernel

/-- RFC 7515 §4.1.11: a `crit` naming an extension fails here; an absent `crit` passes, and so
does `[]`, which producers MUST NOT send (rejecting it is a recipient MAY). -/
theorem crit_cases :
    critOk ⟨octets "RS256", some [octets "exp"]⟩ = false ∧ critOk ⟨octets "RS256", none⟩ = true ∧
    critOk ⟨octets "RS256", some []⟩ = true := by
  decide +kernel

end JwtTest
