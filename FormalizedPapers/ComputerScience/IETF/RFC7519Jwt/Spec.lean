/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC7519Jwt.Bytes
import FormalizedPapers.ComputerScience.IETF.RFC3986Uri.Spec.Syntax

/-!
# Specification: RFC 7519, RFC 7515 and RFC 8725 acceptance rules

The decisions a validator must make once the compact serialization is split and decoded.
Times are integers (the integer subset of NumericDate, RFC 7519 §2). `leeway`, a natural
number of seconds, is the "small leeway" that RFC 7519 §4.1.4–4.1.5 permits. StringOrURI
values (RFC 7519 §2) are checked with the RFC 3986 development's URI syntax.
-/

namespace Rfc7519.Jwt

open Jose

/-- The decoded JOSE Header members these rules read: `alg` (RFC 7515 §4.1.1) and `crit`
(RFC 7515 §4.1.11), `none` when the header has no `crit` member. -/
structure Header where
  /-- The `alg` value. -/
  alg : List UInt8
  /-- The names listed in `crit`, if the member is present. -/
  crit : Option (List (List UInt8)) := none
  deriving DecidableEq, Repr

end Rfc7519.Jwt

namespace Rfc7519.Jwt.Spec

open Jose

/-- RFC 7519 §2: "StringOrURI: A JSON string value, with the additional requirement that while
arbitrary string values MAY be used, any value containing a ":" character MUST be a URI
[RFC3986]. StringOrURI values are compared as case-sensitive strings with no transformations or
canonicalizations applied."

A value without a colon passes. A value with one must be a URI, which RFC 3986 §1.1 defines as
"an identifier consisting of a sequence of characters matching the syntax rule named <URI> in
Section 3": the RFC 3986 development's `validUriReference` accepts it and its Appendix B
decomposition has a scheme, so a relative reference does not pass. -/
def stringOrURI (v : List UInt8) : Bool :=
  !v.any (fun b => decide (b = colon)) ||
    (Rfc3986Uri.validUriReference v && (Rfc3986Uri.split v).scheme.isSome)

/-- `stringOrURI` holds exactly when a value that contains a colon is a URI: a valid URI
reference whose decomposition has a scheme. -/
theorem stringOrURI_eq_true {v : List UInt8} :
    stringOrURI v = true ↔
      (colon ∈ v → Rfc3986Uri.validUriReference v = true ∧
        (Rfc3986Uri.split v).scheme.isSome = true) := by
  unfold stringOrURI
  cases hc : v.any (fun b => decide (b = colon)) with
  | false =>
    have hn : colon ∉ v := fun m => by simpa using List.any_eq_false.1 hc colon m
    simp [hn]
  | true =>
    obtain ⟨b, hb, e⟩ := List.any_eq_true.1 hc
    have hm : colon ∈ v := (of_decide_eq_true e) ▸ hb
    simp [hm]

/-- RFC 7519 §4.1.3 with §2: when `aud` is present, its values are StringOrURI values, and the
processing principal must identify itself with one of them, compared as octet strings, or the
JWT is rejected. The RFC 7516 development's `Jwt.audOk` reads `aud` as a parsed JSON value and
does not check StringOrURI syntax; this check takes the values of `aud` and the principal's
identity, `none` when it has none, and rejects a value that is not a StringOrURI. -/
def audOk (me : Option (List UInt8)) (auds : List (List UInt8)) : Bool :=
  auds.all stringOrURI &&
    match me with
    | some m => auds.any (fun a => decide (a = m))
    | none => false

/-- `audOk` holds exactly when every `aud` value is a StringOrURI and the principal has an
identity that is one of them. -/
theorem audOk_eq_true {me : Option (List UInt8)} {auds : List (List UInt8)} :
    audOk me auds = true ↔
      (∀ a ∈ auds, stringOrURI a = true) ∧ ∃ m, me = some m ∧ m ∈ auds := by
  cases me with
  | none => simp [audOk]
  | some m => simp [audOk, List.all_eq_true, List.any_eq_true]

/-- RFC 7519 §4.1.4: the current time must be before `exp` (plus leeway); an absent `exp`
passes. Unlike the RFC 7516 development's `Jwt.timeOk`, which compares JSON NumericDate values
(fractions included) without leeway, times here are integers and the leeway is explicit. -/
def expOk (now : Int) (leeway : Nat) : Option Int → Bool
  | none => true
  | some e => decide (now < e + leeway)

/-- RFC 7519 §4.1.5: the current time must be at or after `nbf` (minus leeway); an absent `nbf`
passes. -/
def nbfOk (now : Int) (leeway : Nat) : Option Int → Bool
  | none => true
  | some n => decide (n - leeway ≤ now)

/-- RFC 7515 §5.2 step 8 and RFC 8725 §3.1: the header's `alg` names the algorithm the
recipient uses, given by its `alg` value `expected`. -/
def algOk (expected : List UInt8) (hdr : Header) : Bool := decide (hdr.alg = expected)

/-- RFC 7515 §4.1.11: every name in `crit` must be an extension the recipient understands.
This reference understands no extension, so a non-empty `crit` fails. An empty `crit` passes:
"Producers MUST NOT use the empty list "[]" as the "crit" value." is a producer-side MUST NOT,
and §4.1.11 lets a recipient consider a JWS that violates a constraint on `crit` invalid (a
MAY); this check does not reject `[]`. -/
def critOk (hdr : Header) : Bool :=
  match hdr.crit with
  | none => true
  | some names => names.isEmpty

end Rfc7519.Jwt.Spec
