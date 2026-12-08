/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC3986Uri.Spec.Syntax
import FormalizedPapers.ComputerScience.IETF.RFC9309Robots.Octets

/-!
# IRI to URI mapping (RFC 3987 §3.1) and UTF-8 well-formedness (RFC 3629 §4)

RFC 3987 §3.1 step 2 maps an IRI to a URI by converting every `ucschar` and
`iprivate` character to UTF-8 and percent-encoding each of its octets. For an
IRI held as well-formed UTF-8, those characters are exactly the octets `≥ 0x80`;
ASCII octets are kept. `iriToUri` is total on octet strings; its RFC 3987 domain
is `validIriReference`, on which the image is a valid RFC 3986 URI reference.
-/

namespace Rfc3986Uri

/-- RFC 3629 §4 `UTF8-octets = *( UTF8-char )`: well-formed UTF-8 (no overlong forms, no surrogates,
nothing above U+10FFFF). It is the RFC 9309 development's `Robots.validUtf8With` with every ASCII
octet allowed. -/
def validUtf8 (s : Bytes) : Bool := Robots.validUtf8With (fun _ => true) s

/-- RFC 3987 §3.1 step 2: percent-encode every octet `≥ 0x80`, uppercase. -/
def iriToUri (s : Bytes) : Bytes := Cslib.Encoding.PercentEncoding.encode (fun b => b < 0x80) s

theorem encode_congr (k1 k2 : UInt8 → Bool) (s : Bytes) (h : ∀ b ∈ s, k1 b = k2 b) :
    Cslib.Encoding.PercentEncoding.encode k1 s = Cslib.Encoding.PercentEncoding.encode k2 s := by
  induction s with
  | nil => rfl
  | cons b rest ih =>
    simp only [Cslib.Encoding.PercentEncoding.encode, h b (by simp)]
    rw [ih (fun x hx => h x (by simp [hx]))]

theorem isUpperHex_lt (b : UInt8) : Cslib.Encoding.PercentEncoding.isUpperHex b = true → b < 0x80 := by
  revert b; apply forall_uint8; decide +kernel

/-- The mapping yields US-ASCII only, as a URI must. -/
theorem iriToUri_ascii (s : Bytes) : ∀ b ∈ iriToUri s, b < 0x80 := by
  intro b hb
  rcases Cslib.Encoding.PercentEncoding.encode_safe _ s b hb with h | h | h
  · simpa using h
  · subst h; decide
  · exact isUpperHex_lt b h

/-- An all-ASCII IRI is already a URI: the mapping is the identity. -/
theorem iriToUri_of_ascii (s : Bytes) (h : ∀ b ∈ s, b < 0x80) : iriToUri s = s := by
  induction s with
  | nil => rfl
  | cons b rest ih =>
    simp only [iriToUri, Cslib.Encoding.PercentEncoding.encode] at ih ⊢
    rw [ite_eq_left (by simpa using h b (by simp)), ih (fun x hx => h x (by simp [hx]))]

/-- Strict percent-decoding inverts the mapping on IRIs without a literal `%`. -/
theorem decode_iriToUri (s : Bytes) (h : 37 ∉ s) : Cslib.Encoding.PercentEncoding.decode (iriToUri s) = some s := by
  have : iriToUri s = Cslib.Encoding.PercentEncoding.encode (fun b => b < 0x80 && b != 37) s := by
    apply encode_congr
    intro b hb
    have : b ≠ 37 := fun e => h (e ▸ hb)
    simp [this]
  rw [this, Cslib.Encoding.PercentEncoding.decode_encode _ (by decide)]

/-! ## IRI references (RFC 3987 §2.2) -/

/-- Code points of an octet string read as UTF-8 (meaningful when `validUtf8`
holds; a truncated sequence yields its lead octet's value). -/
def codePoints : Bytes → List Nat
  | [] => []
  | b :: rest =>
    if b < 0x80 then b.toNat :: codePoints rest
    else if b < 0xE0 then
      match rest with
      | t :: r => ((b.toNat % 32) * 64 + t.toNat % 64) :: codePoints r
      | [] => [b.toNat]
    else if b < 0xF0 then
      match rest with
      | t1 :: t2 :: r => ((b.toNat % 16) * 4096 + (t1.toNat % 64) * 64 + t2.toNat % 64) :: codePoints r
      | _ => [b.toNat]
    else
      match rest with
      | t1 :: t2 :: t3 :: r =>
        ((b.toNat % 8) * 262144 + (t1.toNat % 64) * 4096 + (t2.toNat % 64) * 64 + t3.toNat % 64) ::
          codePoints r
      | _ => [b.toNat]

/-- RFC 3987 §2.2 `ucschar`. -/
def isUcschar (cp : Nat) : Bool :=
  (0xA0 ≤ cp && cp ≤ 0xD7FF) || (0xF900 ≤ cp && cp ≤ 0xFDCF) || (0xFDF0 ≤ cp && cp ≤ 0xFFEF) ||
  (0x10000 ≤ cp && cp < 0xE0000 && cp % 0x10000 ≤ 0xFFFD) || (0xE1000 ≤ cp && cp ≤ 0xEFFFD)

/-- RFC 3987 §2.2 `iprivate`, allowed only in `iquery`. -/
def isIprivate (cp : Nat) : Bool :=
  (0xE000 ≤ cp && cp ≤ 0xF8FF) || (0xF0000 ≤ cp && cp ≤ 0xFFFFD) || (0x100000 ≤ cp && cp ≤ 0x10FFFD)

/-- RFC 3987 §2.2 `IRI-reference`: well-formed UTF-8 whose non-ASCII code points
are `ucschar`, or `iprivate` inside the query, and whose §3.1 mapping is a valid
RFC 3986 URI reference. The IRI productions are the URI productions with
`ucschar` added wherever `unreserved` may appear and `iprivate` added to the
query, and the mapping replaces exactly those characters by `pct-encoded`
triplets, so the last condition checks the IRI grammar. ASCII characters a URI
forbids (space, `<`, `"`, ...) make the reference invalid; the optional §3.1
treatment of them is not modeled. -/
def validIriReference (s : Bytes) : Bool :=
  let c := split s
  let outsideQuery := schemePart c.scheme ++ authPart c.authority ++ c.path ++ fragPart c.fragment
  validUtf8 s && (codePoints s).all (fun cp => cp < 0x80 || isUcschar cp || isIprivate cp) &&
  !(codePoints outsideQuery).any isIprivate && validUriReference (iriToUri s)

/-- §3.1: a valid IRI reference maps to a valid URI reference, all ASCII. -/
theorem iriToUri_valid (s : Bytes) (h : validIriReference s = true) :
    validUriReference (iriToUri s) = true ∧ ∀ b ∈ iriToUri s, b < 0x80 := by
  refine ⟨?_, iriToUri_ascii s⟩
  simp only [validIriReference, Bool.and_eq_true] at h
  exact h.2

end Rfc3986Uri
