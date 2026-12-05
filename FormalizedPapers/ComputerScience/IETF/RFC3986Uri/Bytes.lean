/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Octets, character classes and string helpers

RFC 3986 defines URI syntax over US-ASCII characters (§2, Appendix A); the
modeled implementation, folly, operates on C++ byte strings. Every string in this
package is a list of octets.
-/

namespace Rfc3986Uri

/-- A byte string. -/
abbrev Bytes := List UInt8

/-- Octet equality as `decide (a = b)`. Core's default `BEq UInt8` comes from
the order package, whose construction uses `Classical.choice`; this instance is
axiom-free and lawful, and every `==`/`!=` on octets, octet lists and
`Option UInt8` in the package resolves to it. The instances are scoped to
`Rfc3986Uri`: modules in that namespace, and modules that `open scoped Rfc3986Uri`,
use them; other importers keep core's instance. -/
scoped instance (priority := high) instBEqUInt8Decide : BEq UInt8 := instBEqOfDecidableEq

/-- Lawfulness and reflexivity of `instBEqUInt8Decide`, proved without
classical axioms (the core instances found otherwise go through the order
package). -/
scoped instance (priority := high) instLawfulBEqUInt8Decide : LawfulBEq UInt8 where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

scoped instance (priority := high) instReflBEqUInt8Decide : ReflBEq UInt8 := ⟨decide_eq_true rfl⟩

/-- The UTF-8 octets of a string literal, used for constants and test vectors
(`String.toList` would pull in `Classical.choice`). -/
def ascii (s : String) : Bytes := s.toUTF8.data.toList

/-- `ALPHA` (RFC 5234 Appendix B.1). -/
def isAlpha (c : UInt8) : Bool := (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122)

/-- `DIGIT`. -/
def isDigit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57

/-- `HEXDIG`; RFC 3986 §2.1 makes hex digits case-insensitive. -/
def isHexDig (c : UInt8) : Bool := isDigit c || (65 ≤ c && c ≤ 70) || (97 ≤ c && c ≤ 102)

/-- RFC 3986 §2.3 `unreserved = ALPHA / DIGIT / "-" / "." / "_" / "~"`; the RFC 9309
development's `Robots.isUnreserved` is the same predicate (`Pct.isUnreserved_eq_robots`). -/
def isUnreserved (c : UInt8) : Bool :=
  isAlpha c || isDigit c || c == 45 || c == 46 || c == 95 || c == 126

/-- RFC 3986 §2.2 `sub-delims = "!" / "$" / "&" / "'" / "(" / ")" / "*" / "+" / "," / ";" / "="`. -/
def isSubDelim (c : UInt8) : Bool := (ascii "!$&'()*+,;=").contains c

/-- RFC 3986 §2.2 `gen-delims = ":" / "/" / "?" / "#" / "[" / "]" / "@"`. -/
def isGenDelim (c : UInt8) : Bool := (ascii ":/?#[]@").contains c

/-- RFC 3986 §3.3 `pchar` minus `pct-encoded`: the literal bytes a path segment
may hold. -/
def isPcharLit (c : UInt8) : Bool := isUnreserved c || isSubDelim c || c == 58 || c == 64

/-- RFC 4343 §3: DNS case-insensitivity folds exactly the 26 ASCII letters;
every other octet is compared as is. -/
def toLowerAscii (c : UInt8) : UInt8 := if 65 ≤ c && c ≤ 90 then c + 32 else c

/-- ASCII-lowercase a byte string (RFC 4343 §3, RFC 3986 §6.2.2.1). -/
def lowerAscii (s : Bytes) : Bytes := s.map toLowerAscii

/-- RFC 4343 §3 on already-decoded ASCII labels in dotted form: a lookup name
matches a stored name when they agree after folding ASCII letters, in either
case direction; other octets must be equal. A label holding a decoded `.`
octet cannot be told from a label boundary here, so such labels are outside
the model, as are master-file escapes, label types and lengths and the root
label. -/
def dnsNameEq (a b : Bytes) : Bool := lowerAscii a == lowerAscii b

theorem dnsNameEq_iff (a b : Bytes) : dnsNameEq a b = true ↔ lowerAscii a = lowerAscii b := by
  simp [dnsNameEq]

theorem forall_uint8 (P : UInt8 → Prop) (h : ∀ k < 256, P (UInt8.ofNat k)) : ∀ b, P b := by
  intro b
  have := h b.toNat b.toNat_lt
  simpa using this

theorem toLowerAscii_idem (c : UInt8) : toLowerAscii (toLowerAscii c) = toLowerAscii c := by
  revert c
  apply forall_uint8
  decide +kernel

/-- RFC 4343 §3: octets outside `A`..`Z` are never changed by case folding;
in particular no non-ASCII octet is folded. -/
theorem toLowerAscii_of_not_upper (c : UInt8) (h : ¬(65 ≤ c ∧ c ≤ 90)) :
    toLowerAscii c = c := by
  unfold toLowerAscii
  simp_all

theorem lowerAscii_idem (s : Bytes) : lowerAscii (lowerAscii s) = lowerAscii s := by
  simp [lowerAscii, Function.comp_def, toLowerAscii_idem]

theorem lowerAscii_append (a b : Bytes) : lowerAscii (a ++ b) = lowerAscii a ++ lowerAscii b := by
  simp [lowerAscii]

end Rfc3986Uri
