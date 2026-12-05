/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC7516Jose.Bytes

set_option maxRecDepth 4000

/-!
# Octet strings and the string primitives the specifications use

Values are lists of octets (`UInt8`); lengths are `Nat`. The helpers are list splitting,
ASCII case folding, whitespace trimming and decimal digits. `octets`, `splitBy` and its lemmas are
the RFC 7516 development's (`Jose.octets`, `Jose.splitBy`), reused here; `splitLimit2` adds a limit of
two parts.
-/

namespace Rfc5545

export Jose (octets splitBy splitBy_of_not_mem splitBy_append splitBy_ne_nil
  splitBy_not_mem intercalate_splitBy)

/-- Lean 4.35 resolves `BEq UInt8` through `Std.LinearOrderPackage`, whose proof
uses `Classical.choice`; every `==` on bytes would then carry that axiom. This
package compares bytes through their decidable equality instead, so the whole
development stays constructive. -/
scoped instance (priority := 10000) instBEqUInt8 : BEq UInt8 := ⟨fun a b => decide (a = b)⟩

/-- `==` on bytes is equality; scoped to `Rfc5545`. -/
scoped instance : LawfulBEq UInt8 where
  eq_of_beq h := of_decide_eq_true h
  rfl := by simp [BEq.beq]

/-- The same for `Int`, whose `BEq` instance comes from the same package. -/
scoped instance (priority := 10000) instBEqInt : BEq Int := ⟨fun a b => decide (a = b)⟩

/-- `==` on integers is equality; scoped to `Rfc5545`. -/
scoped instance : LawfulBEq Int where
  eq_of_beq h := of_decide_eq_true h
  rfl := by simp [BEq.beq]

/-- Integer equality as a `Bool` equation, without the default simp set. -/
theorem beq_true_of_eq_int {a b : Int} (h : a = b) : (a == b) = true :=
  decide_eq_true h

/-- Integer inequality as a `Bool` equation. -/
theorem beq_false_of_ne_int {a b : Int} (h : a ≠ b) : (a == b) = false :=
  decide_eq_false h

/-- Byte inequality as a `Bool` equation, without the default simp set. -/
theorem byteBeq_false {a b : UInt8} (h : a ≠ b) : (a == b) = false :=
  decide_eq_false h

/-- Byte equality as a `Bool` equation. -/
theorem byteBeq_true {a b : UInt8} (h : a = b) : (a == b) = true :=
  decide_eq_true h


/-- CR, the first octet of an RFC line break. -/
abbrev cr : UInt8 := 0x0d
/-- LF, the second octet of an RFC line break. -/
abbrev lf : UInt8 := 0x0a
/-- SPACE. -/
abbrev sp : UInt8 := 0x20
/-- HTAB. -/
abbrev htab : UInt8 := 0x09
/-- SEMICOLON, the iCalendar parameter and rule-part separator. -/
abbrev semi : UInt8 := 0x3b
/-- COLON, the iCalendar name/value separator. -/
abbrev colon : UInt8 := 0x3a
/-- COMMA, the iCalendar list separator. -/
abbrev comma : UInt8 := 0x2c
/-- DQUOTE, which opens and closes an iCalendar quoted parameter value. -/
abbrev dquote : UInt8 := 0x22
/-- EQUALS, the separator inside a parameter and an RRULE rule part. -/
abbrev eq : UInt8 := 0x3d
/-- REVERSE SOLIDUS, which starts an iCalendar TEXT escape. -/
abbrev backslash : UInt8 := 0x5c
/-- Split at the first separator only: at most two parts, the second keeping any later separator. -/
def splitLimit2 (sep : UInt8) (t : List UInt8) : List (List UInt8) :=
  match splitBy sep t with
  | a :: b :: rest => [a, List.intercalate [sep] (b :: rest)]
  | parts => parts

/-- With limit 2, a separator after the first one stays inside the second part. -/
theorem splitLimit2_append {sep : UInt8} {a : List UInt8} (ha : sep ∉ a) (r : List UInt8) :
    splitLimit2 sep (a ++ sep :: r) = [a, r] := by
  unfold splitLimit2
  rw [splitBy_append _ ha]
  cases e : splitBy sep r with
  | nil => exact absurd e (splitBy_ne_nil sep r)
  | cons s ss =>
    have := intercalate_splitBy sep r
    rw [e] at this
    simp [← this]

/-- With limit 2, a separator-free input is its own single part. -/
theorem splitLimit2_of_not_mem {sep : UInt8} {a : List UInt8} (ha : sep ∉ a) :
    splitLimit2 sep a = [a] := by
  unfold splitLimit2; rw [splitBy_of_not_mem ha]

/-- ASCII upper case. -/
def upper (c : UInt8) : UInt8 := if 0x61 ≤ c && c ≤ 0x7a then c - 0x20 else c

/-- ASCII lower case. -/
def lower (c : UInt8) : UInt8 := if 0x41 ≤ c && c ≤ 0x5a then c + 0x20 else c

/-- ASCII upper case of a whole string. -/
abbrev uppercase (s : List UInt8) : List UInt8 := s.map upper
/-- ASCII lower case of a whole string. -/
abbrev lowercase (s : List UInt8) : List UInt8 := s.map lower

private theorem lower_upper_fin :
    ∀ c : Fin 256, lower (upper (UInt8.ofNat c.val)) = lower (UInt8.ofNat c.val) := by decide

/-- Upper casing before lower casing is lower casing: the two are inverse on ASCII
letters and the identity elsewhere. -/
theorem lower_upper (c : UInt8) : lower (upper c) = lower c := by
  have := lower_upper_fin ⟨c.toNat, c.toNat_lt_size⟩
  simpa using this

/-- Case-insensitive comparison of two ASCII strings. -/
abbrev eqCi (a b : List UInt8) : Bool := lowercase a == lowercase b

/-- The RFC 5234 `WSP` octets: SPACE and HTAB. -/
def isWsp (c : UInt8) : Bool := c = sp || c = htab

/-- An ASCII digit. -/
def isDigit (c : UInt8) : Bool := 0x30 ≤ c && c ≤ 0x39

/-- The numeric value of a run of ASCII digits, most significant first. -/
def digitsValue : List UInt8 → Nat
  | [] => 0
  | c :: cs => digitsValue cs + (c.toNat - 0x30) * 10 ^ cs.length


end Rfc5545
