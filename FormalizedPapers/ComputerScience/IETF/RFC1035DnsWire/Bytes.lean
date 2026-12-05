/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Lean

/-!
# Octets, network-order integers and ASCII classes

Shared vocabulary for the specification modules. Octet strings are `List UInt8`; integer fields
are `Nat`. RFC 1035 §2.3.2 sends integers in network order, most significant octet first.
-/

namespace DnsWire

/-- An octet string: wire data, a label, or text, octet by octet. -/
abbrev Bytes := List UInt8

/-- `b!"text"` is the UTF-8 octets of a string literal, as a list of octet literals; used for ASCII
text in statements and tests. It is a macro, so terms contain only numerals (core's
`String.toList` and term elaborators bring in `Classical.choice`). -/
scoped syntax "b!" str : term

macro_rules
  | `(b! $s:str) => do
    let lits : Array (Lean.TSyntax `term) :=
      (s.getString.toUTF8.toList.map fun c => ⟨(Lean.Syntax.mkNumLit (toString c.toNat)).raw⟩).toArray
    `(([$lits,*] : List UInt8))

/-- The value of two octets in network order. -/
def be16 (hi lo : UInt8) : Nat := hi.toNat * 256 + lo.toNat

/-- The 16-bit value at offset `i`, if both of its octets are present. -/
def readU16 (b : Bytes) (i : Nat) : Option Nat :=
  match b[i]?, b[i + 1]? with
  | some hi, some lo => some (be16 hi lo)
  | _, _ => none

/-- `n` modulo 2^16 as two octets in network order. -/
def u16 (n : Nat) : Bytes := [UInt8.ofNat (n / 256), UInt8.ofNat n]

theorem be16_lt (hi lo : UInt8) : be16 hi lo < 65536 := by
  have := hi.toNat_lt; have := lo.toNat_lt; unfold be16; omega

theorem readU16_u16 (n : Nat) (h : n < 65536) (b : Bytes) : readU16 (u16 n ++ b) 0 = some n := by
  simp only [readU16, u16, be16, List.cons_append, List.getElem?_cons_zero,
    List.getElem?_cons_succ, UInt8.toNat_ofNat', Option.some.injEq]
  omega

theorem length_u16 (n : Nat) : (u16 n).length = 2 := rfl

/-- `0`-`9`. -/
def isDigit (c : UInt8) : Bool := decide (48 ≤ c.toNat ∧ c.toNat ≤ 57)
/-- `A`-`Z`. -/
def isUpper (c : UInt8) : Bool := decide (65 ≤ c.toNat ∧ c.toNat ≤ 90)
/-- `A`-`Z` and `a`-`z`. -/
def isLetter (c : UInt8) : Bool := isUpper c || decide (97 ≤ c.toNat ∧ c.toNat ≤ 122)
/-- A letter or a digit. -/
def isLetDig (c : UInt8) : Bool := isLetter c || isDigit c
/-- A letter, a digit or `-`. -/
def isLDH (c : UInt8) : Bool := isLetDig c || decide (c.toNat = 45)

/-- RFC 4343 §3: case folding maps only the octets 0x41-0x5A to 0x61-0x7A. -/
def lower (c : UInt8) : UInt8 := if isUpper c then UInt8.ofNat (c.toNat + 32) else c

end DnsWire
