/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Std

/-!
# Octets

RFC 9112 section 2.2: an HTTP/1.1 message is parsed as a sequence of octets. These byte
classes are used throughout the specification.
-/

set_option autoImplicit false

namespace Rfc9112

/-- An octet string, most significant octet first.

Octets are compared with `decide (a = b)`: Lean 4.35's default `BEq UInt8` and `BEq Int`
instances come from order packages built with `Classical.choice`, which this development
avoids. -/
abbrev Bytes := List UInt8

/-- UTF-8 octets of a Lean string literal; used only to write examples. -/
def octets (s : String) : Bytes := s.toUTF8.data.toList

/-- Carriage return. -/
abbrev CR : UInt8 := 0x0d
/-- Line feed. -/
abbrev LF : UInt8 := 0x0a
/-- Space. -/
abbrev SP : UInt8 := 0x20
/-- Horizontal tab. -/
abbrev HT : UInt8 := 0x09

/-- ASCII-only case folding (field names, RFC 9110 section 5.1; coding names, section 7). -/
def foldAscii (b : UInt8) : UInt8 := if 0x41 ≤ b && b ≤ 0x5a then b + 0x20 else b

/-- ASCII case-insensitive equality. -/
def eqFold (a b : Bytes) : Bool := decide (a.map foldAscii = b.map foldAscii)

/-- `DIGIT` (RFC 5234 appendix B.1). -/
def isDigit (b : UInt8) : Bool := 0x30 ≤ b && b ≤ 0x39

/-- `1*DIGIT`. -/
def isDigits (bs : Bytes) : Bool := !bs.isEmpty && bs.all isDigit

/-- `HEXDIG` with its value; ABNF strings are case-insensitive (RFC 5234 section 2.3). -/
def hexVal (b : UInt8) : Option Nat :=
  if 0x30 ≤ b && b ≤ 0x39 then some (b.toNat - 0x30)
  else if 0x41 ≤ b && b ≤ 0x46 then some (b.toNat - 0x37)
  else if 0x61 ≤ b && b ≤ 0x66 then some (b.toNat - 0x57)
  else none

/-- Decimal value of a digit string. -/
def decimal (ds : Bytes) : Nat := ds.foldl (fun n d => 10 * n + (d.toNat - 0x30)) 0

/-- Hexadecimal value of a hex-digit string. -/
def hexValue (ds : Bytes) : Nat := ds.foldl (fun n d => 16 * n + (hexVal d).getD 0) 0

/-- `OWS` octets (RFC 9110 section 5.6.3). -/
def isOWS (b : UInt8) : Bool := decide (b = SP) || decide (b = HT)

/-- `tchar` (RFC 9110 section 5.6.2). -/
def isTchar (b : UInt8) : Bool :=
  (0x30 ≤ b && b ≤ 0x39) || (0x41 ≤ b && b ≤ 0x5a) || (0x61 ≤ b && b ≤ 0x7a) ||
    [0x21, 0x23, 0x24, 0x25, 0x26, 0x27, 0x2a, 0x2b, 0x2d, 0x2e, 0x5e, 0x5f, 0x60, 0x7c,
      0x7e].any (fun x => decide (x = b))

/-- `field-vchar` (RFC 9110 section 5.5): `VCHAR` or `obs-text`. -/
def isFieldVchar (b : UInt8) : Bool := (0x21 ≤ b && b ≤ 0x7e) || 0x80 ≤ b

/-- Remove leading and trailing `OWS`. -/
def trimOWS (bs : Bytes) : Bytes := ((bs.dropWhile isOWS).reverse.dropWhile isOWS).reverse

end Rfc9112
