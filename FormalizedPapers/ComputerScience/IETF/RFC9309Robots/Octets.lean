/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Std

/-!
# RFC 9309 octets

Lexical classes from section 2.2. All offsets and sizes count octets, not Unicode scalars.
-/

set_option autoImplicit false

namespace Robots

/-- UTF-8 bytes of a Lean string, for callers that already have valid Unicode. -/
def octets (s : String) : List UInt8 := s.toUTF8.data.toList

/-- The two whitespace octets in the published ABNF. -/
def isWS (b : UInt8) : Bool := decide (b = 0x20 ∨ b = 0x09)

/-- The product-token alphabet; digits are deliberately absent. -/
def isIdentifierByte (b : UInt8) : Bool :=
  decide ((0x41 ≤ b ∧ b ≤ 0x5a) ∨ (0x61 ≤ b ∧ b ≤ 0x7a) ∨ b = 0x2d ∨ b = 0x5f)

/-- A nonempty product token, as opposed to the wildcard user-agent record. -/
def validIdentifier (bs : List UInt8) : Bool :=
  !bs.isEmpty && bs.all isIdentifierByte

/-- ASCII-only case folding, used for field names and product-token matching. -/
def foldAscii (b : UInt8) : UInt8 :=
  if 0x41 ≤ b && b ≤ 0x5a then b + 0x20 else b

/-- Case-insensitive equality on the protocol's ASCII identifiers. -/
def sameAgent (a b : List UInt8) : Bool := decide (a.map foldAscii = b.map foldAscii)

/-- UTF-8 continuation octets. -/
private def isTail (b : UInt8) : Bool := 0x80 ≤ b && b ≤ 0xbf

/-- RFC 3629 UTF-8, with a caller-supplied ASCII class (RFC 9309 section 2.2). -/
def validUtf8With (ascii : UInt8 → Bool) : List UInt8 → Bool
  | [] => true
  | b :: bs =>
    if b < 0x80 then ascii b && validUtf8With ascii bs
    else if 0xc2 ≤ b && b ≤ 0xdf then
      match bs with
      | c :: cs => isTail c && validUtf8With ascii cs
      | _ => false
    else if 0xe0 ≤ b && b ≤ 0xef then
      match bs with
      | c :: d :: cs =>
        let second := if b = 0xe0 then 0xa0 ≤ c && c ≤ 0xbf
          else if b = 0xed then 0x80 ≤ c && c ≤ 0x9f else isTail c
        second && isTail d && validUtf8With ascii cs
      | _ => false
    else if 0xf0 ≤ b && b ≤ 0xf4 then
      match bs with
      | c :: d :: e :: cs =>
        let second := if b = 0xf0 then 0x90 ≤ c && c ≤ 0xbf
          else if b = 0xf4 then 0x80 ≤ c && c ≤ 0x8f else isTail c
        second && isTail d && isTail e && validUtf8With ascii cs
      | _ => false
    else false

/-- The published numeric ABNF includes DEL (0x7f), despite its `noctl` name. -/
def validPathChars : List UInt8 → Bool :=
  validUtf8With fun b => decide (b = 0x21 ∨ b = 0x22 ∨ (0x24 ≤ b ∧ b ≤ 0x7f))

/-- Text allowed after the comment marker, excluding the line terminator. §2.2 defines
`comment = "#" *(UTF8-char-noctl / WS / "#")`, so a comment may contain a further `#`. -/
def validComment : List UInt8 → Bool :=
  validUtf8With fun b => isWS b || (0x21 ≤ b && b ≤ 0x7f)

/-- RFC 3986 unreserved ASCII octets. -/
def isUnreserved (b : UInt8) : Bool :=
  isIdentifierByte b || decide ((0x30 ≤ b ∧ b ≤ 0x39) ∨ b = 0x2e ∨ b = 0x7e)

/-- The numeric value of an ASCII hexadecimal digit, with both cases accepted. -/
def hexValue (b : UInt8) : Option Nat :=
  if 0x30 ≤ b && b ≤ 0x39 then some (b.toNat - 0x30)
  else if 0x41 ≤ b && b ≤ 0x46 then some (b.toNat - 0x41 + 10)
  else if 0x61 ≤ b && b ≤ 0x66 then some (b.toNat - 0x61 + 10)
  else none

/-- Uppercase percent encoding of exactly one octet. -/
def percentEncode (b : UInt8) : List UInt8 :=
  let digit := fun n => UInt8.ofNat (if n < 10 then 0x30 + n else 0x41 + n - 10)
  [0x25, digit (b.toNat / 16), digit (b.toNat % 16)]

/-- An escaped reserved octet must not be confused with URI or pattern syntax. -/
inductive Lexeme where
  | raw (byte : UInt8)
  | escaped (byte high low : UInt8)
  deriving DecidableEq, Repr

/-- Recognize escapes without losing their original hex spelling. Malformed `%` stays data. -/
def lexOctets : List UInt8 → List Lexeme
  | b :: h :: l :: rest =>
    if b = 0x25 then
      match hexValue h, hexValue l with
      | some high, some low =>
        .escaped (UInt8.ofNat (16 * high + low)) h l :: lexOctets rest
      | _, _ => .raw b :: lexOctets (h :: l :: rest)
    else .raw b :: lexOctets (h :: l :: rest)
  | bs => bs.map Lexeme.raw
termination_by bs => bs.length

/-- Encode a data component, before inserting URI syntax delimiters (RFC 3986 section 2). -/
def encodeData (bs : List UInt8) : List UInt8 :=
  bs.flatMap fun b => if isUnreserved b then [b] else percentEncode b

/-- URI-only decoding follows the explicit wording; canonical mode also normalizes rule escapes. -/
inductive PercentPolicy where
  | uriOnly
  | canonical
  deriving DecidableEq, Repr

/-- Normalize one serialized octet, keeping URI delimiters separate from escaped data. -/
def normalizeLexeme (policy : PercentPolicy) (isRule : Bool) : Lexeme → List UInt8
  | .escaped b h l =>
    if isUnreserved b && (!isRule || policy == .canonical) then [b]
    else if policy == .canonical then percentEncode b else [0x25, h, l]
  | .raw b =>
    if b ≥ 0x80 ∨ b ≤ 0x20 ∨ b = 0x7f ∨ b = 0x2a ∨
        b = 0x24 ∨ b = 0x23 ∨ b = 0x25 then percentEncode b else [b]

/-- Comparison form of an already serialized URI path plus query, without a fragment. -/
def normalizeUri (policy : PercentPolicy) (bs : List UInt8) : List UInt8 :=
  (lexOctets bs).flatMap (normalizeLexeme policy false)

/-- Percent encoding always emits three ASCII octets. -/
theorem percentEncode_length (b : UInt8) : (percentEncode b).length = 3 := by
  rfl

/-- The URI side must decode an unreserved escape under either supported policy. -/
theorem normalizeLexeme_uri_unreserved (policy : PercentPolicy) (b h l : UInt8)
    (hb : isUnreserved b = true) : normalizeLexeme policy false (.escaped b h l) = [b] := by
  simp [normalizeLexeme, hb]

/-- An octet outside the unreserved set is encoded when it is data, not a delimiter. -/
theorem encodeData_single_reserved (b : UInt8) (hb : isUnreserved b = false) :
    encodeData [b] = percentEncode b := by
  simp [encodeData, hb]

end Robots
