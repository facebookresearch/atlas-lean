/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8259Json.Spec.Parse

/-!
# String and number tokens (§6, §7, §10)

`serString` escapes exactly what §7 requires: quotation mark, reverse solidus
and U+0000–U+001F (as `\u00XX`). `stringBody_escape` shows the string reader
returns exactly the characters written, for every string. `serNum` writes a
number token as the reader returned it. No whole-value generator is
specified: no implementation's whole-value serializer is modeled.
-/

namespace Rfc8259Json.Spec

/-- Lowercase hexadecimal digit of `n < 16`. -/
def hexDigit (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b' | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

/-- §7 escaping of one character. -/
def escapeChar (c : Char) : List Char :=
  if c = '"' then ['\\', '"']
  else if c = '\\' then ['\\', '\\']
  else if c.toNat < 0x20 then ['\\', 'u', '0', '0', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)]
  else [c]

/-- §7 string token. -/
def serString (s : List Char) : List Char := '"' :: (s.flatMap escapeChar ++ ['"'])

/-- A number as the reader returns it: `int` is `0` or a nonzero digit and
more digits; a fraction and an exponent have digits only, at least one. -/
def _root_.Rfc8259Json.Num.readerShaped (n : Num) : Bool :=
  (match n.int with
   | ['0'] => true
   | c :: r => isDigit c && c != '0' && r.all isDigit
   | [] => false) &&
  n.frac.all isDigit &&
  (match n.exp with
   | none => true
   | some e => !e.digits.isEmpty && e.digits.all isDigit)

/-- §6 number token, as written: a number token when `n.readerShaped`. -/
def serNum (n : Num) : List Char :=
  (if n.neg then ['-'] else []) ++ n.int ++ (if n.frac.isEmpty then [] else '.' :: n.frac) ++
    match n.exp with
    | none => []
    | some e =>
      (if e.upper then 'E' else 'e') ::
        ((match e.sign with | none => [] | some true => ['-'] | some false => ['+']) ++ e.digits)


theorem hexVal_hexDigit : ∀ n, n < 16 → hexVal (hexDigit n) = some n := by decide

theorem hex4_control (c : Char) (h : c.toNat < 0x20) :
    hex4 '0' '0' (hexDigit (c.toNat / 16)) (hexDigit (c.toNat % 16)) = some c.toNat := by
  unfold hex4
  rw [hexVal_hexDigit _ (by omega), hexVal_hexDigit _ (by omega)]
  simp [hexVal]
  omega

/-- Reading one escaped character. -/
theorem stringBody_escapeChar (c : Char) (rest : List Char) :
    stringBody (escapeChar c ++ rest) = consChar c (stringBody rest) := by
  unfold escapeChar
  by_cases hq : c = '"'
  · subst hq; simp [stringBody_short, shortEscape]
  by_cases hb : c = '\\'
  · subst hb; simp [stringBody_short, shortEscape]
  by_cases hc : c.toNat < 0x20
  · simp only [hq, hb, hc, ite_false, ite_true, List.cons_append, List.nil_append]
    have hu : isHigh c.toNat = false := by simp [isHigh]; omega
    have hl : isLow c.toNat = false := by simp [isLow]; omega
    rw [stringBody_bmp _ _ _ _ _ _ (hex4_control c hc) hu hl, Char.ofNat_toNat]
  · simp only [hq, hb, hc, ite_false, List.cons_append, List.nil_append]
    have hun : isUnescaped c = true := by simp [isUnescaped, hq, hb]; omega
    exact stringBody_unescaped c rest hun

/-- The string reader returns exactly the characters `serString` wrote, and the
text after the token: every string round-trips. -/
theorem stringBody_escape (s r : List Char) :
    stringBody (s.flatMap escapeChar ++ '"' :: r) = some (s, r) := by
  induction s with
  | nil => simp [stringBody_quote]
  | cons c s ih =>
    rw [List.flatMap_cons, List.append_assoc, stringBody_escapeChar, ih]
    rfl

end Rfc8259Json.Spec
