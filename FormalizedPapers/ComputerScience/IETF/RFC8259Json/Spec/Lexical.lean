/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8259Json.Spec.Value

/-!
# RFC 8259 lexical rules: whitespace (§2), numbers (§6), strings (§7)

Text is a list of Unicode scalar values (§8.1: JSON text is UTF-8, so a valid
text decodes to such a list). Each scanner reads one token at the head of the
text and returns it with the rest of the text.
-/

namespace Rfc8259Json.Spec

/-- §2 `ws = *( %x20 / %x09 / %x0A / %x0D )`. -/
def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- Drops leading insignificant whitespace (§2). -/
def skipWs (s : List Char) : List Char := s.dropWhile isWs

/-- RFC 5234 `DIGIT = %x30-39`. -/
def isDigit (c : Char) : Bool := 48 ≤ c.toNat && c.toNat ≤ 57

/-- `Num.FiniteExact`, computed without the powers of ten a long exponent
would make: a nonzero magnitude with an exponent of 309 or more exceeds the
threshold, and a magnitude with fewer digits than its negative exponent is
below 1 (`roundsFinite_iff`). -/
def _root_.Rfc8259Json.Num.roundsFinite (n : Num) : Bool :=
  if n.mantissa = 0 then true
  else if 0 ≤ n.exponent then
    decide (n.exponent.toNat < 309) && decide (n.mantissa * 10 ^ n.exponent.toNat < binary64Overflow)
  else if (n.int ++ n.frac).length ≤ (-n.exponent).toNat ∧ (n.int ++ n.frac).all isDigit = true then true
  else decide (n.mantissa < binary64Overflow * 10 ^ (-n.exponent).toNat)

theorem digitsValue_foldl (ds : List Char) (acc : Nat) :
    ds.foldl (fun acc c => acc * 10 + (c.toNat - 48)) acc = acc * 10 ^ ds.length + digitsValue ds := by
  induction ds generalizing acc with
  | nil => simp [digitsValue]
  | cons c ds ih =>
    simp only [List.foldl_cons, digitsValue, List.length_cons]
    rw [ih, ih (0 * 10 + (c.toNat - 48))]
    simp [Nat.pow_succ, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.add_assoc]

theorem digitsValue_cons (c : Char) (ds : List Char) :
    digitsValue (c :: ds) = (c.toNat - 48) * 10 ^ ds.length + digitsValue ds := by
  simp only [digitsValue, List.foldl_cons]
  rw [digitsValue_foldl]
  simp [digitsValue]

theorem digitsValue_lt (ds : List Char) (h : ds.all isDigit = true) : digitsValue ds < 10 ^ ds.length := by
  induction ds with
  | nil => simp [digitsValue]
  | cons c ds ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hc : c.toNat - 48 ≤ 9 := by simp [isDigit] at h; omega
    have hv := ih h.2
    rw [digitsValue_cons, List.length_cons, Nat.pow_succ]
    have : (c.toNat - 48) * 10 ^ ds.length ≤ 9 * 10 ^ ds.length := Nat.mul_le_mul_right _ hc
    omega

theorem overflow_pos : 0 < binary64Overflow := by unfold binary64Overflow; decide +kernel

set_option exponentiation.threshold 400 in
theorem overflow_le_pow (e : Nat) (h : 309 ≤ e) : binary64Overflow ≤ 10 ^ e := by
  have h1 : binary64Overflow ≤ 10 ^ 309 := by unfold binary64Overflow; decide +kernel
  exact Nat.le_trans h1 (Nat.pow_le_pow_right (by decide) h)

/-- `roundsFinite` decides `FiniteExact`. -/
theorem roundsFinite_iff (n : Num) : n.roundsFinite = true ↔ n.FiniteExact := by
  unfold Num.roundsFinite Num.FiniteExact
  have hT := overflow_pos
  by_cases hm : n.mantissa = 0
  · simp only [hm, ite_true, Nat.zero_mul, true_iff]
    split
    · exact hT
    · exact Nat.mul_pos hT (Nat.pow_pos (by decide))
  · simp only [hm, ite_false]
    by_cases he : 0 ≤ n.exponent
    · simp only [he, ite_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        apply Decidable.byContradiction
        intro hlt
        have hp := overflow_le_pow n.exponent.toNat (by omega)
        have : 10 ^ n.exponent.toNat ≤ n.mantissa * 10 ^ n.exponent.toNat :=
          Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm)
        omega
    · simp only [he, ite_false]
      split
      · rename_i hs
        simp only [true_iff]
        have hlt := digitsValue_lt _ hs.2
        have hpow : 10 ^ (n.int ++ n.frac).length ≤ 10 ^ (-n.exponent).toNat :=
          Nat.pow_le_pow_right (by decide) hs.1
        have : 10 ^ (-n.exponent).toNat ≤ binary64Overflow * 10 ^ (-n.exponent).toNat :=
          Nat.le_mul_of_pos_left _ hT
        unfold Num.mantissa
        omega
      · simp

/-- §6 `int = zero / ( digit1-9 *DIGIT )`. -/
def scanInt : List Char → Option (List Char × List Char)
  | [] => none
  | c :: r =>
    if c = '0' then some (['0'], r)
    else if isDigit c then some (c :: r.takeWhile isDigit, r.dropWhile isDigit)
    else none

/-- §6 `[ frac ]`, `frac = decimal-point 1*DIGIT`. A decimal point with no
digit after it can start no valid continuation, so it is rejected here. -/
def scanFrac (s : List Char) : Option (List Char × List Char) :=
  match s with
  | c :: r =>
    if c = '.' then
      if (r.takeWhile isDigit).isEmpty then none else some (r.takeWhile isDigit, r.dropWhile isDigit)
    else some ([], s)
  | [] => some ([], [])

/-- `[ minus / plus ]` after the exponent letter. -/
def scanSign (s : List Char) : Option Bool × List Char :=
  match s with
  | c :: r => if c = '-' then (some true, r) else if c = '+' then (some false, r) else (none, s)
  | [] => (none, [])

/-- §6 `[ exp ]`, `exp = e [ minus / plus ] 1*DIGIT`, `e = %x65 / %x45`. -/
def scanExp (s : List Char) : Option (Option Exp × List Char) :=
  match s with
  | c :: r =>
    if c = 'e' ∨ c = 'E' then
      let r' := (scanSign r).2
      if (r'.takeWhile isDigit).isEmpty then none
      else some (some ⟨decide (c = 'E'), (scanSign r).1, r'.takeWhile isDigit⟩, r'.dropWhile isDigit)
    else some (none, s)
  | [] => some (none, [])

/-- `[ minus ]`. -/
def scanMinus (s : List Char) : Bool × List Char :=
  match s with
  | c :: r => if c = '-' then (true, r) else (false, s)
  | [] => (false, [])

/-- §6 `number = [ minus ] int [ frac ] [ exp ]`, read greedily. -/
def scanNumber (s : List Char) : Option (Num × List Char) :=
  match scanInt (scanMinus s).2 with
  | none => none
  | some (i, s₂) =>
    match scanFrac s₂ with
    | none => none
    | some (f, s₃) =>
      match scanExp s₃ with
      | none => none
      | some (e, s₄) => some (⟨(scanMinus s).1, i, f, e⟩, s₄)

/-- §7 `unescaped = %x20-21 / %x23-5B / %x5D-10FFFF`. -/
def isUnescaped (c : Char) : Bool := 0x20 ≤ c.toNat && c != '"' && c != '\\'

/-- RFC 5234 `HEXDIG`, either case (§7). -/
def hexVal (c : Char) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48)
  else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then some (c.toNat - 55)
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (c.toNat - 87)
  else none

/-- `4HEXDIG` as a number. -/
def hex4 (a b c d : Char) : Option Nat :=
  match hexVal a, hexVal b, hexVal c, hexVal d with
  | some a, some b, some c, some d => some (((a * 16 + b) * 16 + c) * 16 + d)
  | _, _, _, _ => none

/-- A UTF-16 high surrogate code unit. -/
def isHigh (u : Nat) : Bool := 0xD800 ≤ u && u ≤ 0xDBFF

/-- A UTF-16 low surrogate code unit. -/
def isLow (u : Nat) : Bool := 0xDC00 ≤ u && u ≤ 0xDFFF

/-- The code point a surrogate pair encodes (§7, RFC 2781 §2.2). -/
def pairValue (hi lo : Nat) : Nat := 0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)

/-- The character a two-character escape `\e` denotes (§7). -/
def shortEscape (e : Char) : Option Char :=
  if e = '"' then some '"' else if e = '\\' then some '\\' else if e = '/' then some '/'
  else if e = 'b' then some '\x08' else if e = 'f' then some '\x0C'
  else if e = 'n' then some '\n' else if e = 'r' then some '\r' else if e = 't' then some '\t'
  else none

/-- Prepends a character to a scan result. -/
def consChar (x : Char) : Option (List Char × List Char) → Option (List Char × List Char)
  | some (xs, rest) => some (x :: xs, rest)
  | none => none

/-- §7 string body after the opening quotation mark: the characters it denotes
and the text after the closing quotation mark. An escape that denotes a lone
surrogate code unit is rejected: §8.2 leaves such strings unpredictable, and
these strings hold Unicode scalar values only (`stringSyntax` is the bare
grammar, which admits them). -/
def stringBody : List Char → Option (List Char × List Char)
  | [] => none
  | c :: r =>
    if c = '"' then some ([], r)
    else if c = '\\' then
      match r with
      | [] => none
      | e :: r₁ =>
        if e = 'u' then
          match r₁ with
          | a :: b :: c₁ :: d :: r₂ =>
            match hex4 a b c₁ d with
            | none => none
            | some u =>
              if isHigh u then
                match r₂ with
                | b₁ :: b₂ :: a' :: b' :: c' :: d' :: r₃ =>
                  if b₁ = '\\' ∧ b₂ = 'u' then
                    match hex4 a' b' c' d' with
                    | some l =>
                      if isLow l then consChar (Char.ofNat (pairValue u l)) (stringBody r₃)
                      else none
                    | none => none
                  else none
                | _ => none
              else if isLow u then none
              else consChar (Char.ofNat u) (stringBody r₂)
          | _ => none
        else
          match shortEscape e with
          | some x => consChar x (stringBody r₁)
          | none => none
    else if isUnescaped c then consChar c (stringBody r)
    else none


/-! ### Reading equations of `stringBody` -/

theorem stringBody_quote (r : List Char) : stringBody ('"' :: r) = some ([], r) := by
  rw [stringBody.eq_def]; simp

theorem stringBody_unescaped (c : Char) (r : List Char) (h : isUnescaped c = true) :
    stringBody (c :: r) = consChar c (stringBody r) := by
  have hq : c ≠ '"' := by intro e; subst e; simp [isUnescaped] at h
  have hb : c ≠ '\\' := by intro e; subst e; simp [isUnescaped] at h
  rw [stringBody.eq_def]; simp [hq, hb, h]

theorem stringBody_short (e x : Char) (r : List Char) (h : shortEscape e = some x) :
    stringBody ('\\' :: e :: r) = consChar x (stringBody r) := by
  have hu : e ≠ 'u' := by intro h'; subst h'; simp [shortEscape] at h
  rw [stringBody.eq_def]; simp [hu, h]

theorem stringBody_bmp (a b c d : Char) (u : Nat) (r : List Char) (h : hex4 a b c d = some u)
    (hh : isHigh u = false) (hl : isLow u = false) :
    stringBody ('\\' :: 'u' :: a :: b :: c :: d :: r) = consChar (Char.ofNat u) (stringBody r) := by
  rw [stringBody.eq_def]; simp [h, hh, hl]

theorem stringBody_pair (a b c d a' b' c' d' : Char) (u l : Nat) (r : List Char)
    (h : hex4 a b c d = some u) (hh : isHigh u = true) (h' : hex4 a' b' c' d' = some l)
    (hl : isLow l = true) :
    stringBody ('\\' :: 'u' :: a :: b :: c :: d :: '\\' :: 'u' :: a' :: b' :: c' :: d' :: r) =
      consChar (Char.ofNat (pairValue u l)) (stringBody r) := by
  rw [stringBody.eq_def]; simp [h, hh, h', hl]

/-- §7 grammar alone for a string body: `*char quotation-mark`, any `4HEXDIG`
after `\u`. Returns the text after the closing quotation mark. -/
def stringSyntax : List Char → Option (List Char)
  | [] => none
  | c :: r =>
    if c = '"' then some r
    else if c = '\\' then
      match r with
      | [] => none
      | e :: r₁ =>
        if e = 'u' then
          match r₁ with
          | a :: b :: c₁ :: d :: r₂ => if (hex4 a b c₁ d).isSome then stringSyntax r₂ else none
          | _ => none
        else if (shortEscape e).isSome then stringSyntax r₁ else none
    else if isUnescaped c then stringSyntax r
    else none

end Rfc8259Json.Spec
