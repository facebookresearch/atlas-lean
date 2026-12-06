/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `folly/json/json.cpp` from folly (https://github.com/meta/folly), commit `e835c86aa0b44b3082e53464c5a55c119f7eabce`, distributed under the Apache License, Version 2.0 by Meta Platforms, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC8259Json.Spec.Parse

/-!
# Model: folly `parseJson` (strict defaults and the non-JSON5 options)

Transcribed from `folly/json/json.cpp` (at the folly commit named in the credit block above). Input is a list of Unicode scalar values: on valid UTF-8 the parser
inspects only ASCII bytes, and every byte of a multibyte character is at least
0x80, which it copies inside strings and rejects elsewhere, so its decisions
on bytes and on characters agree. U+0000 stands for the NUL byte.

`n` is fuel, a termination device, as in the specification.
-/

namespace Rfc8259Json.Folly

open Spec (isDigit)

/-- The `serialization_opts` fields `parseJson` reads, at their defaults.
JSON5 (`allow_json5_experimental`), non-string keys (`allow_non_string_keys`,
`convert_int_keys`), `parse_numbers_as_strings` and metadata are out of scope. -/
structure Opts where
  /-- `allow_trailing_comma`. -/
  allowTrailingComma : Bool := false
  /-- `validate_keys`. -/
  validateKeys : Bool := false
  /-- `recursion_limit`. -/
  recursionLimit : Nat := 100
  /-- `double_fallback`. -/
  doubleFallback : Bool := false
  deriving Repr

/-- How a parse fails: `json::parse_error`, or the `folly::ConversionError`
(a `std::range_error`) that `to<int64_t>` and `to<double>` throw and that
`parseJson` lets through. -/
inductive Err where
  | parseError
  | conversionError
  deriving DecidableEq, Repr

/-- A `dynamic` number: `INT64`, a `DOUBLE` read from this token text (fast_float,
correctly rounded and saturating to ±∞; the rounding is not modeled), or the
`Infinity`, `-Infinity` and `NaN` doubles. -/
inductive FNum where
  | int (i : Int)
  | double (text : List Char)
  | posInf
  | negInf
  | nan
  deriving DecidableEq, Repr

/-- A parsed `dynamic`. -/
abbrev FValue := Value FNum

/-- `skipWhitespaceOnly` without JSON5: space, LF, tab, CR. -/
def isWs (c : Char) : Bool := c == ' ' || c == '\n' || c == '\t' || c == '\r'

/-- `Input::skipWhitespace` without JSON5 (no comments). -/
def skipWhitespace (s : List Char) : List Char := s.dropWhile isWs

/-- `Input::skipSignAndDigits`: a `-` or `+` as first character, then digits. -/
def skipSignAndDigits : List Char → List Char × List Char
  | [] => ([], [])
  | c :: r =>
    if c = '-' ∨ c = '+' ∨ isDigit c then (c :: r.takeWhile isDigit, r.dropWhile isDigit)
    else ([], c :: r)

/-- Lexicographic `<=` of `StringPiece`s. -/
def lexLE : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a.toNat < b.toNat then true else if a = b then lexLE as bs else false

/-- `INT64_MIN` and `INT64_MAX`. -/
def int64Min : Int := -(2 ^ 63)
/-- `INT64_MAX`. -/
def int64Max : Int := 2 ^ 63 - 1

/-- `to<int64_t>` of `[+-] digits` (Conv.cpp `str_to_integral`): overflow
throws `ConversionError`. Leading zeros are accepted. -/
def toInt64 (t : List Char) : Except Err Int :=
  let neg := t.head? = some '-'
  let ds := if t.head? = some '-' ∨ t.head? = some '+' then t.tail else t
  if ds.isEmpty || !(ds.all isDigit) then .error .conversionError
  else
    let v : Int := if neg then -(Rfc8259Json.digitsValue ds : Int) else Rfc8259Json.digitsValue ds
    if int64Min ≤ v ∧ v ≤ int64Max then .ok v else .error .conversionError

/-- Drops an optional leading `c₁` or `c₂`. -/
def dropOne (c₁ c₂ : Char) : List Char → List Char
  | [] => []
  | c :: r => if c = c₁ ∨ c = c₂ then r else c :: r

/-- Whether `to<double>` accepts the whole text: fast_float `general` format,
`[-] digit+ [ "." digit* ] [ ("e"/"E") ["+"/"-"] digit+ ]`, the trailing check
allowing nothing after it (Conv.cpp `str_to_floating_from_chars`). -/
def toDoubleAccepts (t : List Char) : Bool :=
  let t := dropOne '-' '-' t
  if (t.takeWhile isDigit).isEmpty then false
  else
    let t := t.dropWhile isDigit
    let t := if t.head? = some '.' then t.tail.dropWhile isDigit else t
    match t with
    | [] => true
    | c :: r =>
      if c = 'e' ∨ c = 'E' then
        let r := dropOne '+' '-' r
        !(r.takeWhile isDigit).isEmpty && (r.dropWhile isDigit).isEmpty
      else false

/-- `parseNumber` without JSON5, from its first character (`-` or a digit). -/
def parseNumber (o : Opts) (s : List Char) : Except Err (FNum × List Char) :=
  let negative := s.head? = some '-'
  if ['-', 'I', 'n', 'f', 'i', 'n', 'i', 't', 'y'].isPrefixOf s then .ok (.negInf, s.drop 9)
  else
    let (integral, r) := skipSignAndDigits s
    if negative ∧ integral.length < 2 then .error .parseError
    else
      let wasE := r.head? = some 'e' ∨ r.head? = some 'E'
      if r.head? ≠ some '.' ∧ ¬wasE then
        let extremaLen := if negative then 20 else 19
        let extremaStr := if negative then
            ['-', '9', '2', '2', '3', '3', '7', '2', '0', '3', '6', '8', '5', '4', '7', '7', '5', '8', '0', '8']
          else ['9', '2', '2', '3', '3', '7', '2', '0', '3', '6', '8', '5', '4', '7', '7', '5', '8', '0', '7']
        if !o.doubleFallback || decide (integral.length < extremaLen) ||
            (decide (integral.length = extremaLen) && lexLE integral extremaStr) then
          match toInt64 integral with
          | .ok i => .ok (.int i, skipWhitespace r)
          | .error e => .error e
        else .ok (.double integral, skipWhitespace r)
      else
        let (frac, r₁) :=
          if ¬wasE then ('.' :: r.tail.takeWhile isDigit, r.tail.dropWhile isDigit) else ([], r)
        let (exp, r₂) :=
          match r₁ with
          | c :: r' =>
            if c = 'e' ∨ c = 'E' then
              let sign := if r'.head? = some '+' ∨ r'.head? = some '-' then r'.take 1 else []
              let r'' := r'.drop sign.length
              (c :: sign ++ r''.takeWhile isDigit, r''.dropWhile isDigit)
            else ([], r₁)
          | [] => ([], [])
        let full := integral ++ frac ++ exp
        if toDoubleAccepts full then .ok (.double full, r₂) else .error .conversionError

/-- The two-character escapes `parseString` decodes. -/
def shortEscape (e : Char) : Option Char := Spec.shortEscape e

/-- `parseString` after the opening quotation mark (`skipStringBody`,
`parseStringEscapedTail`, `decodeUnicodeEscape`): the scanners stop only at the
quotation mark and the reverse solidus, so any other character, a control
character or NUL included, is taken as it is. -/
def stringBody : List Char → Except Err (List Char × List Char)
  | [] => .error .parseError
  | c :: r =>
    if c = '"' then .ok ([], r)
    else if c = '\\' then
      match r with
      | [] => .error .parseError
      | e :: r₁ =>
        if e = 'u' then
          match r₁ with
          | a :: b :: c₁ :: d :: r₂ =>
            match Spec.hex4 a b c₁ d with
            | none => .error .parseError
            | some u =>
              if Spec.isHigh u then
                match r₂ with
                | b₁ :: b₂ :: a' :: b' :: c' :: d' :: r₃ =>
                  if b₁ = '\\' ∧ b₂ = 'u' then
                    match Spec.hex4 a' b' c' d' with
                    | some l =>
                      if Spec.isLow l then
                        match stringBody r₃ with
                        | .ok (xs, rest) => .ok (Char.ofNat (Spec.pairValue u l) :: xs, rest)
                        | .error e => .error e
                      else .error .parseError
                    | none => .error .parseError
                  else .error .parseError
                | _ => .error .parseError
              else if Spec.isLow u then .error .parseError
              else
                match stringBody r₂ with
                | .ok (xs, rest) => .ok (Char.ofNat u :: xs, rest)
                | .error e => .error e
          | _ => .error .parseError
        else
          match shortEscape e with
          | some x =>
            match stringBody r₁ with
            | .ok (xs, rest) => .ok (x :: xs, rest)
            | .error e => .error e
          | none => .error .parseError
    else
      match stringBody r with
      | .ok (xs, rest) => .ok (c :: xs, rest)
      | .error e => .error e

/-- `try_emplace(key, value)`, then on a repeated key the duplicate error
(`validate_keys`) or the overwrite of the stored value. Insertion order stands
for the unspecified F14 order. -/
def emplace (distinct : Bool) (k : List Char) (v : FValue) :
    List (List Char × FValue) → Except Err (List (List Char × FValue))
  | [] => .ok [(k, v)]
  | (k', v') :: ms =>
    if k' = k then (if distinct then .error .parseError else .ok ((k', v) :: ms))
    else
      match emplace distinct k v ms with
      | .ok ms' => .ok ((k', v') :: ms')
      | .error e => .error e

/-- A literal at the head of the text. -/
def lit (w : List Char) (v : FValue) (s : List Char) : Option (FValue × List Char) :=
  if w.isPrefixOf s then some (v, s.drop w.length) else none

mutual
/-- `parseValue` with the recursion level `lvl` it finds on entry
(`RecursionGuard`: more than `recursion_limit` is an error); it skips
whitespace itself. -/
def value (o : Opts) : Nat → Nat → List Char → Except Err (FValue × List Char)
  | 0, _, _ => .error .parseError
  | n + 1, lvl, s₀ =>
    if lvl > o.recursionLimit then .error .parseError
    else
      match skipWhitespace s₀ with
      | [] => .error .parseError
      | c :: r =>
        if c = '[' then arrayBody o n (lvl + 1) (skipWhitespace r)
        else if c = '{' then objectBody o n (lvl + 1) (skipWhitespace r)
        else if c = '"' then
          match stringBody r with
          | .ok (x, r') => .ok (.str x, r')
          | .error e => .error e
        else if c = '-' ∨ isDigit c then
          match parseNumber o (c :: r) with
          | .ok (x, r') => .ok (.num x, r')
          | .error e => .error e
        else
          match lit ['t', 'r', 'u', 'e'] (.bool true) (c :: r) with
          | some p => .ok p
          | none =>
          match lit ['f', 'a', 'l', 's', 'e'] (.bool false) (c :: r) with
          | some p => .ok p
          | none =>
          match lit ['n', 'u', 'l', 'l'] .null (c :: r) with
          | some p => .ok p
          | none =>
          match lit ['I', 'n', 'f', 'i', 'n', 'i', 't', 'y'] (.num .posInf) (c :: r) with
          | some p => .ok p
          | none =>
          match lit ['N', 'a', 'N'] (.num .nan) (c :: r) with
          | some p => .ok p
          | none => .error .parseError

/-- `parseArray` after `[` and whitespace: `]`, or the first pass of its loop
(`parseValue`, `skipWhitespace`) and the rest. `lvl` is the level its
elements find. -/
def arrayBody (o : Opts) : Nat → Nat → List Char → Except Err (FValue × List Char)
  | 0, _, _ => .error .parseError
  | n + 1, lvl, s =>
    if s.head? = some ']' then .ok (.arr [], s.tail)
    else
      match value o n lvl s with
      | .error e => .error e
      | .ok (v, r) =>
        match arrayRest o n lvl (skipWhitespace r) with
        | .error e => .error e
        | .ok (vs, r') => .ok (.arr (v :: vs), r')

/-- The rest of `parseArray`'s loop at the character after an element: `,`
(then whitespace, the trailing-comma check, another pass), else
`expect(']')`. -/
def arrayRest (o : Opts) : Nat → Nat → List Char → Except Err (List FValue × List Char)
  | 0, _, _ => .error .parseError
  | _ + 1, _, [] => .error .parseError
  | n + 1, lvl, c :: r =>
    if c = ',' then
      if o.allowTrailingComma ∧ (skipWhitespace r).head? = some ']' then
        .ok ([], (skipWhitespace r).tail)
      else
        match value o n lvl (skipWhitespace r) with
        | .error e => .error e
        | .ok (v, r') =>
          match arrayRest o n lvl (skipWhitespace r') with
          | .error e => .error e
          | .ok (vs, r'') => .ok (v :: vs, r'')
    else if c = ']' then .ok ([], r)
    else .error .parseError

/-- One pass of `parseObject`'s loop up to the value (`parseObjectKeyValue`):
the key read by `parseValue`, which must be a string, then whitespace, `:`,
whitespace, `parseValue`. -/
def member (o : Opts) : Nat → Nat → List Char → Except Err ((List Char × FValue) × List Char)
  | 0, _, _ => .error .parseError
  | n + 1, lvl, s =>
    match value o n lvl s with
    | .error e => .error e
    | .ok (.str k, r) =>
      match skipWhitespace r with
      | c :: r₁ =>
        if c = ':' then
          match value o n lvl (skipWhitespace r₁) with
          | .error e => .error e
          | .ok (v, r₂) => .ok ((k, v), r₂)
        else .error .parseError
      | [] => .error .parseError
    | .ok (_, _) => .error .parseError

/-- `parseObject` after `{` and whitespace: `}`, or the first pass of its loop
and the rest. `lvl` is the level its keys and values find. -/
def objectBody (o : Opts) : Nat → Nat → List Char → Except Err (FValue × List Char)
  | 0, _, _ => .error .parseError
  | n + 1, lvl, s =>
    if s.head? = some '}' then .ok (.obj [], s.tail)
    else
      match member o n lvl s with
      | .error e => .error e
      | .ok ((k, v), r) =>
        match emplace o.validateKeys k v [] with
        | .error e => .error e
        | .ok acc => objectRest o n lvl acc (skipWhitespace r)

/-- The rest of `parseObject`'s loop at the character after a value: `,`
(then whitespace, the trailing-comma check, another pass whose member is
emplaced into `acc`), else `expect('}')`. -/
def objectRest (o : Opts) : Nat → Nat → List (List Char × FValue) → List Char →
    Except Err (FValue × List Char)
  | 0, _, _, _ => .error .parseError
  | _ + 1, _, _, [] => .error .parseError
  | n + 1, lvl, acc, c :: r =>
    if c = ',' then
      if o.allowTrailingComma ∧ (skipWhitespace r).head? = some '}' then
        .ok (.obj acc, (skipWhitespace r).tail)
      else
        match member o n lvl (skipWhitespace r) with
        | .error e => .error e
        | .ok ((k, v), r') =>
          match emplace o.validateKeys k v acc with
          | .error e => .error e
          | .ok acc' => objectRest o n lvl acc' (skipWhitespace r')
    else if c = '}' then .ok (.obj acc, r)
    else .error .parseError
end

/-- `parseJson(range, opts)`: one value, then only whitespace, or a NUL
(`if (in.size() && *in != '\0') error`). -/
def parseJson (o : Opts) (s : List Char) : Except Err FValue :=
  match value o (Spec.fuelFor s) 0 s with
  | .error e => .error e
  | .ok (v, r) =>
    match skipWhitespace r with
    | [] => .ok v
    | c :: _ => if c = '\x00' then .ok v else .error .parseError

end Rfc8259Json.Folly
