/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8259Json.Spec.Lexical

/-!
# RFC 8259 values, objects, arrays and JSON text (§2–§5)

A recursive-descent reading of the grammar. `n` is fuel, a termination
device: every call chain consumes at least one character every two calls,
so `parse` gives `2 · length + 2`, more than any chain can use.
-/

namespace Rfc8259Json.Spec

/-- A literal name (§3): `w` is the name after its first letter. -/
def lit (w : List Char) (v : JValue) (s : List Char) : Option (JValue × List Char) :=
  if w.isPrefixOf s then some (v, s.drop w.length) else none

mutual
/-- §3 `value = false / null / true / object / array / number / string`, from
its first character. -/
def value : Nat → List Char → Option (JValue × List Char)
  | 0, _ => none
  | _ + 1, [] => none
  | n + 1, c :: r =>
    if c = '{' then objectBody n (skipWs r)
    else if c = '[' then arrayBody n (skipWs r)
    else if c = '"' then (stringBody r).map fun p => (.str p.1, p.2)
    else if c = 't' then lit ['r', 'u', 'e'] (.bool true) r
    else if c = 'f' then lit ['a', 'l', 's', 'e'] (.bool false) r
    else if c = 'n' then lit ['u', 'l', 'l'] .null r
    else (scanNumber (c :: r)).map fun p => (.num p.1, p.2)

/-- §5 after `begin-array` and its whitespace:
`[ value *( value-separator value ) ] end-array`. -/
def arrayBody : Nat → List Char → Option (JValue × List Char)
  | 0, _ => none
  | n + 1, s =>
    if s.head? = some ']' then some (.arr [], s.tail)
    else
      match value n s with
      | none => none
      | some (v, r) =>
        match arrayRest n (skipWs r) with
        | none => none
        | some (vs, r') => some (.arr (v :: vs), r')

/-- `*( value-separator value ) end-array` after a value and its whitespace. -/
def arrayRest : Nat → List Char → Option (List JValue × List Char)
  | 0, _ => none
  | _ + 1, [] => none
  | n + 1, c :: r =>
    if c = ']' then some ([], r)
    else if c = ',' then
      match value n (skipWs r) with
      | none => none
      | some (v, r') =>
        match arrayRest n (skipWs r') with
        | none => none
        | some (vs, r'') => some (v :: vs, r'')
    else none

/-- §4 `member = string name-separator value`, from its quotation mark. -/
def member : Nat → List Char → Option ((List Char × JValue) × List Char)
  | 0, _ => none
  | _ + 1, [] => none
  | n + 1, c :: r =>
    if c = '"' then
      match stringBody r with
      | none => none
      | some (k, r₁) =>
        match skipWs r₁ with
        | d :: r₂ =>
          if d = ':' then
            match value n (skipWs r₂) with
            | none => none
            | some (v, r₃) => some ((k, v), r₃)
          else none
        | [] => none
    else none

/-- §4 after `begin-object` and its whitespace:
`[ member *( value-separator member ) ] end-object`. -/
def objectBody : Nat → List Char → Option (JValue × List Char)
  | 0, _ => none
  | n + 1, s =>
    if s.head? = some '}' then some (.obj [], s.tail)
    else
      match member n s with
      | none => none
      | some (m, r) =>
        match objectRest n (skipWs r) with
        | none => none
        | some (ms, r') => some (.obj (m :: ms), r')

/-- `*( value-separator member ) end-object` after a member and its whitespace. -/
def objectRest : Nat → List Char → Option (List (List Char × JValue) × List Char)
  | 0, _ => none
  | _ + 1, [] => none
  | n + 1, c :: r =>
    if c = '}' then some ([], r)
    else if c = ',' then
      match member n (skipWs r) with
      | none => none
      | some (m, r') =>
        match objectRest n (skipWs r') with
        | none => none
        | some (ms, r'') => some (m :: ms, r'')
    else none
end

/-- Fuel for a text: more than any call chain on it can use. -/
def fuelFor (s : List Char) : Nat := 2 * s.length + 2

/-- §2 `JSON-text = ws value ws`: the value of a whole text. -/
def parse (s : List Char) : Option JValue :=
  match value (fuelFor s) (skipWs s) with
  | some (v, r) => if skipWs r = [] then some v else none
  | none => none

/-- Whether this reader accepts a text: a §2 `JSON-text` whose `\u` escapes denote Unicode
characters. The ABNF also admits unpaired surrogate escapes (§8.2), such as `"\uDEAD"`, which
`stringSyntax` accepts and this reader (`stringBody`) refuses. -/
def accepts (s : List Char) : Bool := (parse s).isSome

end Rfc8259Json.Spec
