/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Character classes of RFC 5322

Header text is modeled as `List Char`. The scoped `cs!` notation turns a string literal into a list of
character literals at elaboration time, so examples that mention concrete text reduce in the kernel
without going through `String.toList`.

Section numbers refer to RFC 5322, "Internet Message Format" (October 2008); `VCHAR`, `WSP`, `ALPHA`
and `DIGIT` are the RFC 5234 core rules RFC 5322 imports.
-/

namespace Rfc5322

/-- `cs! "abc"` elaborates to `['a', 'b', 'c']`, one character literal per character of the
string. Scoped: available after `open Rfc5322` (or `open scoped Rfc5322`). -/
scoped macro:max (name := csLit) "cs!" s:str : term => do
  let elems : Array (Lean.TSyntax `term) :=
    (s.getString.toList.map fun c => ⟨Lean.Syntax.mkCharLit c⟩).toArray
  `(([$elems,*] : List Char))

/-- RFC 5234 `WSP`: space or horizontal tab (RFC 5322 §2.2). -/
def isWsp (c : Char) : Bool := c == ' ' || c == '\t'

/-- RFC 5234 `VCHAR`: visible characters U+0021–U+007E. -/
def isVchar (c : Char) : Bool := 0x21 ≤ c.toNat && c.toNat ≤ 0x7E

/-- RFC 5234 `ALPHA`. -/
def isAlpha (c : Char) : Bool :=
  (0x41 ≤ c.toNat && c.toNat ≤ 0x5A) || (0x61 ≤ c.toNat && c.toNat ≤ 0x7A)

/-- RFC 5234 `DIGIT`. -/
def isDigit (c : Char) : Bool := 0x30 ≤ c.toNat && c.toNat ≤ 0x39

/-- §3.2.3 `atext`. -/
def isAtext (c : Char) : Bool :=
  isAlpha c || isDigit c || c == '!' || c == '#' || c == '$' || c == '%' || c == '&' ||
    c == '\'' || c == '*' || c == '+' || c == '-' || c == '/' || c == '=' || c == '?' ||
    c == '^' || c == '_' || c == '`' || c == '{' || c == '|' || c == '}' || c == '~'

/-- §3.2.2 `ctext`: printable US-ASCII except `(`, `)` and `\` (`obs-ctext` excluded). -/
def isCtext (c : Char) : Bool := isVchar c && c != '(' && c != ')' && c != '\\'

/-- §3.2.4 `qtext`: printable US-ASCII except `\` and `"` (`obs-qtext` excluded). -/
def isQtext (c : Char) : Bool := isVchar c && c != '\\' && c != '"'

/-- §3.4.1 `dtext`: printable US-ASCII except `[`, `]` and `\` (`obs-dtext` excluded). -/
def isDtext (c : Char) : Bool := isVchar c && c != '[' && c != ']' && c != '\\'

/-- ASCII lower-casing, for comparing domain names case-insensitively. -/
def asciiLower (c : Char) : Char :=
  if 0x41 ≤ c.toNat && c.toNat ≤ 0x5A then Char.ofNat (c.toNat + 32) else c

/-- ASCII lower-casing of a string. -/
def lowerAll (s : List Char) : List Char := s.map asciiLower

end Rfc5322
