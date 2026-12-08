/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Text primitives

Field values are `List Char`. Every character the specification inspects has a code point
below 256 (ASCII or RFC 9110 `obs-text`), so a character stands for one octet. Core rules come
from RFC 5234 Appendix B.1 and RFC 9110 §5.6.
-/

set_option autoImplicit false

namespace Rfc9111Cache

/-- `cs!"abc"` is the character list `['a', 'b', 'c']`, built at elaboration time from the
literal's octets (ASCII literals only). `String.toList` would add `Classical.choice` to every
definition that uses it. -/
scoped macro:max (name := csLit) "cs!" s:str : term => do
  let elems : Array (Lean.TSyntax `term) :=
    s.getString.toUTF8.toList.toArray.map fun b => ⟨(Lean.Syntax.mkCharLit (Char.ofNat b.toNat)).raw⟩
  `([$elems,*])

/-- `DIGIT` (RFC 5234 Appendix B.1). -/
def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- Value of a decimal digit character. -/
def digitVal (c : Char) : Nat := c.toNat - '0'.toNat

/-- Value of a decimal numeral, most significant digit first; `[]` denotes 0. Meaningful only for
digits (`isDigits`), which its caller `deltaSeconds?` checks first. -/
def decimal (ds : List Char) : Nat := ds.foldl (fun n c => 10 * n + digitVal c) 0

/-- `1*DIGIT`. -/
def isDigits (ds : List Char) : Bool := !ds.isEmpty && ds.all isDigit

/-- `OWS` octets: SP and HTAB (RFC 9110 §5.6.3). -/
def isOWS (c : Char) : Bool := c == ' ' || c == '\t'

/-- Remove leading and trailing characters satisfying `p`. -/
def trimWith (p : Char → Bool) (s : List Char) : List Char :=
  ((s.dropWhile p).reverse.dropWhile p).reverse

/-- Remove leading and trailing `OWS`. -/
def trimOWS (s : List Char) : List Char := trimWith isOWS s

/-- ASCII lowercase; other characters unchanged. -/
def lowerAscii (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- ASCII case-insensitive equality. -/
def eqIgnoreCase (a b : List Char) : Bool := decide (a.map lowerAscii = b.map lowerAscii)

/-- `ALPHA` (RFC 5234 Appendix B.1). -/
def isAlpha (c : Char) : Bool := ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')

/-- `tchar` (RFC 9110 §5.6.2). -/
def isTchar (c : Char) : Bool :=
  isAlpha c || isDigit c ||
    ['!', '#', '$', '%', '&', '\'', '*', '+', '-', '.', '^', '_', '`', '|', '~'].contains c

/-- `token = 1*tchar` (RFC 9110 §5.6.2). -/
def isToken (s : List Char) : Bool := !s.isEmpty && s.all isTchar

/-- Prepend a character to the first piece of a split. -/
def consHead (c : Char) : List (List Char) → List (List Char)
  | [] => [[c]]
  | h :: t => (c :: h) :: t

/-- Split at every occurrence of `sep`, keeping empty pieces; `[]` gives `[[]]`. -/
def splitOn (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs => if c = sep then [] :: splitOn sep cs else consHead c (splitOn sep cs)

/-- Join pieces with a separator. -/
def joinWith (sep : List Char) : List (List Char) → List Char
  | [] => []
  | [x] => x
  | x :: y :: rest => x ++ sep ++ joinWith sep (y :: rest)

/-- Lexicographic order on character lists (code point order). -/
def lexLt : List Char → List Char → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if a = b then lexLt as bs else false

/-- Insert into a list sorted by `lexLt`. -/
def insertSorted (x : List Char) : List (List Char) → List (List Char)
  | [] => [x]
  | y :: ys => if lexLt y x then y :: insertSorted x ys else x :: y :: ys

/-- Insertion sort by `lexLt` (stable for equal keys). -/
def sortLex : List (List Char) → List (List Char)
  | [] => []
  | x :: xs => insertSorted x (sortLex xs)

/-! ## Header field lines -/

/-- One field line: name and value. -/
abbrev Field := List Char × List Char

/-- A header section: field lines in order. Names compare case-insensitively. -/
abbrev Headers := List Field

/-- All values of field lines with this name, in order. -/
def fieldValues (h : Headers) (name : List Char) : List (List Char) :=
  h.filterMap fun f => if eqIgnoreCase f.1 name then some f.2 else none

/-- Whether some field line has this name. -/
def hasField (h : Headers) (name : List Char) : Bool := !(fieldValues h name).isEmpty

/-- The field names whose field lines this package combines, compared case-insensitively: the two
list-based fields the specification reads as combined values, `Cache-Control` (RFC 9111 §5.2,
`Cache-Control = #cache-directive`) and `Vary` (RFC 9110 §12.5.5, `Vary = #( "*" / field-name )`).
Any other name, `Set-Cookie` among them, is not combined. -/
def isListField (name : List Char) : Bool :=
  eqIgnoreCase name cs!"cache-control" || eqIgnoreCase name cs!"vary"

/-- A field name that `isListField` accepts. -/
abbrev ListFieldName := {name : List Char // isListField name = true}

/-- RFC 9110 §5.3: the field lines named `name` combined into one value, in order, joined by comma
SP. RFC 9110 §5.3 says:

> A recipient MAY combine multiple field lines within a field section that have the same field
> name into one field line, without changing the semantics of the message, by appending each
> subsequent field line value to the initial field line value in order, separated by a comma (",")
> and optional whitespace (OWS, defined in Section 5.6.3). For consistency, use comma SP.

> This means that, aside from the well-known exception noted below, a sender MUST NOT generate
> multiple field lines with the same name in a message (whether in the headers or trailers) or
> append a field line when a field line of the same name already exists in the message, unless
> that field's definition allows multiple field line values to be recombined as a comma-separated
> list (i.e., at least one alternative of the field's definition allows a comma-separated list,
> such as an ABNF rule of #(values) defined in Section 5.6.1).

> Note: In practice, the "Set-Cookie" header field ([COOKIE]) often appears in a response message
> across multiple field lines and does not use the list syntax, violating the above requirements
> on multiple field lines with the same field name. Since it cannot be combined into a single
> field value, recipients ought to handle "Set-Cookie" as a special case while processing fields.
> (See Appendix A.2.3 of [Kri2001] for details.)

Combining keeps the meaning only for a field whose definition allows list syntax, so the name must
be a `ListFieldName`: field lines of any other field cannot be combined with this function. -/
def combinedValue (h : Headers) (name : ListFieldName) : List Char :=
  joinWith [',', ' '] (fieldValues h name.1)

/-- RFC 9110 §5.3's note: `Set-Cookie` cannot be combined, and no `ListFieldName` names it, in any
letter case. -/
theorem isListField_not_setCookie (name : List Char) (h : isListField name = true) :
    eqIgnoreCase name cs!"set-cookie" = false := by
  simp only [isListField, eqIgnoreCase, Bool.or_eq_true, decide_eq_true_eq] at h
  simp only [eqIgnoreCase, decide_eq_false_iff_not]
  rcases h with h | h <;> rw [h] <;> decide +kernel

theorem splitOn_ne_nil (sep : Char) (s : List Char) : splitOn sep s ≠ [] := by
  cases s with
  | nil => simp [splitOn]
  | cons c cs =>
    unfold splitOn
    split
    · simp
    · cases h : splitOn sep cs <;> simp [consHead]

theorem fieldValues_append (a b : Headers) (n : List Char) :
    fieldValues (a ++ b) n = fieldValues a n ++ fieldValues b n := by
  simp [fieldValues, List.filterMap_append]

end Rfc9111Cache
