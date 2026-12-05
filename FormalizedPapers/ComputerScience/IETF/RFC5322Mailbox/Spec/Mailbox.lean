/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5322Mailbox.Chars

/-!
# The From: field body as an RFC 5322 mailbox-list

An executable reading of RFC 5322 §3.2.2–§3.2.5 (folding white space, comments, atoms, quoted
strings, words and phrases), §3.4 and §3.4.1 (mailbox, name-addr, angle-addr, addr-spec, domain)
and §3.6.2 (the From: field body is a `mailbox-list`). Obsolete syntax (§4) is out of scope: a value
that is valid only under the `obs-` productions is rejected.

Every parser takes a fuel argument `n` and the input, and returns the input left after the
construct, or `none`. Only the loops spend fuel, one unit per iteration, and every iteration
consumes at least one character; nested parsers receive the fuel of their caller. `mailboxList`
computes the input length once and passes `length + 1`, so the whole parse is linear in the input
apart from backtracking between alternatives. `Rfc5322.mailboxListN_fuel` proves that this fuel
is adequate: any larger amount gives the same result, so `none` never stands for exhausted fuel.
-/

namespace Rfc5322

/-- §3.2.2 `FWS = ([*WSP CRLF] 1*WSP)`, made optional: the input after at most one FWS. A fold is
a CRLF followed by at least one WSP; a CRLF not followed by WSP is not consumed. Two folds in a row
are not one FWS (only `obs-FWS` allows that). -/
def fws (s : List Char) : List Char :=
  let s1 := s.dropWhile isWsp
  match s1 with
  | '\r' :: '\n' :: w :: r => if isWsp w then r.dropWhile isWsp else s1
  | _ => s1

/-- The rest of a comment whose `depth` opening parentheses have been read (§3.2.2:
`comment = "(" *([FWS] ccontent) [FWS] ")"`, `ccontent = ctext / quoted-pair / comment`). -/
def commentTail : Nat → Nat → List Char → Option (List Char)
  | 0, _, _ => none
  | n + 1, depth, s =>
    match fws s with
    | ')' :: r => if depth ≤ 1 then some r else commentTail n (depth - 1) r
    | '(' :: r => commentTail n (depth + 1) r
    | '\\' :: c :: r => if isVchar c || isWsp c then commentTail n depth r else none
    | c :: r => if isCtext c then commentTail n depth r else none
    | [] => none

/-- §3.2.2 `[CFWS]`: folding white space and comments, possibly none. `none` on an unterminated
or malformed comment. -/
def cfws : Nat → List Char → Option (List Char)
  | 0, _ => none
  | n + 1, s =>
    match fws s with
    | '(' :: r =>
      match commentTail n 1 r with
      | some r' => cfws n r'
      | none => none
    | s1 => some s1

/-- The rest of a quoted string after its opening `"` (§3.2.4:
`quoted-string = [CFWS] DQUOTE *([FWS] qcontent) [FWS] DQUOTE [CFWS]`,
`qcontent = qtext / quoted-pair`). -/
def quotedTail : Nat → List Char → Option (List Char)
  | 0, _ => none
  | n + 1, s =>
    match fws s with
    | '"' :: r => some r
    | '\\' :: c :: r => if isVchar c || isWsp c then quotedTail n r else none
    | c :: r => if isQtext c then quotedTail n r else none
    | [] => none

/-- Whether a list starts with `atext`. -/
def startsAtext : List Char → Bool
  | c :: _ => isAtext c
  | [] => false

/-- §3.2.3 `dot-atom-text = 1*atext *("." 1*atext)`, read longest-first: the text (accumulated in
reverse in `acc`) and the rest. A `.` is taken only when `atext` precedes and follows it. -/
def dotAtomText : Nat → List Char → List Char → Option (List Char × List Char)
  | 0, _, _ => none
  | n + 1, acc, s =>
    match s with
    | c :: r =>
      if isAtext c then dotAtomText n (c :: acc) r
      else if c == '.' && !acc.isEmpty && startsAtext r then dotAtomText n ('.' :: acc) r
      else if acc.isEmpty then none else some (acc.reverse, s)
    | [] => if acc.isEmpty then none else some (acc.reverse, s)

/-- A §3.2.3 `dot-atom` after its leading CFWS: `dot-atom-text [CFWS]`. -/
def dotAtomBody (n : Nat) (s : List Char) : Option (List Char × List Char) := do
  let (t, s2) ← dotAtomText n [] s
  let s3 ← cfws n s2
  pure (t, s3)

/-- §3.2.3 `dot-atom = [CFWS] dot-atom-text [CFWS]`; returns the dot-atom-text. -/
def dotAtom (n : Nat) (s : List Char) : Option (List Char × List Char) := do
  let s1 ← cfws n s
  dotAtomBody n s1

/-- A §3.2.4 `quoted-string` after its leading CFWS:
`DQUOTE *([FWS] qcontent) [FWS] DQUOTE [CFWS]`. -/
def quotedBody (n : Nat) (s : List Char) : Option (List Char) :=
  match s with
  | '"' :: r => do
    let s2 ← quotedTail n r
    cfws n s2
  | _ => none

/-- §3.2.4 `quoted-string`, with its surrounding CFWS. -/
def quotedString (n : Nat) (s : List Char) : Option (List Char) := do
  let s1 ← cfws n s
  quotedBody n s1

/-- §3.2.5 `word = atom / quoted-string`, with §3.2.3 `atom = [CFWS] 1*atext [CFWS]`. The leading
CFWS is read once: `atom` and `quoted-string` each own a single `[CFWS]`. -/
def word (n : Nat) (s : List Char) : Option (List Char) := do
  let s1 ← cfws n s
  match s1 with
  | '"' :: _ => quotedBody n s1
  | c :: r => if isAtext c then cfws n (r.dropWhile isAtext) else none
  | [] => none

/-- The words after the first one of a §3.2.5 `phrase = 1*word`, read greedily. -/
def phraseTail : Nat → List Char → List Char
  | 0, s => s
  | n + 1, s =>
    match word (n + 1) s with
    | some r => phraseTail n r
    | none => s

/-- §3.2.5 `phrase = 1*word`. -/
def phrase (n : Nat) (s : List Char) : Option (List Char) := do
  let r ← word n s
  pure (phraseTail n r)

/-- The domain of an addr-spec (§3.4.1). -/
inductive Domain where
  /-- A dot-atom domain, as written. -/
  | name (text : List Char)
  /-- A domain literal: the dtext between the brackets. -/
  | literal (text : List Char)
  deriving DecidableEq, Repr

/-- The rest of a domain literal after its `[` (§3.4.1:
`domain-literal = [CFWS] "[" *([FWS] dtext) [FWS] "]" [CFWS]`), with the dtext read so far in
reverse in `acc`. -/
def literalTail : Nat → List Char → List Char → Option (List Char × List Char)
  | 0, _, _ => none
  | n + 1, acc, s =>
    match fws s with
    | ']' :: r => some (acc.reverse, r)
    | c :: r => if isDtext c then literalTail n (c :: acc) r else none
    | [] => none

/-- §3.4.1 `domain = dot-atom / domain-literal`, with surrounding CFWS. The leading CFWS is
read once: `dot-atom` and `domain-literal` each own a single `[CFWS]`. -/
def domain (n : Nat) (s : List Char) : Option (Domain × List Char) := do
  let s1 ← cfws n s
  match s1 with
  | '[' :: r =>
    let (t, s2) ← literalTail n [] r
    let s3 ← cfws n s2
    pure (.literal t, s3)
  | _ =>
    let (t, s2) ← dotAtomBody n s1
    pure (.name t, s2)

/-- §3.4.1 `local-part = dot-atom / quoted-string`. -/
def localPart (n : Nat) (s : List Char) : Option (List Char) :=
  match dotAtom n s with
  | some (_, r) => some r
  | none => quotedString n s

/-- §3.4.1 `addr-spec = local-part "@" domain`. -/
def addrSpec (n : Nat) (s : List Char) : Option (Domain × List Char) := do
  let s1 ← localPart n s
  match s1 with
  | '@' :: r => domain n r
  | _ => none

/-- §3.4 `angle-addr = [CFWS] "<" addr-spec ">" [CFWS]`. -/
def angleAddr (n : Nat) (s : List Char) : Option (Domain × List Char) := do
  let s1 ← cfws n s
  match s1 with
  | '<' :: r =>
    let (d, s2) ← addrSpec n r
    match s2 with
    | '>' :: r' =>
      let s3 ← cfws n r'
      pure (d, s3)
    | _ => none
  | _ => none

/-- §3.4 `name-addr = [display-name] angle-addr`, `display-name = phrase`. -/
def nameAddr (n : Nat) (s : List Char) : Option (Domain × List Char) :=
  match phrase n s with
  | some r =>
    match angleAddr n r with
    | some x => some x
    | none => angleAddr n s
  | none => angleAddr n s

/-- §3.4 `mailbox = name-addr / addr-spec`. -/
def mailbox (n : Nat) (s : List Char) : Option (Domain × List Char) :=
  match nameAddr n s with
  | some x => some x
  | none => addrSpec n s

/-- The rest of a mailbox-list after its first mailbox, `*("," mailbox)`, with the domains read
so far in reverse in `acc`. -/
def mailboxListTail : Nat → List Domain → List Char → Option (List Domain × List Char)
  | 0, _, _ => none
  | n + 1, acc, s =>
    match s with
    | ',' :: r =>
      match mailbox n r with
      | some (d, r') => mailboxListTail n (d :: acc) r'
      | none => none
    | _ => some (acc.reverse, s)

/-- §3.2.2: CFWS "MUST NOT be inserted in such a way that any line of a folded header field is
made up entirely of WSP characters and nothing else". `noWspOnlyLine blank s` checks that no line of
`s` that starts after a CRLF consists only of WSP; `blank` records that the current line started
after a CRLF and has held only WSP so far. The field's first line holds the field name, so the
check of a field body starts with `blank = false`. -/
def noWspOnlyLine : Bool → List Char → Bool
  | blank, '\r' :: '\n' :: r => !blank && noWspOnlyLine true r
  | blank, c :: r => noWspOnlyLine (blank && isWsp c) r
  | blank, [] => !blank

/-- §3.6.2 `mailbox-list = (mailbox *("," mailbox))`, with fuel `n`: the domains of its
mailboxes, in order, when the whole input is one and no folded line is WSP only (§3.2.2). -/
def mailboxListN (n : Nat) (s : List Char) : Option (List Domain) :=
  if noWspOnlyLine false s then
    match mailbox n s with
    | some (d, r) =>
      match mailboxListTail n [d] r with
      | some (ds, []) => some ds
      | _ => none
    | none => none
  else none

/-- §3.6.2: the From: field body is a `mailbox-list`. The domains of its mailboxes, in order,
when the whole value is one and no folded line is WSP only. -/
def mailboxList (s : List Char) : Option (List Domain) := mailboxListN (s.length + 1) s

end Rfc5322
