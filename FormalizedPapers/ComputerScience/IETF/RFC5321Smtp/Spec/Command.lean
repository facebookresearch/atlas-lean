/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5321Smtp.Bytes

/-!
# RFC 5321 command syntax (§2.4, §4.1.1, §4.1.2)

* Verbs are case-insensitive (§2.4). Commands are terminated by `<CRLF>`;
  receivers SHOULD tolerate trailing white space before it (§4.1.1). The
  recognizers below take one command line without its `<CRLF>`; line framing
  is not modeled here.
* `mail = "MAIL FROM:" Reverse-path [SP Mail-parameters] CRLF` (§4.1.1.2) and
  `rcpt = "RCPT TO:" ( "<Postmaster@" Domain ">" / "<Postmaster>" /
  Forward-path ) [SP Rcpt-parameters] CRLF` (§4.1.1.3); no spaces on either
  side of the colon (§3.3).
* §4.1.2 grammar for paths and ESMTP parameters, below. Simplification: an
  address literal is `"[" 1*dcontent "]"` with `@` excluded (the general form
  of §4.1.3, which covers the IPv4 and IPv6 forms); the mailbox is split at
  its last `@`.

Commands here exclude the terminating `<CRLF>`, which the line layer strips.
-/

namespace Smtp.Spec

open Smtp

/-- ASCII lower case. -/
def lowerByte (b : UInt8) : UInt8 := if 65 ≤ b ∧ b ≤ 90 then b + 32 else b

/-- Case-insensitive ASCII equality (§2.4). -/
def ciEq (a b : Bytes) : Bool := decide (a.map lowerByte = b.map lowerByte)

/-- ABNF `ALPHA`: an ASCII letter. -/
def isAlpha (b : UInt8) : Bool := (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)
/-- ABNF `DIGIT`: an ASCII digit. -/
def isDigit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57
/-- `Let-dig = ALPHA / DIGIT`. -/
def isLetDig (b : UInt8) : Bool := isAlpha b || isDigit b

/-- RFC 5322 `atext`. -/
def isAtext (b : UInt8) : Bool := isLetDig b || (ascii "!#$%&'*+-/=?^_`{|}~").any fun c => decide (c = b)

/-- `sub-domain = Let-dig [Ldh-str]`. -/
def subDomain (l : Bytes) : Bool :=
  match l.head?, l.getLast? with
  | some a, some z => isLetDig a && isLetDig z && l.all fun b => isLetDig b || decide (b = 45)
  | _, _ => false

/-- `Domain = sub-domain *("." sub-domain)`. -/
def domain (l : Bytes) : Bool := (l.splitOnP fun b => decide (b = DOT)).all subDomain

/-- `address-literal`, simplified to `"[" 1*dcontent "]"` without `@`. -/
def addressLiteral (l : Bytes) : Bool :=
  l.length ≥ 3 && decide (l.head? = some 91) && decide (l.getLast? = some 93) &&
    ((l.drop 1).dropLast.all fun b => ((33 ≤ b && b ≤ 90) || (94 ≤ b && b ≤ 126)) && !decide (b = 64))

/-- `Dot-string = Atom *("." Atom)`. -/
def dotString (l : Bytes) : Bool :=
  (l.splitOnP fun b => decide (b = DOT)).all fun a => !a.isEmpty && a.all isAtext

/-- `*QcontentSMTP`: `qtextSMTP` or `quoted-pairSMTP`. -/
def qcontent : Bytes → Bool
  | [] => true
  | c :: t =>
    if c = 92 then
      match t with
      | d :: t' => (32 ≤ d && d ≤ 126) && qcontent t'
      | [] => false
    else ((32 ≤ c && c ≤ 33) || (35 ≤ c && c ≤ 91) || (93 ≤ c && c ≤ 126)) && qcontent t

/-- `Quoted-string = DQUOTE *QcontentSMTP DQUOTE`. -/
def quotedString (l : Bytes) : Bool :=
  l.length ≥ 2 && decide (l.head? = some 34) && decide (l.getLast? = some 34) &&
    qcontent (l.drop 1).dropLast

/-- `Mailbox = Local-part "@" ( Domain / address-literal )`. -/
def mailbox (l : Bytes) : Bool :=
  match l.reverse.findIdx? (fun b => decide (b = 64)) with
  | none => false
  | some k =>
    let at_ := l.length - 1 - k
    let lp := l.take at_
    let dom := l.drop (at_ + 1)
    (dotString lp || quotedString lp) && (domain dom || addressLiteral dom)

/-- `A-d-l = At-domain *( "," At-domain )`, `At-domain = "@" Domain`. -/
def adl (l : Bytes) : Bool :=
  (l.splitOnP fun b => decide (b = 44)).all fun a => decide (a.head? = some 64) && domain a.tail

/-- The content between `<` and `>` of `Path = "<" [ A-d-l ":" ] Mailbox ">"`. -/
def pathContent (c : Bytes) : Bool :=
  mailbox c ||
    match c.findIdx? (fun b => decide (b = 58)) with
    | none => false
    | some k => adl (c.take k) && mailbox (c.drop (k + 1))

/-- `Reverse-path = Path / "<>"`. -/
def reversePath (l : Bytes) : Bool :=
  decide (l = ascii "<>") ||
    (l.length ≥ 2 && decide (l.head? = some 60) && decide (l.getLast? = some 62) &&
      pathContent (l.drop 1).dropLast)

/-- `esmtp-param = esmtp-keyword ["=" esmtp-value]`. -/
def esmtpParam (p : Bytes) : Bool :=
  let isKw (k : Bytes) := (match k.head? with | some a => isLetDig a | none => false) &&
    k.all fun b => isLetDig b || decide (b = 45)
  match p.findIdx? (fun b => decide (b = 61)) with
  | none => isKw p
  | some k => isKw (p.take k) &&
      let v := p.drop (k + 1)
      !v.isEmpty && v.all fun b => (33 ≤ b && b ≤ 60) || (62 ≤ b && b ≤ 126)

/-- `Mail-parameters = esmtp-param *(SP esmtp-param)`. -/
def mailParameters (l : Bytes) : Bool := (l.splitOnP fun b => decide (b = SP)).all esmtpParam

/-- `Forward-path = Path`: `"<" [ A-d-l ":" ] Mailbox ">"`. -/
def forwardPath (l : Bytes) : Bool :=
  l.length ≥ 2 && decide (l.head? = some 60) && decide (l.getLast? = some 62) &&
    pathContent (l.drop 1).dropLast

/-- `"<Postmaster@" Domain ">" / "<Postmaster>"`, `Postmaster` case-insensitive. -/
def postmasterPath (l : Bytes) : Bool :=
  let pm := ascii "<Postmaster"
  ciEq (l.take pm.length) pm &&
    (decide (l.drop pm.length = [62]) ||
      (decide ((l.drop pm.length).head? = some 64) && decide (l.getLast? = some 62) &&
        domain ((l.drop (pm.length + 1)).dropLast)))

/-- `mail = "MAIL FROM:" Reverse-path [SP Mail-parameters]` (without CRLF). -/
def rfcMail (s : Bytes) : Bool :=
  let pre := ascii "MAIL FROM:"
  ciEq (s.take pre.length) pre &&
    let r := s.drop pre.length
    (List.range (r.length + 1)).any fun k =>
      reversePath (r.take k) &&
        ((r.drop k).isEmpty || (decide ((r.drop k).head? = some SP) && mailParameters (r.drop (k + 1))))

/-- `rcpt = "RCPT TO:" ( "<Postmaster@" Domain ">" / "<Postmaster>" /
Forward-path ) [SP Rcpt-parameters]` (without CRLF). -/
def rfcRcpt (s : Bytes) : Bool :=
  let pre := ascii "RCPT TO:"
  ciEq (s.take pre.length) pre &&
    let r := s.drop pre.length
    (List.range (r.length + 1)).any fun k =>
      (postmasterPath (r.take k) || forwardPath (r.take k)) &&
        ((r.drop k).isEmpty || (decide ((r.drop k).head? = some SP) && mailParameters (r.drop (k + 1))))

end Smtp.Spec
