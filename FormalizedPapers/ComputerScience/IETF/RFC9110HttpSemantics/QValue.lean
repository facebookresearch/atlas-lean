/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9110HttpSemantics.Text

/-!
# Quality values and Accept-Encoding (RFC 9110 §12.4.2, §12.4.3, §12.5.3, §5.6.1.2)

A qvalue is represented exactly as thousandths (`0 ≤ w ≤ 1000`). `parseAcceptEncoding` is the
recipient reading of `Accept-Encoding = #( codings [ weight ] )`: §5.6.1.2 empty list elements
are ignored, and any other element that does not match `codings [ weight ]` makes the field
value invalid (`none`). The RFC does not say what a recipient does with an invalid field value;
the relation theorems therefore quantify over valid field values only.
-/

set_option autoImplicit false

namespace HttpSemantics

open Rfc9111Cache

/-- §12.4.2 `qvalue = ( "0" [ "." 0*3DIGIT ] ) / ( "1" [ "." 0*3("0") ] )`, as thousandths. -/
def qvalue? : List Char → Option Nat
  | ['0'] => some 0
  | ['1'] => some 1000
  | '0' :: '.' :: ds =>
    if ds.length ≤ 3 ∧ ds.all isDigit then
      some (decimal (ds ++ List.replicate (3 - ds.length) '0'))
    else none
  | '1' :: '.' :: ds => if ds.length ≤ 3 ∧ ds.all (· == '0') then some 1000 else none
  | _ => none

/-- §12.4.2: "If no "q" parameter is present, the default weight is 1." -/
def defaultWeight : Nat := 1000

/-- §12.4.2 `"q=" qvalue`; the parameter name is case-insensitive (§12.4.2, §5.6.6, and RFC 5234
string literals). -/
def weightParam? : List Char → Option Nat
  | 'q' :: '=' :: v => qvalue? v
  | 'Q' :: '=' :: v => qvalue? v
  | _ => none

/-- The canonical name of a coding token: lowercase, with the §8.4.1.1 and §8.4.1.3 aliases
`x-gzip` and `x-compress` resolved ("a recipient SHOULD consider" them equivalent to `gzip` and
`compress`). -/
def canonicalCoding (c : List Char) : List Char :=
  let l := c.map lowerAscii
  if l = cs!"x-gzip" then cs!"gzip"
  else if l = cs!"x-compress" then cs!"compress"
  else l

/-- One `codings [ weight ]` member, with the coding canonicalized (§8.4.1: content codings are
case-insensitive, and the `x-` aliases are equivalent; "identity" and "*" are tokens too). -/
structure Member where
  /-- The coding, canonicalized (`canonicalCoding`). -/
  coding : List Char
  /-- The weight in thousandths. -/
  weight : Nat
  deriving DecidableEq, Repr

/-- A non-empty list element `codings [ weight ]`, where `weight = OWS ";" OWS "q=" qvalue`.
The element has no leading or trailing `OWS` (the list rule consumes it). -/
def parseMember (s : List Char) : Option Member :=
  match splitOn ';' s with
  | [c] => if isToken c then some ⟨canonicalCoding c, defaultWeight⟩ else none
  | [c, w] =>
    let c := trimOWS c
    if isToken c then (weightParam? (dropOWS w)).map (fun q => ⟨canonicalCoding c, q⟩) else none
  | _ => none

/-- §5.6.1.2 recipient list rule `#element => [ element ] *( OWS "," OWS [ element ] )`. -/
def listElements (v : List Char) : List (List Char) :=
  ((splitOn ',' v).map trimOWS).filter (fun e => !e.isEmpty)

/-- The members of an Accept-Encoding field value, or `none` when it is invalid. -/
def parseAcceptEncoding (v : List Char) : Option (List Member) :=
  (listElements v).mapM parseMember

/-- §12.5.3 rule 3 with the §12.5.3 and §12.4.3 wildcard: a listed coding is acceptable unless
its qvalue is 0; an unlisted coding is acceptable iff "*" is listed with a non-zero qvalue. When
a coding is listed twice the RFC is silent; the first entry is used. `c` is a content coding
other than "identity" (rule 2 is `identityAcceptable`). -/
def codingAcceptable (ms : List Member) (c : List Char) : Bool :=
  match ms.find? (fun m => decide (m.coding = canonicalCoding c)) with
  | some m => 0 < m.weight
  | none =>
    match ms.find? (fun m => decide (m.coding = ['*'])) with
    | some m => 0 < m.weight
    | none => false

/-- §12.5.3 rule 2: no content coding is acceptable unless excluded by "identity;q=0", or by
"*;q=0" without a more specific entry for "identity". -/
def identityAcceptable (ms : List Member) : Bool :=
  match ms.find? (fun m => decide (m.coding = ['i', 'd', 'e', 'n', 't', 'i', 't', 'y'])) with
  | some m => 0 < m.weight
  | none =>
    match ms.find? (fun m => decide (m.coding = ['*'])) with
    | some m => 0 < m.weight
    | none => true

/-- Every parsed qvalue is at most 1. -/
theorem qvalue?_le {s : List Char} {w : Nat} (h : qvalue? s = some w) : w ≤ 1000 := by
  unfold qvalue? at h
  split at h
  · cases h; omega
  · cases h; omega
  · rename_i ds
    split at h
    · rename_i hc
      cases h
      have hl : (ds ++ List.replicate (3 - ds.length) '0').length = 3 := by
        simp; omega
      have hd : ∀ x ∈ ds ++ List.replicate (3 - ds.length) '0', isDigit x = true := by
        intro x hx
        simp only [List.mem_append, List.mem_replicate] at hx
        rcases hx with hx | ⟨_, rfl⟩
        · exact List.all_eq_true.mp hc.2 x hx
        · decide
      exact decimal_three_le _ hl hd
    · cases h
  · split at h
    · cases h; omega
    · cases h
  · cases h
where
  /-- A three-digit numeral is at most 999. -/
  decimal_three_le (ds : List Char) (hl : ds.length = 3) (hd : ∀ x ∈ ds, isDigit x = true) :
      decimal ds ≤ 1000 := by
    match ds, hl with
    | [a, b, c], _ =>
      have ha := hd a (by simp)
      have hb := hd b (by simp)
      have hc := hd c (by simp)
      have va := digitVal_le ha
      have vb := digitVal_le hb
      have vc := digitVal_le hc
      simp only [decimal, List.foldl]
      omega

end HttpSemantics
