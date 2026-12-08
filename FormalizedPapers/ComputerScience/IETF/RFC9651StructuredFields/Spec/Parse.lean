/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Spec.Base64
import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Spec.Utf8

/-!
# Parsing Structured Fields (RFC 9651 Section 4.2; RFC 8941 Section 4.2)

A transcription of the step-by-step parsing algorithms. Each function takes the remaining input
and returns the parsed value with the rest of the input, or `none` for "fail parsing".

* `Config.profile` selects RFC 8941 (no Date, no Display String) or RFC 9651. The two RFCs'
  parsing algorithms differ only in Section 4.2.3.1 steps 6-7.
* `Config.utf8` is the UTF-8 check of Section 4.2.10 (default `utf8Valid`, RFC 3629); it is a
  parameter so that an implementation's own validator can be related separately.
* `Config.b64` is Section 4.2.7 step 7. The default, `rfcB64Decode`, is the recommended
  recipient behavior; stricter decoders (failing on missing padding or non-zero pad bits) are
  permitted by the two SHOULD NOT clauses of Section 4.2.7, which lets the implementation
  models below be compared with this one parser.
* The loops of Sections 4.2.1, 4.2.1.2, 4.2.2 and 4.2.3.2 take fuel `n`; each top-level entry
  supplies `input.length + 1`, and every iteration consumes at least one octet (`;`, a key, a
  member or `)`), so the fuel is never the reason for a failure.
-/

namespace StructuredFields.Spec

/-- Parser configuration: the profile, the base64 decoder and the UTF-8 check. -/
structure Config where
  /-- Which RFC's types are parsed. -/
  profile : Profile := .rfc9651
  /-- The base64 decoder (Section 4.2.7). -/
  b64 : Bytes → Option Bytes := rfcB64Decode
  /-- Section 4.2.10 step 4.4.1: UTF-8 decoding succeeds (RFC 3629). -/
  utf8 : Bytes → Bool := utf8Valid

/-- Discard leading SP. -/
def dropSP : Bytes → Bytes
  | c :: r => if c == 0x20 then dropSP r else c :: r
  | [] => []

/-- Discard leading OWS (SP or HTAB). -/
def dropOWS : Bytes → Bytes
  | c :: r => if c == 0x20 || c == 0x09 then dropOWS r else c :: r
  | [] => []

/-- Consume one expected character. -/
def consume (e : UInt8) : Bytes → Option Bytes
  | c :: r => if c == e then some r else none
  | [] => none

/-- Section 4.2.3.3, Parsing a Key. -/
def parseKey (s : Bytes) : Option (Key × Bytes) :=
  match s with
  | c :: _ => if isLcAlpha c || c == 0x2a then some (spanP isKeyChar s) else none
  | [] => none

/-- Section 4.2.4 step 7. `acc` is `input_number`, `dec` is `type == "decimal"`. -/
def numberLoop : Bytes → Bytes → Bool → Option (Bytes × Bool × Bytes)
  | [], acc, dec => some (acc, dec, [])
  | c :: rest, acc, dec =>
    if isDigit c then
      if !dec && (acc ++ [c]).length > 15 then none
      else if dec && (acc ++ [c]).length > 16 then none
      else numberLoop rest (acc ++ [c]) dec
    else if !dec && c == 0x2e then
      if acc.length > 12 then none
      else if (acc ++ [c]).length > 16 then none
      else numberLoop rest (acc ++ [c]) true
    else some (acc, dec, c :: rest)

/-- Section 4.2.4 steps 8-11 for a non-empty `input_number`. -/
def numberValue (sign : Int) (num : Bytes) (dec : Bool) : Option BareItem :=
  if !dec then some (.integer (sign * digitsVal num))
  else if num.getLast? == some 0x2e then none
  else
    let ip := num.takeWhile (· != 0x2e)
    let fp := (num.dropWhile (· != 0x2e)).drop 1
    if fp.length > 3 then none
    else some (.decimal (sign * (digitsVal ip * 1000 + digitsVal fp * 10 ^ (3 - fp.length))))

/-- Section 4.2.4, Parsing an Integer or Decimal. -/
def parseNumber (s : Bytes) : Option (BareItem × Bytes) :=
  let sign : Int := if s.head? == some 0x2d then -1 else 1
  let s := if s.head? == some 0x2d then s.tail else s
  match s with
  | [] => none
  | c :: _ =>
    if !isDigit c then none
    else
      match numberLoop s [] false with
      | none => none
      | some (num, dec, rest) => (numberValue sign num dec).map (·, rest)

/-- Section 4.2.5 step 4. -/
def stringLoop : Bytes → Bytes → Option (Bytes × Bytes)
  | [], _ => none
  | c :: rest, acc =>
    if c == 0x5c then
      match rest with
      | [] => none
      | n :: rest' => if n == 0x22 || n == 0x5c then stringLoop rest' (acc ++ [n]) else none
    else if c == 0x22 then some (acc, rest)
    else if isNonPrintable c then none
    else stringLoop rest (acc ++ [c])

/-- Section 4.2.5, Parsing a String. -/
def parseString : Bytes → Option (BareItem × Bytes)
  | c :: rest => if c == 0x22 then (stringLoop rest []).map (fun p => (.string p.1, p.2)) else none
  | [] => none

/-- Section 4.2.6, Parsing a Token. -/
def parseToken (s : Bytes) : Option (BareItem × Bytes) :=
  match s with
  | c :: _ =>
    if isAlpha c || c == 0x2a then
      let t := spanP isTokenChar s
      some (.token t.1, t.2)
    else none
  | [] => none

/-- Section 4.2.7, Parsing a Byte Sequence. -/
def parseByteSeq (cfg : Config) : Bytes → Option (BareItem × Bytes)
  | c :: rest =>
    if c != 0x3a then none
    else
      match spanP (· != 0x3a) rest with
      | (_, []) => none
      | (b64, _ :: r) =>
        if !b64.all isBase64Char then none else (cfg.b64 b64).map (fun b => (.byteSeq b, r))
  | [] => none

/-- Section 4.2.8, Parsing a Boolean. -/
def parseBoolean : Bytes → Option (BareItem × Bytes)
  | c :: rest =>
    if c != 0x3f then none
    else
      match rest with
      | d :: r =>
        if d == 0x31 then some (.boolean true, r)
        else if d == 0x30 then some (.boolean false, r)
        else none
      | [] => none
  | [] => none

/-- Section 4.2.9, Parsing a Date (RFC 9651). -/
def parseDate : Bytes → Option (BareItem × Bytes)
  | c :: rest =>
    if c != 0x40 then none
    else
      match parseNumber rest with
      | some (.integer v, r) => some (.date v, r)
      | _ => none
  | [] => none

/-- Section 4.2.10 step 4. -/
def displayLoop (utf8 : Bytes → Bool) : Bytes → Bytes → Option (Bytes × Bytes)
  | [], _ => none
  | c :: rest, acc =>
    if isNonPrintable c then none
    else if c == 0x25 then
      match rest with
      | h :: l :: rest' =>
        if isLowerHex h && isLowerHex l then
          displayLoop utf8 rest' (acc ++ [hexVal h * 16 + hexVal l])
        else none
      | _ => none
    else if c == 0x22 then (if utf8 acc then some (acc, rest) else none)
    else displayLoop utf8 rest (acc ++ [c])

/-- Section 4.2.10, Parsing a Display String (RFC 9651). -/
def parseDisplayString (utf8 : Bytes → Bool) : Bytes → Option (BareItem × Bytes)
  | c :: d :: rest =>
    if c == 0x25 && d == 0x22 then
      (displayLoop utf8 rest []).map (fun p => (.displayString p.1, p.2))
    else none
  | _ => none

/-- Section 4.2.3.1, Parsing a Bare Item. -/
def parseBareItem (cfg : Config) (s : Bytes) : Option (BareItem × Bytes) :=
  match s with
  | [] => none
  | c :: _ =>
    if c == 0x2d || isDigit c then parseNumber s
    else if c == 0x22 then parseString s
    else if isAlpha c || c == 0x2a then parseToken s
    else if c == 0x3a then parseByteSeq cfg s
    else if c == 0x3f then parseBoolean s
    else if cfg.profile == .rfc9651 && c == 0x40 then parseDate s
    else if cfg.profile == .rfc9651 && c == 0x25 then parseDisplayString cfg.utf8 s
    else none

/-- Section 4.2.3.2 step 2. -/
def paramsLoop (cfg : Config) : Nat → Bytes → Params → Option (Params × Bytes)
  | 0, _, _ => none
  | n + 1, s, acc =>
    match s with
    | [] => some (acc, [])
    | c :: rest =>
      if c != 0x3b then some (acc, s)
      else
        match parseKey (dropSP rest) with
        | none => none
        | some (k, r) =>
          match consume 0x3d r with
          | some r' =>
            match parseBareItem cfg r' with
            | none => none
            | some (v, r'') => paramsLoop cfg n r'' (setKey acc k v)
          | none => paramsLoop cfg n r (setKey acc k (.boolean true))

/-- Section 4.2.3.2, Parsing Parameters. -/
def parseParams (cfg : Config) (s : Bytes) : Option (Params × Bytes) :=
  paramsLoop cfg (s.length + 1) s []

/-- Section 4.2.3, Parsing an Item. -/
def parseItem (cfg : Config) (s : Bytes) : Option (Item × Bytes) :=
  match parseBareItem cfg s with
  | none => none
  | some (b, r) =>
    match parseParams cfg r with
    | none => none
    | some (p, r') => some (⟨b, p⟩, r')

/-- Section 4.2.1.2 step 3. -/
def innerLoop (cfg : Config) : Nat → Bytes → List Item → Option (Member × Bytes)
  | 0, _, _ => none
  | n + 1, s, acc =>
    if s.isEmpty then none
    else
      match consume 0x29 (dropSP s) with
      | some r =>
        match parseParams cfg r with
        | none => none
        | some (p, r') => some (.inner acc p, r')
      | none =>
        match parseItem cfg (dropSP s) with
        | none => none
        | some (it, r) =>
          match r with
          | c :: _ => if c == 0x20 || c == 0x29 then innerLoop cfg n r (acc ++ [it]) else none
          | [] => none

/-- Section 4.2.1.2, Parsing an Inner List. -/
def parseInnerList (cfg : Config) (s : Bytes) : Option (Member × Bytes) :=
  match consume 0x28 s with
  | none => none
  | some r => innerLoop cfg (r.length + 1) r []

/-- Section 4.2.1.1, Parsing an Item or Inner List. -/
def parseMember (cfg : Config) (s : Bytes) : Option (Member × Bytes) :=
  if s.head? == some 0x28 then parseInnerList cfg s
  else
    match parseItem cfg s with
    | none => none
    | some (i, r) => some (.item i, r)

/-- Section 4.2.1 step 2. -/
def listLoop (cfg : Config) : Nat → Bytes → SFList → Option (SFList × Bytes)
  | 0, _, _ => none
  | n + 1, s, acc =>
    match s with
    | [] => some (acc, [])
    | _ :: _ =>
      match parseMember cfg s with
      | none => none
      | some (m, r) =>
        match dropOWS r with
        | [] => some (acc ++ [m], [])
        | c :: r' =>
          if c != 0x2c then none
          else if (dropOWS r').isEmpty then none
          else listLoop cfg n (dropOWS r') (acc ++ [m])

/-- Section 4.2.2 step 2.2-2.3: the member after a key. -/
def dictMember (cfg : Config) (r : Bytes) : Option (Member × Bytes) :=
  match consume 0x3d r with
  | some r' => parseMember cfg r'
  | none =>
    match parseParams cfg r with
    | none => none
    | some (p, r') => some (.item ⟨.boolean true, p⟩, r')

/-- Section 4.2.2 step 2. -/
def dictLoop (cfg : Config) : Nat → Bytes → Dict → Option (Dict × Bytes)
  | 0, _, _ => none
  | n + 1, s, acc =>
    match s with
    | [] => some (acc, [])
    | _ :: _ =>
      match parseKey s with
      | none => none
      | some (k, r) =>
        match dictMember cfg r with
        | none => none
        | some (m, r) =>
          match dropOWS r with
          | [] => some (setKey acc k m, [])
          | c :: r' =>
            if c != 0x2c then none
            else if (dropOWS r').isEmpty then none
            else dictLoop cfg n (dropOWS r') (setKey acc k m)

/-- Section 4.2 step 1: conversion to ASCII fails on octets 0x80-0xff. -/
def isAscii (s : Bytes) : Bool := s.all (· < 0x80)

/-- Section 4.2 steps 6-8. -/
def finish {α : Type} : Option (α × Bytes) → Option α
  | some (v, r) => if (dropSP r).isEmpty then some v else none
  | none => none

/-- Section 4.2 with `field_type = "list"`. -/
def parseList (cfg : Config) (s : Bytes) : Option SFList :=
  if !isAscii s then none else finish (listLoop cfg ((dropSP s).length + 1) (dropSP s) [])

/-- Section 4.2 with `field_type = "dictionary"`. -/
def parseDict (cfg : Config) (s : Bytes) : Option Dict :=
  if !isAscii s then none else finish (dictLoop cfg ((dropSP s).length + 1) (dropSP s) [])

/-- Section 4.2 with `field_type = "item"`. -/
def parseItemField (cfg : Config) (s : Bytes) : Option Item :=
  if !isAscii s then none else finish (parseItem cfg (dropSP s))

/-- Section 4.2: the field lines of one section that match the field name are combined into one
comma-separated field value (RFC 9110 Section 5.2), here joined with `", "`. -/
def combineFieldLines : List Bytes → Bytes
  | [] => []
  | [l] => l
  | l :: ls => l ++ [0x2c, 0x20] ++ combineFieldLines ls

/-- Section 4.2 over the field lines of a field. -/
def parseListLines (cfg : Config) (ls : List Bytes) : Option SFList :=
  parseList cfg (combineFieldLines ls)

/-- Section 4.2 over the field lines of a Dictionary field. -/
def parseDictLines (cfg : Config) (ls : List Bytes) : Option Dict :=
  parseDict cfg (combineFieldLines ls)

/-- Section 4.2 over the field lines of an Item field. -/
def parseItemLines (cfg : Config) (ls : List Bytes) : Option Item :=
  parseItemField cfg (combineFieldLines ls)

end StructuredFields.Spec
