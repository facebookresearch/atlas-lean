/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `folly/Uri.cpp`, `folly/Uri.h`, `folly/Range.h`, `folly/Conv.h`, `folly/Conv.cpp` and `folly/String.h` from folly (https://github.com/meta/folly), commit `e835c86aa0b44b3082e53464c5a55c119f7eabce`, distributed under the Apache License, Version 2.0 by Meta Platforms, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC3986Uri.Spec.Syntax

/-!
# Model: folly `Uri` and `uriEscape` / `tryUriUnescape`

Transcribes the decision logic of folly's hand-written URI parser
(`Uri::tryFromString`, `parseHostAndPort`, `Uri::hostname`) and its
percent-escaping templates. The credit block above names the pinned sources.

Representation: `std::string_view::find(c)` and `StringPiece::find` return the
index of the first `c`; the model takes the same prefix and suffix with
`takeWhile`/`dropWhile`. `port_` is a `uint16_t` with `0` meaning "no port";
the model keeps a `Nat` that the parser only sets to a value `≤ 65535`.
-/

namespace Rfc3986Uri.Folly

/-- The fields of `folly::Uri` (`Uri.h`). -/
structure Uri where
  /-- `scheme_`, lowercased. -/
  scheme : Bytes
  /-- `username_`. -/
  username : Bytes
  /-- `password_`. -/
  password : Bytes
  /-- `host_`; an IP literal keeps its brackets. -/
  host : Bytes
  /-- `hasAuthority_`. -/
  hasAuthority : Bool
  /-- `port_`; 0 means no port. -/
  port : Nat
  /-- `path_`. -/
  path : Bytes
  /-- `query_`; empty when absent. -/
  query : Bytes
  /-- `fragment_`; empty when absent. -/
  fragment : Bytes
deriving DecidableEq, Repr

/-- `UriFormatError`. -/
inductive UriError where
  | invalidUri
  | invalidAuthority
  | invalidPort
deriving DecidableEq, Repr

/-- `isSchemeChar`: ALPHA / DIGIT / `+` / `.` / `-`. -/
def isSchemeChar (c : UInt8) : Bool := isAlpha c || isDigit c || c == 43 || c == 46 || c == 45

/-- `parseHostAndPort`: an IP literal through the first `]`, or the run before
the first `[` or `:`; then nothing, or `:` and only digits. Returns the host and
the digits of the port. -/
def parseHostAndPort (s : Bytes) : Option (Bytes × Bytes) :=
  let split? : Option (Bytes × Bytes) :=
    if s.head? == some 91 then
      match s.dropWhile (· != 93) with
      | 93 :: rest => some (s.takeWhile (· != 93) ++ [93], rest)
      | _ => none
    else
      some (s.takeWhile (fun c => !(c == 91 || c == 58)),
        s.dropWhile (fun c => !(c == 91 || c == 58)))
  match split? with
  | none => none
  | some (host, []) => some (host, [])
  | some (host, 58 :: digits) => if digits.all isDigit then some (host, digits) else none
  | some (_, _) => none

/-- `folly::to<uint16_t>` of a nonempty all-digit string (`str_to_integral`,
`digits_to`): the value when it is at most 65535, else a `ConversionError`
(leading zeros are accepted). -/
def toUInt16 (digits : Bytes) : Option Nat :=
  let v := digits.foldl (fun acc d => acc * 10 + (d - 48).toNat) 0
  if v ≤ 65535 then some v else none

/-- The authority branch of `Uri::tryFromString`: the userinfo ends at the
first `@` only if the rest parses as host[:port]; otherwise the whole authority
must. Returns the userinfo, the host and the port digits. -/
def splitAuthority (authority : Bytes) : Option (Option Bytes × Bytes × Bytes) :=
  let viaAt : Option (Bytes × (Bytes × Bytes)) :=
    match authority.dropWhile (· != 64) with
    | 64 :: afterAt =>
      (parseHostAndPort afterAt).map (fun hp => (authority.takeWhile (· != 64), hp))
    | _ => none
  match viaAt with
  | some (ui, hp) => some (some ui, hp)
  | none => (parseHostAndPort authority).map (fun hp => (none, hp))

/-- `Uri::tryFromString`. -/
def tryFromString (str : Bytes) : Except UriError Uri :=
  let schemeB := str.takeWhile (· != 58)
  match str.dropWhile (· != 58) with
  | [] => .error .invalidUri
  | _ :: rest0 =>
    match schemeB with
    | [] => .error .invalidUri
    | c0 :: cs =>
      if !isAlpha c0 || !cs.all isSchemeChar then .error .invalidUri else
      let scheme := lowerAscii schemeB
      let rest1 := rest0.takeWhile (· != 35)
      let fragment := (rest0.dropWhile (· != 35)).drop 1
      let rest2 := rest1.takeWhile (· != 63)
      let query := (rest1.dropWhile (· != 63)).drop 1
      match rest2 with
      | 47 :: 47 :: rest3 =>
        let authority := rest3.takeWhile (· != 47)
        let path := rest3.dropWhile (· != 47)
        let parsed := splitAuthority authority
        match parsed with
        | none => .error .invalidAuthority
        | some (userinfo, host, portDigits) =>
          let username := (userinfo.getD []).takeWhile (· != 58)
          let password := ((userinfo.getD []).dropWhile (· != 58)).drop 1
          let mk := fun (port : Nat) =>
            ({ scheme, username, password, host, hasAuthority := true, port, path, query,
               fragment } : Uri)
          if portDigits.isEmpty then .ok (mk 0)
          else match toUInt16 portDigits with
            | some p => .ok (mk p)
            | none => .error .invalidPort
      | _ =>
        .ok { scheme, username := [], password := [], host := [], hasAuthority := false,
              port := 0, path := rest2, query, fragment }

/-- `Uri::hostname()`: an IP literal without its brackets. -/
def Uri.hostname (u : Uri) : Bytes :=
  match u.host with
  | 91 :: rest => rest.dropLast
  | h => h

/-! ## `uriEscape` / `tryUriUnescape` (`String-inl.h`, `String.cpp`) -/

/-- `UriEscapeMode` with its numeric value (`ALL = 0, QUERY = 1, PATH = 2`). -/
inductive EscapeMode where
  | all
  | query
  | path
deriving DecidableEq, Repr

/-- The mode's numeric value. -/
def EscapeMode.val : EscapeMode → UInt8
  | .all => 0
  | .query => 1
  | .path => 2

/-- `uriEscapeTable`: 0 pass-through, 2 for `/`, 3 for space, 4 percent-encode. -/
def escapeClass (c : UInt8) : UInt8 :=
  if isAlpha c || isDigit c || c == 45 || c == 95 || c == 46 || c == 126 then 0
  else if c == 47 then 2
  else if c == 32 then 3
  else 4

/-- The hex digit folly's `hexValues` table gives for a nibble. -/
def hexDigit (n : UInt8) : UInt8 := if n < 10 then n + 48 else n + 87

/-- `%` and the two hex digits of an octet. -/
def escapeTriplet (c : UInt8) : Bytes := [37, hexDigit (c >>> 4), hexDigit (c &&& 15)]

/-- The returning `uriEscape(str, mode)`, a wrapper over the `out` overload,
which appends; the appending itself is not modeled. -/
def uriEscape (mode : EscapeMode) : Bytes → Bytes
  | [] => []
  | c :: rest =>
    if escapeClass c ≤ mode.val then c :: uriEscape mode rest
    else if mode == .query && escapeClass c == 3 then 43 :: uriEscape mode rest
    else escapeTriplet c ++ uriEscape mode rest

/-- The returning `tryUriUnescape(str, mode)`: `none` when the `out` overload
returns `false`; the partial output that overload leaves is not modeled. -/
def tryUriUnescape (mode : EscapeMode) : Bytes → Option Bytes
  | [] => some []
  | 37 :: h1 :: h2 :: rest =>
    match Cslib.Encoding.PercentEncoding.hexVal h1, Cslib.Encoding.PercentEncoding.hexVal h2 with
    | some x, some y => (fun r => (x * 16 + y) :: r) <$> tryUriUnescape mode rest
    | _, _ => none
  | 37 :: _ => none
  | 43 :: rest =>
    if mode == .query then (32 :: ·) <$> tryUriUnescape mode rest
    else (43 :: ·) <$> tryUriUnescape mode rest
  | c :: rest => (c :: ·) <$> tryUriUnescape mode rest

end Rfc3986Uri.Folly
