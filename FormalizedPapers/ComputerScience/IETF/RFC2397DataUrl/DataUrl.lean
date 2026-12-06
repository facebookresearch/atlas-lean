/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9111HttpCache.Text

/-!
# The "data" URL scheme (RFC 2397)

```
dataurl    := "data:" [ mediatype ] [ ";base64" ] "," data
mediatype  := [ type "/" subtype ] *( ";" parameter )
data       := *uric
parameter  := attribute "=" value
```

`data := *uric` is the grammar as corrected by verified erratum 2045 (the published text says
`*urlchar`, which RFC 2396 does not define). `type`, `subtype`, `attribute` and `value` are RFC
2045 tokens "represented using URL escaped encoding of [RFC2396] as necessary"; `parse?` requires
every character after "data:" to be an RFC 2396 `uric` character, with each "%" starting an
`escaped` triple, and checks the decoded octets of `type`, `subtype` and `attribute`, which must
be tokens. A `value` is checked as written: literal characters must be token characters, and
escapes may stand for any US-ASCII octet (what an RFC 822 quoted string could carry), since §3
has values that contain tspecials escaped rather than quoted. The scheme name is matched
case-insensitively (RFC 2396 §3.1), and so is ";base64" (RFC 2045 §6.1). The first "," ends the
metadata: none of the metadata productions can contain a comma.
-/

set_option autoImplicit false

namespace DataUrl

open Rfc9111Cache

/-- RFC 2045 §5.1 `tspecials`. -/
def isTspecial (c : Char) : Bool :=
  ['(', ')', '<', '>', '@', ',', ';', ':', '\\', '"', '/', '[', ']', '?', '='].contains c

/-- A hexadecimal digit's value. -/
def hexVal? (c : Char) : Option Nat :=
  if isDigit c then some (digitVal c)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- RFC 2396 §2.4.1 `escaped = "%" hex hex` over a US-ASCII string, giving octets: every
other character stands for its own octet (a "+" is a plus sign, not a space). `none` on a "%" not
followed by two hex digits, and on a character outside US-ASCII, which no URL character is. -/
def percentDecode : List Char → Option (List Nat)
  | [] => some []
  | '%' :: a :: b :: rest =>
    match hexVal? a, hexVal? b, percentDecode rest with
    | some x, some y, some r => some ((16 * x + y) :: r)
    | _, _, _ => none
  | '%' :: _ => none
  | c :: rest => if c.toNat < 0x80 then (percentDecode rest).map (c.toNat :: ·) else none

/-- RFC 2045 `token` over octets (the percent-decoded form of a URL component). -/
def isTokenOctets (d : List Nat) : Bool :=
  !d.isEmpty && d.all (fun b => 0x21 ≤ b && b ≤ 0x7E && !isTspecial (Char.ofNat b))

/-- A parameter value as written. RFC 2045 values are tokens or RFC 822 quoted strings, and RFC
2397 §3 has values that would need quoting use URL escaping instead. A quoted string admits every
US-ASCII octet (RFC 822 `qtext` or `quoted-pair`, both over `CHAR`, 0x00-0x7F). So every literal
character must be a token character, and an `escaped` triple may stand for any US-ASCII octet,
tspecials and whitespace such as HTAB included. Non-empty. -/
def escapedValue : List Char → Bool
  | [] => false
  | cs => go cs
where
  /-- Check the characters of a non-empty value. -/
  go : List Char → Bool
    | [] => true
    | '%' :: a :: b :: rest =>
      match hexVal? a, hexVal? b with
      | some x, some y => decide (16 * x + y ≤ 0x7F) && go rest
      | _, _ => false
    | '%' :: _ => false
    | c :: rest => isTokenOctets [c.toNat] && go rest

/-- A parsed data URL. `mediaType = none` means the RFC 2397 default type; parameters keep their
order. -/
structure Parsed where
  /-- `type` and `subtype`, URL-escaped as written, or `none` for the default. -/
  mediaType : Option (List Char × List Char)
  /-- The parameters `attribute` and `value`, URL-escaped as written. -/
  params : List (List Char × List Char)
  /-- Whether ";base64" is present. -/
  base64 : Bool
  /-- The data after the first ",", as written. -/
  data : List Char
  deriving DecidableEq, Repr

/-- A URL component whose decoded octets still validate as an RFC 2045 token. -/
def escapedToken (s : List Char) : Bool :=
  match percentDecode s with
  | some d => isTokenOctets d
  | none => false

/-- `attribute "=" value`, each URL-escaped: the decoded attribute is a token, and the value
is token characters and escapes of US-ASCII octets (`escapedValue`). An `=` inside the value must be written `%3D`: `splitOn` splits on every `=`, and a literal `=` is rejected by `escapedValue`. -/
def parseParam (p : List Char) : Option (List Char × List Char) :=
  match splitOn '=' p with
  | [a, v] => if escapedToken a && escapedValue v then some (a, v) else none
  | _ => none

/-- `[ type "/" subtype ]`: the empty string or a `type "/" subtype` pair whose decoded parts are
tokens. Whether the type is a registered or extension type (RFC 2045 §5.1, the IANA media type
registry) is not checked. The type and the subtype are separated by exactly one `/`: a second `/` makes `splitOn` return more than two parts, which the `[t, st]` pattern rejects. -/
def parseMediaType (m : List Char) : Option (Option (List Char × List Char)) :=
  if m.isEmpty then some none
  else match splitOn '/' m with
    | [t, st] => if escapedToken t && escapedToken st then some (some (t, st)) else none
    | _ => none

/-- The metadata between "data:" and the first ",": `[ mediatype ] [ ";base64" ]`. The marker
names the RFC 2045 base64 encoding, whose name is case-insensitive (RFC 2045 §6.1), so it is
matched in any letter case. -/
def parseMeta (m : List Char) : Option (Option (List Char × List Char) × List (List Char × List Char) × Bool) :=
  match splitOn ';' m with
  | [] => none
  | first :: rest =>
    let (b64, params) :=
      match rest.getLast? with
      | some l => if eqIgnoreCase l cs!"base64" then (true, rest.dropLast) else (false, rest)
      | none => (false, rest)
    match parseMediaType first, params.mapM parseParam with
    | some mt, some ps => some (mt, ps, b64)
    | _, _ => none

/-- A character that can appear in RFC 2396 `uric = reserved | unreserved | escaped`: an
`alphanum`, a `mark` (§2.3), a `reserved` character (§2.2), or the "%" that starts an `escaped`
triple. -/
def isUricChar (c : Char) : Bool :=
  isAlpha c || isDigit c ||
    ['-', '_', '.', '!', '~', '*', '\'', '(', ')'].contains c ||
    [';', '/', '?', ':', '@', '&', '=', '+', '$', ','].contains c || c == '%'

/-- Every "%" starts `"%" hex hex` (RFC 2396 §2.4.1). -/
def escapesValid : List Char → Bool
  | [] => true
  | '%' :: a :: b :: rest => (hexVal? a).isSome && (hexVal? b).isSome && escapesValid rest
  | '%' :: _ => false
  | _ :: rest => escapesValid rest

/-- Parse a data URL; `none` when it does not match the RFC 2397 grammar. -/
def parse? (s : List Char) : Option Parsed :=
  if eqIgnoreCase (s.take 5) ['d', 'a', 't', 'a', ':'] then
    let rest := s.drop 5
    if !(rest.all isUricChar && escapesValid rest) then none
    else
      match rest.findIdx? (· == ',') with
      | none => none
      | some i =>
        match parseMeta (rest.take i) with
        | some (mt, ps, b64) => some ⟨mt, ps, b64, rest.drop (i + 1)⟩
        | none => none
  else none

/-! ## Properties -/

/-- A US-ASCII string without "%" decodes to its own code points. -/
theorem percentDecode_plain : ∀ s : List Char, '%' ∉ s → (∀ c ∈ s, c.toNat < 0x80) →
    percentDecode s = some (s.map Char.toNat)
  | [], _, _ => rfl
  | c :: rest, h, ha => by
    have hc : c ≠ '%' := fun e => h (e ▸ List.mem_cons_self ..)
    have hr : '%' ∉ rest := fun hm => h (List.mem_cons_of_mem _ hm)
    have hca : c.toNat < 0x80 := ha c List.mem_cons_self
    rw [show percentDecode (c :: rest) = (percentDecode rest).map (c.toNat :: ·) by
      conv => lhs; rw [percentDecode.eq_def]
      split <;> simp_all]
    rw [percentDecode_plain rest hr (fun x hx => ha x (List.mem_cons_of_mem _ hx))]
    rfl

/-- A parsed data URL starts with "data:" in some letter case, and its data are RFC 2396
`uric` characters. -/
theorem parse?_some {s : List Char} {p : Parsed} (h : parse? s = some p) :
    eqIgnoreCase (s.take 5) ['d', 'a', 't', 'a', ':'] = true ∧ ∀ c ∈ p.data, isUricChar c = true := by
  unfold parse? at h
  split at h
  · rename_i hs
    refine ⟨hs, ?_⟩
    dsimp only at h
    split at h
    · simp at h
    · rename_i hu
      split at h
      · simp at h
      · rename_i i _
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          intro c hc
          have hall : (List.drop 5 s).all isUricChar = true := by
            cases ha : (List.drop 5 s).all isUricChar <;> simp_all
          exact List.all_eq_true.mp hall c (List.mem_of_mem_drop hc)
        · simp at h
  · simp at h

end DataUrl
