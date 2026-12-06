/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC3986Uri.Spec.PctEncoding

/-!
# Generic syntax (RFC 3986 §3, §5.3, Appendix B)

`split` transcribes the Appendix B regular expression
`^(([^:/?#]+):)?(//([^/?#]*))?([^?#]*)(\?([^#]*))?(#(.*))?`, which the RFC gives
for decomposing any URI-reference into its five components; `recompose` is the
§5.3 algorithm. `Authority` and its validators transcribe §3.2's ABNF.
-/

namespace Rfc3986Uri

/-! ## List lemmas for prefix scans -/

/-- `takeWhile`/`dropWhile` of `a ++ b` when every byte of `a` passes and `b`
is empty or starts with a byte that stops the scan. -/
theorem scan_append {p : UInt8 → Bool} {a b : Bytes} (ha : ∀ x ∈ a, p x = true)
    (hb : ∀ x xs, b = x :: xs → p x = false) :
    (a ++ b).takeWhile p = a ∧ (a ++ b).dropWhile p = b := by
  constructor
  · rw [List.takeWhile_append_of_pos ha]
    cases b with
    | nil => simp
    | cons x xs => have hx := hb x xs rfl; simp [hx]
  · rw [List.dropWhile_append_of_pos ha]
    cases b with
    | nil => simp
    | cons x xs => have hx := hb x xs rfl; simp [hx]

theorem scan_stop {p : UInt8 → Bool} {x : UInt8} {xs : Bytes} (hx : p x = false) :
    (x :: xs).takeWhile p = [] ∧ (x :: xs).dropWhile p = x :: xs := by
  simp [hx]

/-! ## Components, Appendix B and §5.3 -/

/-- The five components; `none` is "undefined" in §5.2/§5.3 terms. -/
structure Components where
  /-- The scheme, without its `:`. -/
  scheme : Option Bytes
  /-- The authority, without its `//`. -/
  authority : Option Bytes
  /-- The path, always defined and possibly empty. -/
  path : Bytes
  /-- The query, without its `?`. -/
  query : Option Bytes
  /-- The fragment, without its `#`. -/
  fragment : Option Bytes
deriving DecidableEq, Repr

/-- Bytes that end the Appendix B scheme group `[^:/?#]+`. -/
def isSchemeStop (c : UInt8) : Bool := c == 58 || c == 47 || c == 63 || c == 35
/-- Bytes that end the authority group `[^/?#]*`. -/
def isAuthStop (c : UInt8) : Bool := c == 47 || c == 63 || c == 35
/-- Bytes that end the path group `[^?#]*`. -/
def isPathStop (c : UInt8) : Bool := c == 63 || c == 35

/-- Appendix B scheme group `([^:/?#]+):`: a nonempty run of bytes other than `:/?#`
followed by `:`, and the bytes after the `:`; otherwise no scheme and all of `s`. -/
def splitScheme (s : Bytes) : Option Bytes × Bytes :=
  match s.dropWhile (fun c => !isSchemeStop c) with
  | 58 :: rest =>
    let pre := s.takeWhile (fun c => !isSchemeStop c)
    if pre.isEmpty then (none, s) else (some pre, rest)
  | _ => (none, s)

/-- Appendix B authority group `(//([^/?#]*))?`: after a leading `//`, the bytes up to the
first `/`, `?` or `#`, and the rest. -/
def splitAuth (s : Bytes) : Option Bytes × Bytes :=
  match s with
  | 47 :: 47 :: rest =>
    (some (rest.takeWhile (fun c => !isAuthStop c)), rest.dropWhile (fun c => !isAuthStop c))
  | _ => (none, s)

/-- Appendix B path, query and fragment groups `([^?#]*)(\?([^#]*))?(#(.*))?`. -/
def splitTail (s : Bytes) : Bytes × Option Bytes × Option Bytes :=
  let path := s.takeWhile (fun c => !isPathStop c)
  match s.dropWhile (fun c => !isPathStop c) with
  | 63 :: rest =>
    match rest.dropWhile (· != 35) with
    | 35 :: f => (path, some (rest.takeWhile (· != 35)), some f)
    | _ => (path, some (rest.takeWhile (· != 35)), none)
  | 35 :: f => (path, none, some f)
  | _ => (path, none, none)

/-- Appendix B decomposition of a URI-reference. -/
def split (s : Bytes) : Components :=
  let (scheme, r1) := splitScheme s
  let (authority, r2) := splitAuth r1
  let (path, query, fragment) := splitTail r2
  ⟨scheme, authority, path, query, fragment⟩

/-- A scheme with its `:`, or nothing. -/
def schemePart : Option Bytes → Bytes | some s => s ++ [58] | none => []
/-- An authority with its `//`, or nothing. -/
def authPart : Option Bytes → Bytes | some a => 47 :: 47 :: a | none => []
/-- A query with its `?`, or nothing. -/
def queryPart : Option Bytes → Bytes | some q => 63 :: q | none => []
/-- A fragment with its `#`, or nothing. -/
def fragPart : Option Bytes → Bytes | some f => 35 :: f | none => []

/-- §5.3 component recomposition. -/
def recompose (c : Components) : Bytes :=
  schemePart c.scheme ++ authPart c.authority ++ c.path ++ queryPart c.query ++ fragPart c.fragment

/-- The round-trip constraints under which `split` inverts `recompose` (not
validity, which is `validUriReference`): the delimiters that end each
component do not occur in it, a path after an authority is empty or absolute,
a path without one does not begin with `//`, and without a scheme or authority
any `:` that `split` would take as ending a scheme sits at byte zero, so no
nonempty scheme is read back. -/
structure Components.WF (c : Components) : Prop where
  scheme : ∀ s, c.scheme = some s → s ≠ [] ∧ ∀ b ∈ s, isSchemeStop b = false
  authority : ∀ a, c.authority = some a → ∀ b ∈ a, isAuthStop b = false
  path : ∀ b ∈ c.path, isPathStop b = false
  pathAuth : c.authority.isSome → c.path = [] ∨ c.path.head? = some 47
  pathNoAuth : c.authority = none → ∀ r, c.path ≠ 47 :: 47 :: r
  noScheme : c.scheme = none → c.authority = none →
    (c.path.dropWhile (fun b => !isSchemeStop b)).head? = some 58 →
    c.path.takeWhile (fun b => !isSchemeStop b) = []
  query : ∀ q, c.query = some q → ∀ b ∈ q, b ≠ 35

theorem splitTail_recompose (path : Bytes) (q f : Option Bytes)
    (hp : ∀ b ∈ path, isPathStop b = false) (hq : ∀ x, q = some x → ∀ b ∈ x, b ≠ 35) :
    splitTail (path ++ queryPart q ++ fragPart f) = (path, q, f) := by
  have hpath := @scan_append (fun c => !isPathStop c) path (queryPart q ++ fragPart f)
    (by intro x hx; simp [hp x hx])
    (by intro x xs h; cases q <;> cases f <;> simp_all [queryPart, fragPart, isPathStop] <;>
          (obtain ⟨rfl, -⟩ := h; decide))
  simp only [List.append_assoc] at hpath ⊢
  unfold splitTail
  rw [hpath.1, hpath.2]
  cases q with
  | none => cases f <;> simp [queryPart, fragPart]
  | some x =>
    have hx := @scan_append (· != 35) x (fragPart f) (by intro b hb; simpa using hq x rfl b hb)
      (by intro y ys h; cases f <;> simp_all [fragPart])
    cases f <;> simp_all [queryPart, fragPart]

theorem splitAuth_of_not (s : Bytes) (h : ∀ r, s ≠ 47 :: 47 :: r) : splitAuth s = (none, s) := by
  unfold splitAuth
  split
  · rename_i r; exact absurd rfl (h r)
  · rfl

theorem splitAuth_recompose (a : Option Bytes) (rest : Bytes)
    (ha : ∀ x, a = some x → ∀ b ∈ x, isAuthStop b = false)
    (hstop : a.isSome → ∀ x xs, rest = x :: xs → isAuthStop x = true)
    (hnone : a = none → ∀ r, rest ≠ 47 :: 47 :: r) :
    splitAuth (authPart a ++ rest) = (a, rest) := by
  cases a with
  | none => simp only [authPart, List.nil_append]; exact splitAuth_of_not rest (hnone rfl)
  | some x =>
    have h := @scan_append (fun c => !isAuthStop c) x rest (by intro b hb; simp [ha x rfl b hb])
      (by intro y ys hy; simp [hstop rfl y ys hy])
    simp [authPart, splitAuth, h.1, h.2]

theorem splitScheme_none (s : Bytes)
    (h : (s.dropWhile (fun c => !isSchemeStop c)).head? = some 58 →
      s.takeWhile (fun c => !isSchemeStop c) = []) :
    splitScheme s = (none, s) := by
  unfold splitScheme
  split
  · rename_i rest heq
    rw [h (by rw [heq]; rfl)]
    simp
  · rfl

theorem noScheme_aux (path X : Bytes)
    (hX : ∀ x xs, X = x :: xs → isSchemeStop x = true ∧ x ≠ 58) :
    ((path ++ X).dropWhile (fun c => !isSchemeStop c)).head? = some 58 →
      (path.dropWhile (fun c => !isSchemeStop c)).head? = some 58 ∧
      (path ++ X).takeWhile (fun c => !isSchemeStop c) =
        path.takeWhile (fun c => !isSchemeStop c) := by
  induction path with
  | nil =>
    intro h
    cases X with
    | nil => simp at h
    | cons x xs =>
      obtain ⟨hs, hne⟩ := hX x xs rfl
      simp [hs] at h
      exact absurd h hne
  | cons y ys ih =>
    intro h
    by_cases hy : isSchemeStop y = true
    · simp [hy] at h ⊢
      exact h
    · simp only [Bool.not_eq_true] at hy
      simp only [List.cons_append, List.dropWhile_cons, hy, Bool.not_false, ite_true,
        List.takeWhile_cons] at h ⊢
      exact ⟨(ih h).1, by rw [(ih h).2]⟩

/-- Appendix B inverts §5.3 recomposition on every decomposition satisfying the
round-trip conditions `Components.WF` (which do not check validity: see
`validUriReference`). -/
theorem split_recompose (c : Components) (h : c.WF) : split (recompose c) = c := by
  obtain ⟨scheme, authority, path, query, fragment⟩ := c
  have htail := splitTail_recompose path query fragment h.path h.query
  -- the bytes after the authority start with `/`, `?`, `#` or are empty
  have hrest : authority.isSome → ∀ x xs,
      path ++ queryPart query ++ fragPart fragment = x :: xs → isAuthStop x = true := by
    intro hs x xs hx
    rcases h.pathAuth hs with hp | hp
    · simp only at hp; subst hp
      cases query <;> cases fragment <;> simp_all [queryPart, fragPart] <;>
        (obtain ⟨rfl, -⟩ := hx; decide)
    · cases path with
      | nil => simp at hp
      | cons y ys => simp at hp hx; obtain ⟨rfl, -⟩ := hx; subst hp; decide
  have hnone : authority = none → ∀ r, path ++ queryPart query ++ fragPart fragment ≠ 47 :: 47 :: r := by
    intro hn r hr
    have hpn := h.pathNoAuth hn
    match path, hr with
    | [], hr => cases query <;> cases fragment <;> simp_all [queryPart, fragPart]
    | [y], hr =>
      simp at hr; obtain ⟨rfl, hr⟩ := hr
      cases query <;> cases fragment <;> simp_all [queryPart, fragPart]
    | y :: z :: ys, hr =>
      simp at hr; obtain ⟨rfl, rfl, -⟩ := hr; exact hpn ys rfl
  have hauth := splitAuth_recompose authority (path ++ queryPart query ++ fragPart fragment)
    (h.authority) hrest hnone
  simp only [recompose, split]
  cases scheme with
  | some s =>
    obtain ⟨hne, hs⟩ := h.scheme s rfl
    have hsc := @scan_append (fun c => !isSchemeStop c) s
      (58 :: (authPart authority ++ (path ++ (queryPart query ++ fragPart fragment))))
      (by intro b hb; simp [hs b hb]) (by intro x xs hx; simp at hx; obtain ⟨rfl, -⟩ := hx; decide)
    have hsplit : splitScheme (schemePart (some s) ++ authPart authority ++ path ++
        queryPart query ++ fragPart fragment) =
        (some s, authPart authority ++ path ++ queryPart query ++ fragPart fragment) := by
      unfold splitScheme
      simp only [schemePart, List.append_assoc, List.cons_append, List.nil_append]
      rw [hsc.2]
      simp only
      rw [hsc.1]
      cases s with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    rw [hsplit]
    simp only [List.append_assoc] at hauth ⊢
    rw [hauth]
    simp only
    rw [← List.append_assoc, htail]
  | none =>
    have hsplit : splitScheme (schemePart none ++ authPart authority ++ path ++
        queryPart query ++ fragPart fragment) =
        (none, authPart authority ++ path ++ queryPart query ++ fragPart fragment) := by
      simp only [schemePart, List.nil_append]
      apply splitScheme_none
      cases authority with
      | some x =>
        intro _
        simp [authPart, isSchemeStop]
      | none =>
        intro h58
        simp only [authPart, List.nil_append, List.append_assoc] at h58 ⊢
        have hX : ∀ x xs, queryPart query ++ fragPart fragment = x :: xs →
            isSchemeStop x = true ∧ x ≠ 58 := by
          intro x xs hx
          cases query <;> cases fragment <;> simp_all [queryPart, fragPart] <;>
            (obtain ⟨rfl, -⟩ := hx; decide)
        obtain ⟨hp58, htw⟩ := noScheme_aux path _ hX h58
        rw [htw]
        exact h.noScheme rfl rfl hp58
    rw [hsplit]
    simp only [List.append_assoc] at hauth ⊢
    rw [hauth]
    simp only
    rw [← List.append_assoc, htail]

/-! ## Authority (§3.2) -/

/-- A §3.2 authority, `[ userinfo "@" ] host [ ":" port ]`. -/
structure Authority where
  /-- The userinfo, without its `@`. -/
  userinfo : Option Bytes
  /-- The host; an IP literal keeps its brackets. -/
  host : Bytes
  /-- The port digits, without the `:`. -/
  port : Option Bytes
deriving DecidableEq, Repr

/-- The authority string `[ userinfo "@" ] host [ ":" port ]`. -/
def Authority.render (a : Authority) : Bytes :=
  (match a.userinfo with | some u => u ++ [64] | none => []) ++ a.host ++
    (match a.port with | some p => 58 :: p | none => [])

/-- §3.2.1 `userinfo = *( unreserved / pct-encoded / sub-delims / ":" )`. -/
def isUserinfoByte (c : UInt8) : Bool := isUnreserved c || isSubDelim c || c == 58 || c == 37
/-- A valid §3.2.1 userinfo: userinfo bytes whose triplets are well formed. -/
def validUserinfo (u : Bytes) : Bool := u.all isUserinfoByte && (Cslib.Encoding.PercentEncoding.decode u).isSome

/-- §3.2.2 `reg-name = *( unreserved / pct-encoded / sub-delims )`. -/
def isRegNameByte (c : UInt8) : Bool := isUnreserved c || isSubDelim c || c == 37
/-- A valid §3.2.2 `reg-name`: reg-name bytes whose triplets are well formed. -/
def validRegName (h : Bytes) : Bool := h.all isRegNameByte && (Cslib.Encoding.PercentEncoding.decode h).isSome

/-- §3.2.2 `dec-octet`: 0-255 without leading zeros. -/
def isDecOctet : Bytes → Bool
  | [d] => isDigit d
  | [d1, d2] => 49 ≤ d1 && d1 ≤ 57 && isDigit d2
  | [d1, d2, d3] =>
    (d1 == 49 && isDigit d2 && isDigit d3) ||
    (d1 == 50 && 48 ≤ d2 && d2 ≤ 52 && isDigit d3) ||
    (d1 == 50 && d2 == 53 && 48 ≤ d3 && d3 ≤ 53)
  | _ => false

/-- §3.2.2 `IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet`.
The byte conjunct is implied by the octets; it keeps byte-class facts local. -/
def validIPv4 (h : Bytes) : Bool :=
  h.all (fun c => isDigit c || c == 46) &&
  match h.splitOn 46 with
  | [a, b, c, d] => isDecOctet a && isDecOctet b && isDecOctet c && isDecOctet d
  | _ => false

/-- `h16 = 1*4HEXDIG`. -/
def isH16 (p : Bytes) : Bool := 1 ≤ p.length && p.length ≤ 4 && p.all isHexDig

/-- 16-bit units in a `:`-separated run of pieces: each is an `h16`, except
that the last may be an `IPv4address` (two units, the `ls32` slot) when
`v4Last`. -/
def h16Units (ps : List Bytes) (v4Last : Bool) : Option Nat :=
  match ps.reverse with
  | [] => some 0
  | last :: init =>
    if init.all isH16 then
      if isH16 last then some (init.length + 1)
      else if v4Last && validIPv4 last then some (init.length + 2)
      else none
    else none

/-- Split at the first `::`. -/
def splitDoubleColon : Bytes → Option (Bytes × Bytes)
  | a :: b :: rest =>
    if a == 58 && b == 58 then some ([], rest)
    else (splitDoubleColon (b :: rest)).map (fun p => (a :: p.1, p.2))
  | _ => none

/-- §3.2.2 `IPv6address`. The nine ABNF alternatives say: without `::`, eight
units; with one `::` (standing for at least one zero unit), at most seven
units around it, with `ls32` allowed only as the last piece. -/
def validIPv6 (s : Bytes) : Bool :=
  match splitDoubleColon s with
  | none => h16Units (s.splitOn 58) true == some 8
  | some (l, r) =>
    let lu := if l.isEmpty then some 0 else h16Units (l.splitOn 58) false
    let ru := if r.isEmpty then some 0 else h16Units (r.splitOn 58) true
    match lu, ru with
    | some x, some y => x + y ≤ 7
    | _, _ => false

/-- §3.2.2 `IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" )`;
ABNF literals are case-insensitive, so `v` or `V`. -/
def validIPvFuture : Bytes → Bool
  | v :: rest =>
    (v == 118 || v == 86) &&
    let hex := rest.takeWhile isHexDig
    !hex.isEmpty &&
    match rest.drop hex.length with
    | 46 :: tail => !tail.isEmpty && tail.all (fun c => isUnreserved c || isSubDelim c || c == 58)
    | _ => false
  | [] => false

/-- Bytes of an IP-literal's contents (implied by both alternatives). -/
def isIPLitByte (c : UInt8) : Bool := isUnreserved c || isSubDelim c || c == 58

/-- §3.2.2 `IP-literal = "[" ( IPv6address / IPvFuture ) "]"`. -/
def validIPLiteral : Bytes → Bool
  | 91 :: rest =>
    rest.getLast? == some 93 && rest.dropLast.all isIPLitByte &&
    (validIPv6 rest.dropLast || validIPvFuture rest.dropLast)
  | _ => false

/-- §3.2.2 `host = IP-literal / IPv4address / reg-name`. -/
def validHost (h : Bytes) : Bool := validIPLiteral h || validIPv4 h || validRegName h

/-- How §3.2.2 reads a host: the first of `IP-literal`, `IPv4address` and
`reg-name` that matches ("first-match-wins"), so `1.2.3.4` is an IPv4 address
and `256.1.1.1` a registered name. -/
inductive HostKind where
  | ipLiteral
  | ipv4
  | regName
deriving DecidableEq, Repr

/-- The §3.2.2 host alternative `h` matches, first match wins: IP literal, IPv4 address,
registered name. -/
def hostKind (h : Bytes) : Option HostKind :=
  if validIPLiteral h then some .ipLiteral
  else if validIPv4 h then some .ipv4
  else if validRegName h then some .regName
  else none

theorem validHost_iff_hostKind (h : Bytes) : validHost h = (hostKind h).isSome := by
  unfold validHost hostKind
  cases validIPLiteral h <;> cases validIPv4 h <;> cases validRegName h <;> rfl

/-- §3.2.3 `port = *DIGIT`. -/
def validPort (p : Bytes) : Bool := p.all isDigit

/-- Every part of the authority that is present is valid. -/
def Authority.valid (a : Authority) : Bool :=
  a.userinfo.all validUserinfo && validHost a.host && a.port.all validPort

/-- The userinfo before the first `@`, and the rest; no userinfo when there is no `@`. -/
def splitUserinfo (s : Bytes) : Option Bytes × Bytes :=
  match s.dropWhile (· != 64) with
  | 64 :: rest => (some (s.takeWhile (· != 64)), rest)
  | _ => (none, s)

/-- A host and an optional port: an IP literal runs through the first `]` when `s` starts
with `[`, any other host to the first `:`; a `:` right after the host starts the port.
Other bytes after the host are dropped, so `parseAuthority` rejects such strings when it
renders the parts back. -/
def splitHostPort (s : Bytes) : Bytes × Option Bytes :=
  let hr : Bytes × Bytes :=
    if s.head? == some 91 then
      (s.takeWhile (· != 93) ++ (s.dropWhile (· != 93)).take 1, (s.dropWhile (· != 93)).drop 1)
    else (s.takeWhile (· != 58), s.dropWhile (· != 58))
  match hr.2 with
  | 58 :: p => (hr.1, some p)
  | _ => (hr.1, none)

/-- The unique §3.2 decomposition of a valid authority, or `none`. -/
def parseAuthority (s : Bytes) : Option Authority :=
  let ui := splitUserinfo s
  let hp := splitHostPort ui.2
  let a : Authority := ⟨ui.1, hp.1, hp.2⟩
  if a.valid && a.render == s then some a else none

/-! ## Absolute URIs with an authority -/

/-- `scheme "://" authority path-abempty [ "?" query ] [ "#" fragment ]`. -/
structure HierUri where
  /-- The scheme. -/
  scheme : Bytes
  /-- The authority. -/
  auth : Authority
  /-- The `path-abempty`. -/
  path : Bytes
  /-- The query, without its `?`. -/
  query : Option Bytes
  /-- The fragment, without its `#`. -/
  fragment : Option Bytes
deriving DecidableEq, Repr

/-- The five components of the URI. -/
def HierUri.toComponents (u : HierUri) : Components :=
  ⟨some u.scheme, some u.auth.render, u.path, u.query, u.fragment⟩

/-- The URI string, by §5.3 recomposition. -/
def HierUri.render (u : HierUri) : Bytes := recompose u.toComponents

/-- §3.1 `scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )`. -/
def isSchemeByte (c : UInt8) : Bool := isAlpha c || isDigit c || c == 43 || c == 45 || c == 46
/-- A valid §3.1 scheme: a letter, then scheme bytes. -/
def validScheme : Bytes → Bool
  | c :: cs => isAlpha c && cs.all isSchemeByte
  | [] => false

/-- §3.3 `path-abempty = *( "/" segment )`. -/
def isPathByte (c : UInt8) : Bool := isPcharLit c || c == 47 || c == 37
/-- A valid §3.3 `path-abempty`: empty or starting with `/`, of path bytes whose triplets
are well formed. -/
def validPathAbempty (p : Bytes) : Bool :=
  (p.isEmpty || p.head? == some 47) && p.all isPathByte && (Cslib.Encoding.PercentEncoding.decode p).isSome

/-- §3.4 `query = *( pchar / "/" / "?" )`; §3.5 gives `fragment` the same
grammar. -/
def isQueryByte (c : UInt8) : Bool := isPcharLit c || c == 47 || c == 63 || c == 37
/-- A valid §3.4 query, or §3.5 fragment: query bytes whose triplets are well formed. -/
def validQuery (q : Bytes) : Bool := q.all isQueryByte && (Cslib.Encoding.PercentEncoding.decode q).isSome

/-- Every component of the URI is valid. -/
def HierUri.valid (u : HierUri) : Bool :=
  validScheme u.scheme && u.auth.valid && validPathAbempty u.path &&
  u.query.all validQuery && u.fragment.all validQuery

/-! ## URI-reference validity (§3, §4.1, §4.2, Appendix A)

`split` is the non-validating Appendix B decomposition and `Components.WF` is
only the condition under which it inverts `recompose`; these predicates decide
the grammar itself on that decomposition. -/

/-- §3.3 `path-absolute = "/" [ segment-nz *( "/" segment ) ]`: begins with `/`
but not with `//`. -/
def validPathAbsolute (p : Bytes) : Bool :=
  p.head? == some 47 && (p.drop 1).head? != some 47 && p.all isPathByte && (Cslib.Encoding.PercentEncoding.decode p).isSome

/-- §3.3 `path-rootless = segment-nz *( "/" segment )`: nonempty, not beginning
with `/`. -/
def validPathRootless (p : Bytes) : Bool :=
  !p.isEmpty && p.head? != some 47 && p.all isPathByte && (Cslib.Encoding.PercentEncoding.decode p).isSome

/-- §3.3 `path-noscheme = segment-nz-nc *( "/" segment )`: a rootless path whose
first segment holds no `:`. -/
def validPathNoscheme (p : Bytes) : Bool :=
  validPathRootless p && !(p.takeWhile (· != 47)).contains 58

/-- §3 `hier-part` (`relative = false`) or §4.2 `relative-part`
(`relative = true`) of a decomposition. -/
def validPart (relative : Bool) (c : Components) : Bool :=
  match c.authority with
  | some a => (parseAuthority a).isSome && validPathAbempty c.path
  | none =>
    c.path.isEmpty || validPathAbsolute c.path ||
      (if relative then validPathNoscheme c.path else validPathRootless c.path)

/-- §4.1 `URI-reference = URI / relative-ref`, decided on the Appendix B
decomposition, which §3 and Appendix B say every URI-reference parses into. -/
def validUriReference (s : Bytes) : Bool :=
  let c := split s
  (match c.scheme with
    | some sch => validScheme sch && validPart false c
    | none => validPart true c) &&
  c.query.all validQuery && c.fragment.all validQuery

/-- §4.3 `absolute-URI = scheme ":" hier-part [ "?" query ]`: a valid URI
reference with a scheme and no fragment (not even an empty one). -/
def validAbsoluteUri (s : Bytes) : Bool :=
  validUriReference s && (split s).scheme.isSome && (split s).fragment.isNone

end Rfc3986Uri
