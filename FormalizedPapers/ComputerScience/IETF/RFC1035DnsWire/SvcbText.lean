/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC1035DnsWire.Svcb

/-!
# SvcParams in presentation format (RFC 9460 §2.1, §7, §8, Appendix A)

A SvcParam is written `key=value`. Keys are registered names or `keyNNNNN` (§2.1). A value is a
char-string under the Appendix A grammar: `\DDD` is the octet DDD, `\X` is X, and only a quoted
value may hold whitespace. Lists are comma-separated, and after char-string decoding `\,` and
`\\` stand for `,` and `\` inside an item (Appendix A.1). Tokenizing a zone-file line into
`key=value` pairs, `ipv6hint` text and `ech` (base64) are out of scope.
-/

namespace DnsWire.Svcb

/-- `non-special` (Appendix A): VCHAR except `"`, `;`, `(`, `)` and `\`. -/
def nonSpecial (c : UInt8) : Bool :=
  decide (0x21 ≤ c.toNat ∧ c.toNat ≤ 0x7E) &&
    !(decide (c = 34) || decide (c = 59) || decide (c = 40) || decide (c = 41) || decide (c = 92))

/-- `non-digit` (Appendix A): VCHAR except digits. -/
def nonDigit (c : UInt8) : Bool := decide (0x21 ≤ c.toNat ∧ c.toNat ≤ 0x7E) && !isDigit c

/-- `WSP`: space or horizontal tab. -/
def isWsp (c : UInt8) : Bool := decide (c = 32) || decide (c = 9)

/-- Character-string decoding (Appendix A) of a body: `non-special` octets are themselves, `\`
followed by a `non-digit` is that octet, and `\DDD` with DDD a `dec-octet` (000-255) is that
octet. Inside quotes (`quoted`), `WSP` and `\` `WSP` are allowed too and stand for the
whitespace octet. Anything else is an error. -/
def charString (quoted : Bool) : Bytes → Option Bytes
  | [] => some []
  | 92 :: d1 :: d2 :: d3 :: rest =>
    if isDigit d1 then
      if isDigit d2 && isDigit d3 &&
          decide ((d1.toNat - 48) * 100 + (d2.toNat - 48) * 10 + (d3.toNat - 48) ≤ 255) then
        (charString quoted rest).map
          (UInt8.ofNat ((d1.toNat - 48) * 100 + (d2.toNat - 48) * 10 + (d3.toNat - 48)) :: ·)
      else none
    else if nonDigit d1 || (quoted && isWsp d1) then
      (charString quoted (d2 :: d3 :: rest)).map (d1 :: ·)
    else none
  | 92 :: x :: rest =>
    if nonDigit x || (quoted && isWsp x) then (charString quoted rest).map (x :: ·) else none
  | [92] => none
  | c :: rest =>
    if nonSpecial c || (quoted && isWsp c) then (charString quoted rest).map (c :: ·) else none

/-- `charString` with the decoded octets so far in `acc`, in reverse: one tail call per step. -/
def charStringTR (quoted : Bool) : Bytes → Bytes → Option Bytes
  | [], acc => some acc.reverse
  | 92 :: d1 :: d2 :: d3 :: rest, acc =>
    if isDigit d1 then
      if isDigit d2 && isDigit d3 &&
          decide ((d1.toNat - 48) * 100 + (d2.toNat - 48) * 10 + (d3.toNat - 48) ≤ 255) then
        charStringTR quoted rest
          (UInt8.ofNat ((d1.toNat - 48) * 100 + (d2.toNat - 48) * 10 + (d3.toNat - 48)) :: acc)
      else none
    else if nonDigit d1 || (quoted && isWsp d1) then
      charStringTR quoted (d2 :: d3 :: rest) (d1 :: acc)
    else none
  | 92 :: x :: rest, acc =>
    if nonDigit x || (quoted && isWsp x) then charStringTR quoted rest (x :: acc) else none
  | [92], _ => none
  | c :: rest, acc =>
    if nonSpecial c || (quoted && isWsp c) then charStringTR quoted rest (c :: acc) else none

theorem charStringTR_eq (quoted : Bool) (b : Bytes) : ∀ acc : Bytes,
    charStringTR quoted b acc = (charString quoted b).map (acc.reverse ++ ·) := by
  induction b using charString.induct quoted with
  | case1 => intro acc; simp [charStringTR, charString]
  | case2 d1 d2 d3 rest h1 h2 ih =>
    intro acc; simp only [charStringTR, charString, h1, h2, ↓reduceIte, ih]
    cases charString quoted rest <;> simp
  | case3 d1 d2 d3 rest h1 h2 => intro acc; simp [charStringTR, charString, h1, h2]
  | case4 d1 d2 d3 rest h1 h2 ih =>
    intro acc; simp only [charStringTR, charString, h1, h2, ↓reduceIte, Bool.false_eq_true, ih]
    cases charString quoted (d2 :: d3 :: rest) <;> simp
  | case5 d1 d2 d3 rest h1 h2 => intro acc; simp [charStringTR, charString, h1, h2]
  | case6 x rest hne h ih =>
    intro acc
    rw [charString.eq_3 _ _ _ hne, charStringTR.eq_3 _ _ _ _ hne]
    simp only [h, ↓reduceIte, ih]
    cases charString quoted rest <;> simp
  | case7 x rest hne h =>
    intro acc
    rw [charString.eq_3 _ _ _ hne, charStringTR.eq_3 _ _ _ _ hne]
    simp [h]
  | case8 => intro acc; simp [charStringTR, charString]
  | case9 c rest h1 h2 h3 h ih =>
    intro acc
    rw [charString.eq_5 _ _ _ h1 h2 h3, charStringTR.eq_5 _ _ _ _ h1 h2 h3]
    simp only [h, ↓reduceIte, ih]
    cases charString quoted rest <;> simp
  | case10 c rest h1 h2 h3 h =>
    intro acc
    rw [charString.eq_5 _ _ _ h1 h2 h3, charStringTR.eq_5 _ _ _ _ h1 h2 h3]
    simp [h]

/-- The executable form of `charString` (`charString_eq_charStringImpl`). -/
def charStringImpl (quoted : Bool) (b : Bytes) : Option Bytes := charStringTR quoted b []

@[csimp] theorem charString_eq_charStringImpl : @charString = @charStringImpl := by
  funext quoted b
  simp [charStringImpl, charStringTR_eq]

/-- A value as written (`char-string`, Appendix A): `quoted` (`"` body `"`, possibly empty) or
`contiguous` (one or more octets, no whitespace). -/
def valueText (s : Bytes) : Option Bytes :=
  match s with
  | 34 :: body =>
    if body.getLast? = some 34 then charString true body.dropLast else none
  | _ => if s.isEmpty then none else charString false s

/-- Appendix A.1 comma-separated list decoding, after character-string decoding: items split at
`,`; inside an item `\,` is `,` and `\\` is `\`; any other `\` and empty items are errors. -/
def commaList (s : Bytes) : Option (List Bytes) :=
  let rec
  /-- Tail-recursive scan: `cur` is the current item reversed, `acc` the finished items
  reversed. -/
  go : Bytes → Bytes → List Bytes → Option (List Bytes)
    | [], cur, acc => if cur.isEmpty then none else some (cur.reverse :: acc).reverse
    | 44 :: rest, cur, acc => if cur.isEmpty then none else go rest [] (cur.reverse :: acc)
    | 92 :: 44 :: rest, cur, acc => go rest (44 :: cur) acc
    | 92 :: 92 :: rest, cur, acc => go rest (92 :: cur) acc
    | 92 :: _, _, _ => none
    | c :: rest, cur, acc => go rest (c :: cur) acc
  if s.isEmpty then some [] else go s [] []

/-- Decimal digits as a number, if all octets are digits and there is at least one. The value
saturates at 65536: every use compares it with a bound of at most 65536 (a key below 65535, a
port below 65536, an IPv4 octet of at most 255), and saturation keeps the arithmetic below
655,370 however many digits there are. -/
def decimal (s : Bytes) : Option Nat :=
  if !s.isEmpty && s.all isDigit then
    some (s.foldl (fun n c => min 65536 (n * 10 + (c.toNat - 48))) 0)
  else none

/-- A key in presentation format: a registered name or `key` followed by a decimal number
(§2.1: "keyNNNNN"; leading zeros are not allowed). Key 65535 is "Invalid key" (§14.3.2). -/
def keyOfText (s : Bytes) : Option Nat :=
  if s = b!"mandatory" then some Key.mandatory
  else if s = b!"alpn" then some Key.alpn
  else if s = b!"no-default-alpn" then some Key.noDefaultAlpn
  else if s = b!"port" then some Key.port
  else if s = b!"ipv4hint" then some Key.ipv4hint
  else if s = b!"ech" then some Key.ech
  else if s = b!"ipv6hint" then some Key.ipv6hint
  else if s.take 3 = b!"key" then
    match decimal (s.drop 3) with
    | some k => if k < 65535 && ((s.drop 3).length = 1 || decide ((s.drop 3).head? ≠ some 48))
        then some k else none
    | none => none
  else none

/-- A dotted-quad IPv4 address (four decimal octets 0-255) as its four octets. §7.3 requires the
textual form of RFC 4001 (`DISPLAY-HINT "1d.1d.1d.1d"`), whose rendering omits leading zeros
(RFC 2579), so a component of two or more digits must not start with `0`. -/
def ipv4Text (s : Bytes) : Option Bytes :=
  let parts := s.splitOnP fun c => decide (c.toNat = 46)
  if parts.length = 4 then
    parts.foldr (fun p acc => match decimal p, acc with
      | some v, some bs =>
        if v ≤ 255 && p.length ≤ 3 && (p.length = 1 || decide (p.head? ≠ some 48)) then
          some (UInt8.ofNat v :: bs)
        else none
      | _, _ => none) (some [])
  else none

/-- The wire value of a `key=value` SvcParam, from the value's decoded char-string `v` (what
`valueText` returns). `ech` and `ipv6hint` text are out of scope (`none`); other keys are opaque
octets. -/
def valueWire (key : Nat) (v : Bytes) : Option Bytes :=
  if key = Key.mandatory then
    -- §8: keys in any order but not twice, and not `mandatory` itself; the wire lists them in
    -- increasing order.
    match commaList v with
    | some items@(_ :: _) =>
      ((items.mapM fun it => (keyOfText it).filter (· != Key.mandatory)).bind (sortBy id)).map
        fun ks => (ks.map u16).flatten
    | _ => none
  else if key = Key.alpn then
    match commaList v with
    | some ids@(_ :: _) =>
      if ids.all (fun i => decide (0 < i.length ∧ i.length ≤ 255)) then
        some (ids.map fun i => UInt8.ofNat i.length :: i).flatten
      else none
    | _ => none
  else if key = Key.noDefaultAlpn then (if v.isEmpty then some [] else none)
  else if key = Key.port then (decimal v).bind fun p => if p < 65536 then some (u16 p) else none
  else if key = Key.ipv4hint then
    match commaList v with
    | some as@(_ :: _) => (as.mapM ipv4Text).map List.flatten
    | _ => none
  else if key = Key.ech || key = Key.ipv6hint then none
  else some v

/-- The keys whose presentation value "MUST NOT contain escape sequences": `mandatory` (§8),
`port` (§7.2), `ipv4hint` and `ipv6hint` (§7.3). -/
def noEscapeKey (k : Nat) : Bool :=
  decide (k = Key.mandatory) || decide (k = Key.port) || decide (k = Key.ipv4hint) ||
    decide (k = Key.ipv6hint)

/-- A value without its surrounding quotes, if it has them. -/
def unquote (s : Bytes) : Bytes :=
  match s with
  | 34 :: body => if body.getLast? = some 34 then body.dropLast else s
  | _ => s

/-- A SvcParam from its key text and its value text (§2.1); an absent `=value` is `none` here.
A key written `keyNNNNN` takes the decoded value as its wire value (§2.1: "the decoded value SHALL
be used as its wire-format encoding"), registered numbers included. A registered name converts the
value per key (`valueWire`), and for the keys of `noEscapeKey` a `\` in the value is an error. A
wire value of 65536 octets or more does not fit the length field and is an error, so every result
is `Param.Valid` (`paramText_valid`). -/
def paramText (key value : Bytes) : Option Param :=
  match keyOfText key, valueText value with
  | some k, some v =>
    if key.take 3 = b!"key" then (if v.length < 65536 then some ⟨k, v⟩ else none)
    else if noEscapeKey k && (unquote value).any (fun c => decide (c = 92)) then none
    else (valueWire k v).bind fun w => if w.length < 65536 then some ⟨k, w⟩ else none
  | _, _ => none

/-- Every SvcParam read from presentation format is in the wire domain. -/
theorem keyOfText_lt {s : Bytes} {k : Nat} (h : keyOfText s = some k) : k < 65535 := by
  unfold keyOfText at h
  repeat' (first | (split at h <;> try simp_all [Key.mandatory, Key.alpn, Key.noDefaultAlpn,
    Key.port, Key.ipv4hint, Key.ech, Key.ipv6hint]))
  all_goals omega

/-- Every SvcParam read from presentation format is `Param.Valid`. -/
theorem paramText_valid {key value : Bytes} {p : Param} (h : paramText key value = some p) :
    p.Valid := by
  unfold paramText at h
  split at h
  · rename_i k v hk _
    have hk' := keyOfText_lt hk
    split at h
    · split at h
      · cases h; simp [Param.Valid]; omega
      · cases h
    · split at h
      · cases h
      · cases hw : valueWire k v with
        | none => simp [hw] at h
        | some w =>
          simp only [hw, Option.bind_some] at h
          split at h
          · cases h; simp [Param.Valid]; omega
          · cases h
  · cases h

end DnsWire.Svcb
