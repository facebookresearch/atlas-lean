/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC6350Vcard.Spec.Text

/-!
# Content lines (RFC 6350 §3.2, §3.3)

`unfold` is §3.2's unfolding over physical lines (the CRLF line breaks already removed),
`parseLine` is §3.3's `contentline` without the CRLF, and `encodeLine` writes one. The
headline is `parseLine_encodeLine`: every well-formed content line is read back exactly.

Interpretation: §3.3 lets an unquoted `param-value` contain COMMA (it is a
`SAFE-CHAR`) while `any-param` also separates values with COMMA. `parseLine` reads an
unquoted COMMA as the separator, so a value containing one must be quoted.
-/

namespace Rfc6350

/-! ## Unfolding (§3.2) -/

/-- `WSP`: SPACE or HTAB. -/
def isWsp (c : Char) : Bool := c == ' ' || c == '\t'

/-- §3.2: a physical line that starts with a SPACE or HTAB continues the logical line
before it, without that one white-space character. A continuation with nothing before
it starts the first logical line. -/
def unfoldFrom (cur : Str) : List Str → List Str
  | [] => [cur]
  | (c :: rest) :: ls => if isWsp c then unfoldFrom (cur ++ rest) ls else cur :: unfoldFrom (c :: rest) ls
  | [] :: ls => cur :: unfoldFrom [] ls

/-- §3.2 unfolding of physical lines. A first line that starts with white space (an orphan
continuation, which §3.2 never produces) is kept as a line of its own. -/
def unfold : List Str → List Str
  | [] => []
  | l :: ls => unfoldFrom l ls

/-- One logical line folded at the given chunk boundaries: the first chunk as is, every
later one after a SPACE. -/
def foldChunks : List Str → List Str
  | [] => []
  | c :: cs => c :: cs.map (' ' :: ·)

theorem unfoldFrom_chunks (cur : Str) (cs : List Str) (rest : List Str) :
    unfoldFrom cur (cs.map (' ' :: ·) ++ rest) = unfoldFrom (cur ++ cs.flatten) rest := by
  induction cs generalizing cur with
  | nil => simp
  | cons c cs ih =>
    show unfoldFrom cur ((' ' :: c) :: (cs.map (' ' :: ·) ++ rest)) = _
    rw [unfoldFrom]
    simp only [show isWsp ' ' = true from rfl, ite_true]
    rw [ih, List.flatten_cons, List.append_assoc]

/-- A logical line, given as its chunks, that `unfold` reads as a new line: it has a chunk, and
its first chunk does not start with white space. The first chunk may be empty: its physical line
is then empty and ends the logical line before it, so the chunks after it may start with white
space (`[[], [' ']]` folds to an empty line and `"  "`, which unfold to the logical line `" "`). -/
def StartsLine (cs : List Str) : Prop :=
  cs ≠ [] ∧ ∀ c ∈ cs.head?, ∀ x ∈ c.head?, isWsp x = false

theorem unfoldFrom_foldAll (cur : Str) (ls : List (List Str)) (h : ∀ cs ∈ ls, StartsLine cs) :
    unfoldFrom cur (ls.flatMap foldChunks) = cur :: ls.map List.flatten := by
  induction ls generalizing cur with
  | nil => simp [unfoldFrom]
  | cons cs ls ih =>
    have hcs := h cs (List.mem_cons_self ..)
    have ih' := fun cur => ih cur (fun c hc => h c (List.mem_cons_of_mem _ hc))
    obtain ⟨hne, hst⟩ := hcs
    match cs, hne, hst with
    | c :: cs, _, hst =>
      have hst' : ∀ x ∈ c.head?, isWsp x = false := hst c rfl
      simp only [List.flatMap_cons, foldChunks, List.cons_append, List.map_cons, List.flatten_cons]
      match c, hst' with
      | [], _ =>
        simp only [unfoldFrom]
        rw [unfoldFrom_chunks, ih']
      | x :: xs, hx =>
        have hx' : isWsp x = false := hx x rfl
        simp only [unfoldFrom, hx', Bool.false_eq_true, ite_false]
        rw [unfoldFrom_chunks, ih']

/-- §3.2 round trip: folding each logical line at any chunk boundaries (the first chunk as
is, every later one after a SPACE) and unfolding gives the logical lines back, provided each
logical line after the first has a first chunk that does not start with white space
(`StartsLine`; a physical line that does is a continuation by definition). Every §3.2 fold
that uses SPACE is such a chunking with non-empty chunks (a CRLF and SPACE go between two
characters); the theorem also allows empty
chunks, which §3.2 does not produce. Folds with HTAB unfold the same way (`isWsp`) but are not
covered by this theorem. -/
theorem unfold_foldChunks (cs : List Str) (ls : List (List Str)) (hcs : cs ≠ [])
    (h : ∀ l ∈ ls, StartsLine l) :
    unfold ((cs :: ls).flatMap foldChunks) = (cs :: ls).map List.flatten := by
  match cs, hcs with
  | c :: cs, _ =>
    simp only [List.flatMap_cons, foldChunks, List.cons_append, unfold, List.map_cons,
      List.flatten_cons]
    rw [unfoldFrom_chunks, unfoldFrom_foldAll _ _ h]

/-! ## Content lines (§3.3) -/

/-- `group`, `name`, `iana-token` characters: ALPHA / DIGIT / "-". -/
def isNameChar (c : Char) : Bool := isAlpha c || isDigit c || c == '-'

/-- `NON-ASCII`: a scalar value at or above U+0080 (§3.3, with UTF-8 per §3.1). -/
def isNonAscii (c : Char) : Bool := decide (0x80 ≤ c.toNat)

/-- `SAFE-CHAR = WSP / "!" / %x23-39 / %x3C-7E / NON-ASCII`. -/
def isSafe (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '!' || ('#' ≤ c && c ≤ '9') || ('<' ≤ c && c ≤ '~') || isNonAscii c

/-- `QSAFE-CHAR = WSP / "!" / %x23-7E / NON-ASCII`. -/
def isQSafe (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '!' || ('#' ≤ c && c ≤ '~') || isNonAscii c

/-- `VALUE-CHAR = WSP / VCHAR / NON-ASCII`. -/
def isValueChar (c : Char) : Bool :=
  c == ' ' || c == '\t' || ('!' ≤ c && c ≤ '~') || isNonAscii c

/-- A character of an unquoted parameter value: a `SAFE-CHAR` other than COMMA, which
separates values (see the module note). -/
def isPChar (c : Char) : Bool := isSafe c && c != ','

/-- A §3.3 `param`: a parameter name and its values (quotes removed). -/
structure Param where
  /-- `param-name`. -/
  name : Str
  /-- The `param-value`s, at least one in a well-formed line. -/
  values : List Str
  deriving DecidableEq, Repr

/-- A §3.3 `contentline` without its CRLF. -/
structure ContentLine where
  /-- The optional `group`. -/
  group : Option Str
  /-- The property `name`. -/
  name : Str
  /-- The parameters, in order. -/
  params : List Param
  /-- The `value`, as written (still escaped). -/
  value : Str
  deriving DecidableEq, Repr

/-- One `param-value`: quoted (`DQUOTE *QSAFE-CHAR DQUOTE`, quotes removed) or not. -/
def parsePValue : Str → Option (Str × Str)
  | '"' :: cs =>
    match spanP isQSafe cs with
    | (v, '"' :: r) => some (v, r)
    | _ => none
  | cs => some (spanP isPChar cs)

/-- `param-value *("," param-value)`; `fuel` bounds the number of values. -/
def parseValues : Nat → Str → Option (List Str × Str)
  | 0, _ => none
  | n + 1, s =>
    match parsePValue s with
    | none => none
    | some (v, ',' :: r) =>
      match parseValues n r with
      | some (vs, r') => some (v :: vs, r')
      | none => none
    | some (v, r) => some ([v], r)

/-- `*(";" param)` with `param = param-name "=" values`; `fuel` bounds the count. -/
def parseParams : Nat → Str → Option (List Param × Str)
  | 0, _ => none
  | n + 1, ';' :: s =>
    match spanP isNameChar s with
    | (pn@(_ :: _), '=' :: r) =>
      match parseValues (r.length + 1) r with
      | some (vs, r') =>
        match parseParams n r' with
        | some (ps, r'') => some (⟨pn, vs⟩ :: ps, r'')
        | none => none
      | none => none
    | _ => none
  | _ + 1, s => some ([], s)

/-- `contentline` without its CRLF: `[group "."] name *(";" param) ":" value`. -/
def parseLine (s : Str) : Option ContentLine :=
  match spanP isNameChar s with
  | ([], _) => none
  | (t, '.' :: r) =>
    match spanP isNameChar r with
    | ([], _) => none
    | (n, r') => parseRest (some t) n r'
  | (t, r) => parseRest none t r
where
  /-- The parameters, the COLON and the value after the group and name. -/
  parseRest (g : Option Str) (n : Str) (r : Str) : Option ContentLine :=
    match parseParams (r.length + 1) r with
    | some (ps, ':' :: v) => if v.all isValueChar then some ⟨g, n, ps, v⟩ else none
    | _ => none

/-- A `param-value` as written: unquoted when every character may stand unquoted, else quoted. -/
def encodePValue (v : Str) : Str := if v.all isPChar then v else '"' :: v ++ ['"']

/-- Parameter values as written, separated by COMMA. -/
def encodeValues : List Str → Str
  | [] => []
  | [v] => encodePValue v
  | v :: vs => encodePValue v ++ ',' :: encodeValues vs

/-- A parameter as written: `;`, the name, `=`, the values. -/
def encodeParam (p : Param) : Str := ';' :: p.name ++ '=' :: encodeValues p.values

/-- A content line as written (without its CRLF). -/
def encodeLine (l : ContentLine) : Str :=
  (match l.group with | some g => g ++ ['.'] | none => []) ++ l.name ++
    l.params.flatMap encodeParam ++ ':' :: l.value

/-- A nonempty string of name characters (`group`, `name`, `param-name`). -/
def NameOk (s : Str) : Prop := s ≠ [] ∧ ∀ c ∈ s, isNameChar c = true

/-- What §3.3 lets a content line carry: names of name characters, at least one value per
parameter, quoted-safe parameter values, value characters in the value. -/
def LineOk (l : ContentLine) : Prop :=
  (∀ g, l.group = some g → NameOk g) ∧ NameOk l.name ∧
  (∀ p ∈ l.params, NameOk p.name ∧ p.values ≠ [] ∧ ∀ v ∈ p.values, ∀ c ∈ v, isQSafe c = true) ∧
  ∀ c ∈ l.value, isValueChar c = true

theorem parsePValue_of_ne (s : Str) (h : s.head? ≠ some '"') :
    parsePValue s = some (spanP isPChar s) := by
  match s with
  | [] => rfl
  | c :: cs =>
    have hc : c ≠ '"' := fun e => h (by simp [e])
    unfold parsePValue
    split
    · rename_i heq; simp at heq; exact absurd heq.1 hc
    · rfl

/-- A separator that may follow a parameter value in an encoded line. -/
def IsSep (c : Char) : Prop := c = ',' ∨ c = ';' ∨ c = ':'

theorem sep_not_pchar {c : Char} (h : IsSep c) : isPChar c = false := by
  rcases h with h | h | h <;> subst h <;> decide

theorem sep_ne_quote {c : Char} (h : IsSep c) : c ≠ '"' := by
  rcases h with h | h | h <;> subst h <;> decide

theorem pchar_ne_quote {c : Char} (h : isPChar c = true) : c ≠ '"' := by
  intro e; subst e; simp [isPChar, isSafe, isNonAscii] at h

theorem parsePValue_encode (v : Str) (c : Char) (rest : Str)
    (hv : ∀ x ∈ v, isQSafe x = true) (hc : IsSep c) :
    parsePValue (encodePValue v ++ c :: rest) = some (v, c :: rest) := by
  unfold encodePValue
  by_cases hp : v.all isPChar = true
  · simp only [hp, ite_true]
    have hall : ∀ x ∈ v, isPChar x = true := by simpa using hp
    rw [parsePValue_of_ne]
    · rw [spanP_split v c rest hall (sep_not_pchar hc)]
    · match v, hall with
      | [], _ => simpa using sep_ne_quote hc
      | x :: xs, hall => simpa using pchar_ne_quote (hall x (List.mem_cons_self ..))
  · simp only [hp, Bool.false_eq_true, ite_false, List.cons_append, List.append_assoc,
      List.nil_append]
    show (match spanP isQSafe (v ++ '"' :: c :: rest) with
      | (v, '"' :: r) => some (v, r)
      | _ => none) = some (v, c :: rest)
    rw [spanP_split v '"' (c :: rest) hv (by decide)]
    rfl

theorem parseValues_encode (vs : List Str) (c : Char) (rest : Str) (n : Nat)
    (hne : vs ≠ []) (hn : vs.length ≤ n)
    (hv : ∀ v ∈ vs, ∀ x ∈ v, isQSafe x = true) (hc : c = ';' ∨ c = ':') :
    parseValues n (encodeValues vs ++ c :: rest) = some (vs, c :: rest) := by
  have hsep : IsSep c := by rcases hc with h | h <;> simp [IsSep, h]
  induction vs generalizing n with
  | nil => exact absurd rfl hne
  | cons v vs ih =>
    match n, hn with
    | n + 1, hn =>
      have hv0 : ∀ x ∈ v, isQSafe x = true := hv v (List.mem_cons_self ..)
      match vs, ih with
      | [], _ =>
        simp only [encodeValues, parseValues]
        rw [parsePValue_encode v c rest hv0 hsep]
        rcases hc with h | h <;> subst h <;> rfl
      | w :: ws, ih =>
        have ih' := ih n (by simp) (by simp at hn; omega)
          (fun u hu => hv u (List.mem_cons_of_mem _ hu))
        simp only [encodeValues, List.append_assoc, List.cons_append]
        unfold parseValues
        rw [parsePValue_encode v ',' _ hv0 (Or.inl rfl)]
        simp only
        rw [show encodeValues (w :: ws) ++ c :: rest = encodeValues (w :: ws) ++ c :: rest from rfl]
        rw [ih']

theorem encodeValues_length (vs : List Str) : vs.length ≤ (encodeValues vs).length + 1 := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    match vs, ih with
    | [], _ => simp
    | w :: ws, ih => simp only [encodeValues, List.length_append, List.length_cons] at ih ⊢; omega

theorem encodeParams_head (ps : List Param) (v : Str) :
    ∃ c r, ps.flatMap encodeParam ++ ':' :: v = c :: r ∧ (c = ';' ∨ c = ':') := by
  match ps with
  | [] => exact ⟨':', v, by simp, Or.inr rfl⟩
  | p :: ps =>
    exact ⟨';', (p.name ++ '=' :: encodeValues p.values) ++ (ps.flatMap encodeParam ++ ':' :: v),
      by simp [encodeParam], Or.inl rfl⟩

/-- A parameter §3.3 allows: a name, at least one value, quoted-safe characters. -/
def ParamOk (p : Param) : Prop :=
  NameOk p.name ∧ p.values ≠ [] ∧ ∀ v ∈ p.values, ∀ c ∈ v, isQSafe c = true

theorem eq_not_name : isNameChar '=' = false := by decide
theorem colon_not_name : isNameChar ':' = false := by decide
theorem semi_not_name : isNameChar ';' = false := by decide
theorem dot_not_name : isNameChar '.' = false := by decide

theorem parseParams_semi (n : Nat) (s : Str) :
    parseParams (n + 1) (';' :: s) =
      match spanP isNameChar s with
      | (pn@(_ :: _), '=' :: r) =>
        match parseValues (r.length + 1) r with
        | some (vs, r') =>
          match parseParams n r' with
          | some (ps, r'') => some (⟨pn, vs⟩ :: ps, r'')
          | none => none
        | none => none
      | _ => none := rfl

theorem parseParams_encode (ps : List Param) (v : Str) (n : Nat) (hn : ps.length < n)
    (hps : ∀ p ∈ ps, ParamOk p) :
    parseParams n (ps.flatMap encodeParam ++ ':' :: v) = some (ps, ':' :: v) := by
  induction ps generalizing n with
  | nil =>
    match n, hn with
    | m + 1, _ => simp only [List.flatMap_nil, List.nil_append]; rfl
  | cons p ps ih =>
    match n, hn with
    | m + 1, hn =>
      obtain ⟨⟨hpn, hpc⟩, hvne, hvq⟩ := hps p (List.mem_cons_self ..)
      have ih' := ih m (by simp at hn; omega) (fun q hq => hps q (List.mem_cons_of_mem _ hq))
      obtain ⟨c, r, hcr, hc⟩ := encodeParams_head ps v
      simp only [List.flatMap_cons, encodeParam, List.cons_append, List.append_assoc]
      rw [parseParams_semi, spanP_split p.name '=' _ hpc eq_not_name]
      match hname : p.name, hpn with
      | x :: xs, _ =>
        simp only
        rw [hcr, parseValues_encode p.values c r _ hvne _ hvq hc]
        · simp only
          rw [← hcr, ih']
          simp [← hname]
        · have := encodeValues_length p.values
          simp only [List.length_append, List.length_cons]
          omega

theorem parseLine_rest (g : Option Str) (n : Str) (l : ContentLine)
    (hps : ∀ p ∈ l.params, ParamOk p) (hv : ∀ c ∈ l.value, isValueChar c = true) :
    parseLine.parseRest g n (l.params.flatMap encodeParam ++ ':' :: l.value) =
      some ⟨g, n, l.params, l.value⟩ := by
  unfold parseLine.parseRest
  rw [parseParams_encode _ _ _ _ hps]
  · have : l.value.all isValueChar = true := by simpa using hv
    simp [this]
  · have h1 : ∀ ps : List Param, ps.length ≤ (ps.flatMap encodeParam).length := by
      intro ps; induction ps with
      | nil => simp
      | cons q qs ih =>
        simp only [List.flatMap_cons, List.length_append, encodeParam, List.length_cons]; omega
    have := h1 l.params
    simp only [List.length_append, List.length_cons]
    omega

theorem parseLine_nogroup (t : Str) (c : Char) (r : Str) (ht : NameOk t)
    (hc : isNameChar c = false) (hd : c ≠ '.') :
    parseLine (t ++ c :: r) = parseLine.parseRest none t (c :: r) := by
  obtain ⟨hne, hall⟩ := ht
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
  unfold parseLine
  rw [spanP_split _ c r hall hc]
  split
  · rename_i heq; simp at heq
  · rename_i heq; simp at heq; exact absurd heq.2.1 hd
  · rename_i heq
    simp only [Prod.mk.injEq] at heq
    rw [← heq.1, ← heq.2]

theorem parseLine_group (g t : Str) (c : Char) (r : Str) (hg : NameOk g) (ht : NameOk t)
    (hc : isNameChar c = false) :
    parseLine (g ++ '.' :: (t ++ c :: r)) = parseLine.parseRest (some g) t (c :: r) := by
  obtain ⟨hgne, hgall⟩ := hg
  obtain ⟨hne, hall⟩ := ht
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hgne
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
  unfold parseLine
  rw [spanP_split _ '.' _ hgall dot_not_name]
  simp only
  rw [spanP_split _ c r hall hc]

/-- §3.3 round trip: a well-formed content line is read back exactly. -/
theorem parseLine_encodeLine (l : ContentLine) (h : LineOk l) :
    parseLine (encodeLine l) = some l := by
  obtain ⟨hg, hn, hps, hv⟩ := h
  have hps' : ∀ p ∈ l.params, ParamOk p := hps
  obtain ⟨c, r, hcr, hc⟩ := encodeParams_head l.params l.value
  have hcn : isNameChar c = false := by rcases hc with h | h <;> subst h <;> decide
  have hcd : c ≠ '.' := by rcases hc with h | h <;> subst h <;> decide
  unfold encodeLine
  cases hgr : l.group with
  | none =>
    simp only [List.nil_append, List.append_assoc]
    rw [hcr, parseLine_nogroup _ _ _ hn hcn hcd, ← hcr, parseLine_rest _ _ l hps' hv]
    cases l; simp_all
  | some g =>
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hcr, parseLine_group _ _ _ _ (hg g hgr) hn hcn, ← hcr, parseLine_rest _ _ l hps' hv]
    cases l; simp_all

end Rfc6350
