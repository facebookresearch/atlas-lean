/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5545ICalendar.Bytes

/-!
# RFC 5545 §3.1 content lines and §3.3.11 TEXT values

The iCalendar serialization layer: folding and unfolding of long lines, the
`contentline` grammar (name, parameters with quoted values, value), and the escapes
of a TEXT value.

Reading choices:

* `unfold` removes a CRLF only when one SPACE or HTAB follows it, which is the
  procedure of §3.1; a CRLF followed by anything else stays and therefore ends the
  content line.
* The grammar is §3.1's: `name` and `param-name` are `iana-token` or `x-name`,
  which share the character set ALPHA / DIGIT / "-"; a parameter value is
  `paramtext` (no CONTROL, DQUOTE, ";", ":", ",") or a `quoted-string` (no CONTROL
  or DQUOTE, so a colon, semicolon or comma may appear inside it).
* §3.1 makes names and parameter names case-insensitive; `parse` keeps the octets
  as written, and `nameEq` is the case-insensitive comparison callers owe.
* Only octets are modeled, so the §3.1 note about not folding inside a UTF-8
  sequence is a property of the folder's chunking, not of `unfoldLines`.
-/

namespace Rfc5545.Spec.Content

open Rfc5545

/-! ## Folding and unfolding (§3.1) -/

/-- Unfolding: every CRLF immediately followed by one SPACE or HTAB is removed,
together with that whitespace octet. -/
def unfoldLines : List UInt8 → List UInt8
  | [] => []
  | [b] => [b]
  | [a, b] => [a, b]
  | a :: b :: c :: rest =>
    if a == cr && b == lf && (c == sp || c == htab) then unfoldLines rest
    else a :: unfoldLines (b :: c :: rest)

/-- A non-CR octet passes through unfolding. -/
theorem unfoldLines_cons_of_ne {x : UInt8} (hx : x ≠ cr) :
    ∀ {l : List UInt8}, l ≠ [] → unfoldLines (x :: l) = x :: unfoldLines l := by
  intro l hl
  cases l with
  | nil => exact absurd rfl hl
  | cons y ys =>
    cases ys with
    | nil => rfl
    | cons z zs =>
      rw [unfoldLines, byteBeq_false hx, Bool.false_and, Bool.false_and]
      rfl

/-- A line with no CR is already unfolded. -/
theorem unfoldLines_of_no_cr : ∀ {l : List UInt8}, cr ∉ l → unfoldLines l = l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro hx
    have hne : x ≠ cr := fun e => hx (e ▸ List.mem_cons_self)
    have hxs : cr ∉ xs := fun m => hx (List.mem_cons_of_mem _ m)
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [unfoldLines_cons_of_ne hne (List.cons_ne_nil y ys), ih hxs]

/-- The folding sequence CRLF SPACE disappears. -/
theorem unfoldLines_crlfsp (r : List UInt8) :
    unfoldLines (cr :: lf :: sp :: r) = unfoldLines r := by
  rw [unfoldLines, ite_eq_left (by decide)]

/-- So does CRLF HTAB, the other whitespace §3.1 allows after a fold. -/
theorem unfoldLines_crlfhtab (r : List UInt8) :
    unfoldLines (cr :: lf :: htab :: r) = unfoldLines r := by
  rw [unfoldLines, ite_eq_left (by decide)]

/-- Physical lines joined the way §3.1 folds them: CRLF and one SPACE between
consecutive chunks. -/
def joinChunks : List (List UInt8) → List UInt8
  | [] => []
  | [c] => c
  | c :: cs => c ++ cr :: lf :: sp :: joinChunks cs

/-- Unfolding looks through a leading chunk that carries no CR. -/
theorem unfoldLines_append (rest : List UInt8) : ∀ {c : List UInt8}, cr ∉ c →
    unfoldLines (c ++ cr :: lf :: sp :: rest) = c ++ unfoldLines rest := by
  intro c
  induction c with
  | nil =>
    intro _
    show unfoldLines (cr :: lf :: sp :: rest) = [] ++ unfoldLines rest
    rw [unfoldLines_crlfsp, List.nil_append]
  | cons x xs ih =>
    intro hx
    have hne : x ≠ cr := fun e => hx (e ▸ List.mem_cons_self)
    have hxs : cr ∉ xs := fun m => hx (List.mem_cons_of_mem _ m)
    have hnil : xs ++ cr :: lf :: sp :: rest ≠ [] := by
      intro h
      exact absurd (List.append_eq_nil_iff.mp h).2 (List.cons_ne_nil cr _)
    show unfoldLines (x :: (xs ++ cr :: lf :: sp :: rest)) = _
    rw [unfoldLines_cons_of_ne hne hnil, ih hxs, List.cons_append]

/-- Unfolding the join of CR-free chunks concatenates them: §3.1 folding is undone
exactly. -/
theorem unfoldLines_joinChunks : ∀ (cs : List (List UInt8)), (∀ c ∈ cs, cr ∉ c) →
    unfoldLines (joinChunks cs) = cs.flatten := by
  intro cs
  induction cs with
  | nil => intro _; rfl
  | cons c ds ih =>
    intro h
    have hc : cr ∉ c := h c List.mem_cons_self
    have hds : ∀ x ∈ ds, cr ∉ x := fun x m => h x (List.mem_cons_of_mem _ m)
    cases ds with
    | nil =>
      show unfoldLines c = _
      rw [unfoldLines_of_no_cr hc, List.flatten_cons, List.flatten_nil, List.append_nil]
    | cons d ds' =>
      show unfoldLines (c ++ cr :: lf :: sp :: joinChunks (d :: ds')) = _
      rw [unfoldLines_append _ hc, ih hds]
      rfl

/-- Split a line into chunks: the first of at most `first` octets, each
continuation of at most `cont` octets (the continuation SPACE takes the other
octet of the 75). The widths must be positive and the fuel must cover the whole line
(the input length
always suffices); with zero fuel or a zero width the remainder is returned whole. -/
def foldChunks : Nat → Nat → Nat → List UInt8 → List (List UInt8)
  | _, _, _, [] => []
  | 0, _, _, l => [l]
  | fuel + 1, first, cont, l =>
    if l.length ≤ first || first = 0 then [l]
    else l.take first :: foldChunks fuel cont cont (l.drop first)

/-- Folding keeps the octets and their order. -/
theorem flatten_foldChunks : ∀ (fuel first cont : Nat) (l : List UInt8),
    (foldChunks fuel first cont l).flatten = l := by
  intro fuel
  induction fuel with
  | zero =>
    intro first cont l; cases l <;> simp [foldChunks]
  | succ fuel ih =>
    intro first cont l
    cases l with
    | nil => simp [foldChunks]
    | cons x xs =>
      simp only [foldChunks]
      split
      · simp
      · simp only [List.flatten_cons, ih cont cont ((x :: xs).drop first), List.take_append_drop]

/-- Every octet of a chunk comes from the folded line. -/
theorem mem_foldChunks_sublist : ∀ (fuel first cont : Nat) (l c : List UInt8),
    c ∈ foldChunks fuel first cont l → ∀ b ∈ c, b ∈ l := by
  intro fuel
  induction fuel with
  | zero =>
    intro first cont l c hc b hb
    cases l with
    | nil => simp [foldChunks] at hc
    | cons x xs => simp only [foldChunks, List.mem_singleton] at hc; exact hc ▸ hb
  | succ fuel ih =>
    intro first cont l c hc b hb
    cases l with
    | nil => simp [foldChunks] at hc
    | cons x xs =>
      simp only [foldChunks] at hc
      split at hc
      · simp only [List.mem_singleton] at hc
        exact hc ▸ hb
      · simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact List.mem_of_mem_take hb
        · exact List.mem_of_mem_drop (ih cont cont ((x :: xs).drop first) c hc b hb)

/-- §3.1 folding: at most 75 octets on the first physical line, and at most 74 plus
the continuation SPACE after it. -/
def fold (l : List UInt8) : List UInt8 := joinChunks (foldChunks l.length 75 74 l)

/-- Unfolding a folded line returns it, provided the line carries no CR of its own
(a content line may not: CONTROL characters are excluded from every value). -/
theorem unfoldLines_fold {l : List UInt8} (hl : cr ∉ l) : unfoldLines (fold l) = l := by
  unfold fold
  rw [unfoldLines_joinChunks _
    (fun c hc m => hl (mem_foldChunks_sublist l.length 75 74 l c hc _ m))]
  exact flatten_foldChunks l.length 75 74 l

/-! ## The content-line grammar (§3.1) -/

/-- ALPHA. -/
def isAlpha (c : UInt8) : Bool := (0x41 ≤ c && c ≤ 0x5a) || (0x61 ≤ c && c ≤ 0x7a)

/-- A character of `iana-token` / `x-name`: ALPHA, DIGIT or "-". -/
def isNameChar (c : UInt8) : Bool := isAlpha c || isDigit c || c == 0x2d

/-- SAFE-CHAR: any character except CONTROL, DQUOTE, ";", ":", ",". -/
def isSafeChar (c : UInt8) : Bool :=
  isWsp c || c == 0x21 || (0x23 ≤ c && c ≤ 0x2b) || (0x2d ≤ c && c ≤ 0x39) ||
    (0x3c ≤ c && c ≤ 0x7e) || 0x80 ≤ c

/-- QSAFE-CHAR: any character except CONTROL and DQUOTE. -/
def isQSafeChar (c : UInt8) : Bool :=
  isWsp c || c == 0x21 || (0x23 ≤ c && c ≤ 0x7e) || 0x80 ≤ c

/-- VALUE-CHAR: any textual character. -/
def isValueChar (c : UInt8) : Bool := isWsp c || (0x21 ≤ c && c ≤ 0x7e) || 0x80 ≤ c

/-- One `param`: a name and its non-empty list of values. -/
structure Param where
  /-- `param-name`. -/
  name : List UInt8
  /-- `param-value`s with any quoting removed. -/
  values : List (List UInt8)
deriving DecidableEq, Repr

/-- One `contentline`. -/
structure ContentLine where
  /-- Property name. -/
  name : List UInt8
  /-- Parameters in the order written. -/
  params : List Param
  /-- The value, as octets after the colon. -/
  value : List UInt8
deriving DecidableEq, Repr

/-- §3.1: property and parameter names are case-insensitive. -/
abbrev nameEq (a b : List UInt8) : Bool := eqCi a b

/-- `1*(ALPHA / DIGIT / "-")` at the head of the input. -/
def takeName (s : List UInt8) : Option (List UInt8 × List UInt8) :=
  let n := s.takeWhile isNameChar
  if n.isEmpty then none else some (n, s.drop n.length)

/-- One `param-value`: a quoted string (quotes removed) or a run of SAFE-CHARs. -/
def parseParamValue (s : List UInt8) : Option (List UInt8 × List UInt8) :=
  match s with
  | 0x22 :: rest =>
    let v := rest.takeWhile isQSafeChar
    match rest.drop v.length with
    | 0x22 :: rest' => some (v, rest')
    | _ => none
  | _ =>
    let v := s.takeWhile isSafeChar
    some (v, s.drop v.length)

/-- A comma-separated `param-value` list. -/
def parseParamValues : Nat → List UInt8 → Option (List (List UInt8) × List UInt8)
  | 0, _ => none
  | fuel + 1, s =>
    match parseParamValue s with
    | none => none
    | some (v, rest) =>
      match rest with
      | 0x2c :: rest' =>
        match parseParamValues fuel rest' with
        | none => none
        | some (vs, rest'') => some (v :: vs, rest'')
      | _ => some ([v], rest)

/-- The `*(";" param)` tail, then the colon and the value. -/
def parseParamsAndValue : Nat → List UInt8 → Option (List Param × List UInt8)
  | 0, _ => none
  | fuel + 1, s =>
    match s with
    | 0x3a :: value => if value.all isValueChar then some ([], value) else none
    | 0x3b :: rest =>
      match takeName rest with
      | none => none
      | some (pname, rest') =>
        match rest' with
        | 0x3d :: rest'' =>
          match parseParamValues (fuel + 1) rest'' with
          | none => none
          | some (vs, rest₃) =>
            match parseParamsAndValue fuel rest₃ with
            | none => none
            | some (ps, value) => some ({ name := pname, values := vs } :: ps, value)
        | _ => none
    | _ => none

/-- Parse one unfolded content line per the §3.1 ABNF. -/
def parse (s : List UInt8) : Option ContentLine :=
  match takeName s with
  | none => none
  | some (n, rest) =>
    match parseParamsAndValue (s.length + 1) rest with
    | none => none
    | some (ps, value) => some { name := n, params := ps, value := value }

/-- A parameter value needs quoting exactly when it is not a run of SAFE-CHARs. -/
def quoteIfNeeded (v : List UInt8) : List UInt8 :=
  if v.all isSafeChar then v else (0x22 :: v) ++ [0x22]

/-- Serialize a content line in the §3.1 grammar, quoting the parameter values that
need it. -/
def serialize (cl : ContentLine) : List UInt8 :=
  cl.name ++
    (cl.params.map (fun p =>
      semi :: (p.name ++ eq :: List.intercalate [comma] (p.values.map quoteIfNeeded)))).flatten ++
    colon :: cl.value

/-- A content line is canonical when every part is in its ABNF character class: the
names non-empty name characters, each parameter value either SAFE-CHARs or
QSAFE-CHARs, every parameter having at least one value, and the value VALUE-CHARs.
Stated for the record beside `parse_serialize_no_params`, which carries the
round trip itself; no theorem here takes it as a hypothesis. -/
def canonical (cl : ContentLine) : Prop :=
  cl.name ≠ [] ∧ cl.name.all isNameChar ∧ cl.value.all isValueChar ∧
    ∀ p ∈ cl.params, p.name ≠ [] ∧ p.name.all isNameChar ∧ p.values ≠ [] ∧
      ∀ v ∈ p.values, v.all isQSafeChar



/-! ## Round trip of the grammar -/

/-- `takeWhile` stops exactly at the boundary when the prefix satisfies the
predicate and the next octet does not. -/
theorem takeWhile_append_boundary {p : UInt8 → Bool} :
    ∀ {a : List UInt8} (b : List UInt8), a.all p → (∀ x, b.head? = some x → ¬ p x) →
      (a ++ b).takeWhile p = a := by
  intro a
  induction a with
  | nil =>
    intro b _ hb
    cases b with
    | nil => rfl
    | cons y ys =>
      rw [List.nil_append, List.takeWhile_cons]
      rw [ite_eq_right (by intro hp; exact absurd hp (hb y rfl))]
  | cons x xs ih =>
    intro b ha hb
    simp only [List.all_cons, Bool.and_eq_true] at ha
    simp only [List.cons_append, List.takeWhile, ha.1, ih b ha.2 hb]

/-- A content line with no parameters, a nonempty name of name characters, and a value of
value characters round-trips through `serialize` and `parse`. -/
theorem parse_serialize_no_params {cl : ContentLine} (hp : cl.params = [])
    (hn : cl.name ≠ []) (hnc : cl.name.all isNameChar)
    (hv : cl.value.all isValueChar) : parse (serialize cl) = some cl := by
  have hcolon : ∀ x, (colon :: cl.value).head? = some x → ¬ isNameChar x := by
    intro x hx
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    decide
  have hser : serialize cl = cl.name ++ colon :: cl.value := by
    simp [serialize, hp]
  simp only [parse, hser, takeName, takeWhile_append_boundary _ hnc hcolon]
  have hne : ¬ (cl.name.isEmpty = true) := by
    cases h : cl.name with
    | nil => exact absurd h hn
    | cons _ _ => simp
  simp only [hne, Bool.false_eq_true, ↓reduceIte, List.drop_left]
  cases hfuel : (cl.name ++ colon :: cl.value).length + 1 with
  | zero => simp at hfuel
  | succ f =>
    simp only [parseParamsAndValue, hv, ↓reduceIte]
    cases cl with
    | mk name params value => simp_all

/-! ## TEXT values (§3.3.11) -/

/-- §3.3.11 `TSAFE-CHAR = WSP / %x21 / %x23-2B / %x2D-39 / %x3C-5B / %x5D-7E / NON-US-ASCII`:
WSP (SPACE and HTAB) is included. TSAFE-CHAR is any character except CONTROLs, DQUOTE, ";", ":", "\\" and ",".
A TEXT value may also carry a literal ":" and DQUOTE (§3.3.11's `text`
production lists them beside TSAFE-CHAR). -/
def isTextChar (c : UInt8) : Bool :=
  (isSafeChar c && c != backslash) || c == colon || c == dquote

/-- Decode a TEXT value: `\\`, `\;`, `\,` and `\n` / `\N` are the only escapes the
value type defines, so any other backslash sequence is not a TEXT value, and an
unescaped `;`, `,` or CONTROL is not one either. -/
def decodeText : List UInt8 → Option (List UInt8)
  | [] => some []
  | c :: rest =>
    if c == backslash then
      match rest with
      | [] => none
      | e :: rest' =>
        if e == backslash then (decodeText rest').map (backslash :: ·)
        else if e == semi then (decodeText rest').map (semi :: ·)
        else if e == comma then (decodeText rest').map (comma :: ·)
        else if e == 0x6e || e == 0x4e then (decodeText rest').map (lf :: ·)
        else none
    else if isTextChar c then (decodeText rest).map (c :: ·)
    else none

/-- An octet other than a backslash is carried through TEXT decoding. -/
theorem decodeText_cons_of_ne {c : UInt8} (h : c ≠ backslash) (ht : isTextChar c = true)
    (rest : List UInt8) : decodeText (c :: rest) = (decodeText rest).map (c :: ·) := by
  have hb : (c == backslash) = false := by simp [h]
  rw [decodeText.eq_def]
  simp only [hb, ht, Bool.false_eq_true, ↓reduceIte]

/-- Encode a TEXT value, escaping the four characters §3.3.11 requires. -/
def encodeText : List UInt8 → List UInt8
  | [] => []
  | c :: rest =>
    if c == backslash then backslash :: backslash :: encodeText rest
    else if c == semi then backslash :: semi :: encodeText rest
    else if c == comma then backslash :: comma :: encodeText rest
    else if c == lf then backslash :: 0x6e :: encodeText rest
    else c :: encodeText rest

/-- Every encoded TEXT value whose unescaped octets are TSAFE-CHARs (plus the
literal colon and DQUOTE the production allows) decodes back to itself. -/
theorem decodeText_encodeText : ∀ v : List UInt8,
    (v.all (fun c => isTextChar c || c == backslash || c == semi || c == comma ||
      c == lf)) = true → decodeText (encodeText v) = some v := by
  intro v
  induction v with
  | nil => intro _; rfl
  | cons c rest ih =>
    intro hall
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨hc, hrest⟩ := hall
    by_cases h1 : c = backslash
    · subst h1
      show decodeText (backslash :: backslash :: encodeText rest) = _
      simp +decide [decodeText, ih hrest]
    by_cases h2 : c = semi
    · subst h2
      show decodeText (backslash :: semi :: encodeText rest) = _
      simp +decide [decodeText, ih hrest]
    by_cases h3 : c = comma
    · subst h3
      show decodeText (backslash :: comma :: encodeText rest) = _
      simp +decide [decodeText, ih hrest]
    by_cases h4 : c = lf
    · subst h4
      show decodeText (backslash :: 0x6e :: encodeText rest) = _
      simp +decide [decodeText, ih hrest]
    · have hb : ¬ (c == backslash) = true := by simp [h1]
      have hs : ¬ (c == semi) = true := by simp [h2]
      have hcm : ¬ (c == comma) = true := by simp [h3]
      have hl : ¬ (c == lf) = true := by simp [h4]
      have htext : isTextChar c = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, h1, h2, h3, h4, or_false] at hc
        exact hc
      simp only [encodeText, hb, hs, hcm, hl, Bool.false_eq_true, ↓reduceIte]
      rw [decodeText_cons_of_ne h1 htext, ih hrest]
      simp

end Rfc5545.Spec.Content
