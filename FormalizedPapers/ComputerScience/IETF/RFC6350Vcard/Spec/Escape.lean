/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC6350Vcard.Spec.Line

/-!
# Value escaping (RFC 6350 §3.4, §4)

`escapeText` is what a generator writes for a TEXT value: BACKSLASH, COMMA, SEMICOLON and
NEWLINE escaped (§3.4: COMMA and BACKSLASH MUST be, NEWLINE MUST be as `\n` or `\N`,
SEMICOLON MUST be in a compound field and MAY be elsewhere). `unescapeText` reads one back.
A raw character must be a §4 `TEXT-CHAR` (WSP, NON-ASCII, or visible ASCII other than COMMA
and BACKSLASH), so a raw COMMA or a control character makes the value invalid, and "in all
other cases, escaping MUST NOT be used", so any backslash sequence other than `\\`, `\,`,
`\;`, `\n` and `\N`, and a trailing backslash, make it invalid too (`none`).

`splitCompound` reads a compound value (N, ADR): `list-component` fields separated by ";" (§6.2.2,
§6.3.1), each §4 `list-component = component *("," component)`, with `component =
*COMPONENT-CHAR` as verified erratum 3377 corrects it (a raw COMMA or SEMICOLON is not a
`COMPONENT-CHAR`). Components are separated by unescaped
SEMICOLONs ("an escaped SEMICOLON character is never a field separator"), the values of a
component by unescaped COMMAs, and each value is then unescaped. `joinCompound` writes one.
A value with no list structure (ORG) reads as components of one value each.

Headlines: `unescapeText_escapeText` and `splitCompound_joinCompound`, for values whose
characters a TEXT value can carry (`isTextValueChar`).
-/

namespace Rfc6350

/-- §4 `TEXT-CHAR` without its escapes: WSP, NON-ASCII, `%x21-2B`, `%x2D-5B`, `%x5D-7E`, that is
every visible ASCII character except COMMA and BACKSLASH. -/
def isTextChar (c : Char) : Bool :=
  isWsp c || isNonAscii c || ('!' ≤ c && c ≤ '+') || ('-' ≤ c && c ≤ '[') || (']' ≤ c && c ≤ '~')

/-- A character a TEXT value can carry: a `TEXT-CHAR`, or BACKSLASH, COMMA or NEWLINE, which are
written escaped. -/
def isTextValueChar (c : Char) : Bool := isTextChar c || c = '\\' || c = ',' || c = '\n'

/-- §3.4: the escape of one character of a TEXT value (BACKSLASH, COMMA, SEMICOLON, NEWLINE). -/
def escapeChar (c : Char) : Str :=
  if c = '\\' then ['\\', '\\']
  else if c = ',' then ['\\', ',']
  else if c = ';' then ['\\', ';']
  else if c = '\n' then ['\\', 'n']
  else [c]

/-- §3.4: a TEXT value as a generator writes it, every character escaped by `escapeChar`. -/
def escapeText (s : Str) : Str := s.flatMap escapeChar

/-- The character an escape sequence `\c` stands for, if §3.4 defines one. -/
def unescapeChar (c : Char) : Option Char :=
  if c = '\\' then some '\\'
  else if c = ',' then some ','
  else if c = ';' then some ';'
  else if c = 'n' ∨ c = 'N' then some '\n'
  else none

/-- §3.4, §4: read a TEXT value back; `none` for a raw character that is not a `TEXT-CHAR`, an
escape §3.4 does not define, or a trailing backslash. -/
def unescapeText : Str → Option Str
  | [] => some []
  | c :: cs =>
    if c = '\\' then
      match cs with
      | [] => none
      | d :: ds =>
        match unescapeChar d, unescapeText ds with
        | some e, some r => some (e :: r)
        | _, _ => none
    else if isTextChar c then
      match unescapeText cs with
      | some r => some (c :: r)
      | none => none
    else none

theorem unescapeText_escapeChar (c : Char) (hc : isTextValueChar c = true) (rest : Str) :
    unescapeText (escapeChar c ++ rest) =
      match unescapeText rest with
      | some r => some (c :: r)
      | none => none := by
  unfold escapeChar
  by_cases h1 : c = '\\'
  · subst h1; simp [unescapeText, unescapeChar]; cases unescapeText rest <;> rfl
  by_cases h2 : c = ','
  · subst h2; simp [unescapeText, unescapeChar]; cases unescapeText rest <;> rfl
  by_cases h3 : c = ';'
  · subst h3; simp [unescapeText, unescapeChar]; cases unescapeText rest <;> rfl
  by_cases h4 : c = '\n'
  · subst h4; simp [unescapeText, unescapeChar]; cases unescapeText rest <;> rfl
  have ht : isTextChar c = true := by
    simpa [isTextValueChar, h1, h2, h4] using hc
  simp only [h1, h2, h3, h4, ite_false, List.singleton_append]
  conv => lhs; unfold unescapeText
  simp [h1, ht]

/-- §3.4 round trip for TEXT values. -/
theorem unescapeText_escapeText (s : Str) (h : ∀ c ∈ s, isTextValueChar c = true) :
    unescapeText (escapeText s) = some s := by
  induction s with
  | nil => rfl
  | cons c cs ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [escapeText, List.flatMap_cons] at ih' ⊢
    rw [unescapeText_escapeChar c (h c (List.mem_cons_self ..)), ih']

/-- Split at unescaped `sep` characters, keeping the escapes: the first piece and the later
ones. -/
def splitRawOn (sep : Char) : Str → Str × List Str
  | [] => ([], [])
  | c :: cs =>
    if c = '\\' then
      match cs with
      | [] => (['\\'], [])
      | d :: ds =>
        let r := splitRawOn sep ds
        ('\\' :: d :: r.1, r.2)
    else
      let r := splitRawOn sep cs
      if c = sep then ([], r.1 :: r.2) else (c :: r.1, r.2)

/-- The values of one §4 `list-component`: split at unescaped COMMAs, each value unescaped; `none`
when the component holds a raw SEMICOLON, which is not a `COMPONENT-CHAR` (erratum 3377). -/
def splitValues (comp : Str) : Option (List Str) :=
  if (splitRawOn ';' comp).2.isEmpty then
    let r := splitRawOn ',' comp
    (r.1 :: r.2).mapM unescapeText
  else none

/-- §3.4, §4: the components of a compound value, split at unescaped SEMICOLONs, each split
into its values at unescaped COMMAs, each value unescaped. -/
def splitCompound (s : Str) : Option (List (List Str)) :=
  let r := splitRawOn ';' s
  (r.1 :: r.2).mapM splitValues

/-- One `list-component` written from its values, each escaped, separated by COMMA. -/
def joinValues (vs : List Str) : Str := [','].intercalate (vs.map escapeText)

/-- §3.4: a compound value written from its components, separated by SEMICOLON. -/
def joinCompound (fs : List (List Str)) : Str := [';'].intercalate (fs.map joinValues)

theorem splitRawOn_cons {sep c : Char} (h1 : c ≠ '\\') (h2 : c ≠ sep) (rest : Str) :
    splitRawOn sep (c :: rest) = (c :: (splitRawOn sep rest).1, (splitRawOn sep rest).2) := by
  conv => lhs; unfold splitRawOn
  simp [h1, h2]

theorem splitRawOn_sep {sep : Char} (h : sep ≠ '\\') (rest : Str) :
    splitRawOn sep (sep :: rest) = ([], (splitRawOn sep rest).1 :: (splitRawOn sep rest).2) := by
  conv => lhs; unfold splitRawOn
  simp [h]

theorem splitRawOn_escapeChar {sep : Char} (hsep : sep = ';' ∨ sep = ',') (c : Char) (rest : Str) :
    splitRawOn sep (escapeChar c ++ rest) =
      (escapeChar c ++ (splitRawOn sep rest).1, (splitRawOn sep rest).2) := by
  unfold escapeChar
  by_cases h1 : c = '\\'
  · subst h1; simp [splitRawOn]
  by_cases h2 : c = ','
  · subst h2; simp [splitRawOn]
  by_cases h3 : c = ';'
  · subst h3; simp [splitRawOn]
  by_cases h4 : c = '\n'
  · subst h4; simp [splitRawOn]
  have hs : c ≠ sep := by rcases hsep with rfl | rfl <;> assumption
  simp only [h1, h2, h3, h4, ite_false, List.singleton_append]
  exact splitRawOn_cons h1 hs rest

theorem splitRawOn_escapeText {sep : Char} (hsep : sep = ';' ∨ sep = ',') (s rest : Str) :
    splitRawOn sep (escapeText s ++ rest) =
      (escapeText s ++ (splitRawOn sep rest).1, (splitRawOn sep rest).2) := by
  induction s with
  | nil => simp [escapeText]
  | cons c cs ih =>
    simp only [escapeText, List.flatMap_cons, List.append_assoc] at ih ⊢
    rw [splitRawOn_escapeChar hsep, ih]

theorem splitRawOn_join {sep : Char} (hsep : sep = ';' ∨ sep = ',') (f : Str) (fs : List Str) :
    splitRawOn sep ([sep].intercalate ((f :: fs).map escapeText)) =
      (escapeText f, fs.map escapeText) := by
  have hne : sep ≠ '\\' := by rcases hsep with rfl | rfl <;> decide
  induction fs generalizing f with
  | nil =>
    have := splitRawOn_escapeText hsep f []
    simpa [splitRawOn] using this
  | cons g gs ih =>
    have hj : [sep].intercalate ((f :: g :: gs).map escapeText) =
        escapeText f ++ sep :: [sep].intercalate ((g :: gs).map escapeText) := by
      simp [List.intercalate]
    rw [hj, splitRawOn_escapeText hsep, splitRawOn_sep hne, ih g]
    simp

/-- SEMICOLON splitting passes over a written `list-component`. -/
theorem splitRawOn_semi_joinValues (vs : List Str) (rest : Str) :
    splitRawOn ';' (joinValues vs ++ rest) =
      (joinValues vs ++ (splitRawOn ';' rest).1, (splitRawOn ';' rest).2) := by
  induction vs with
  | nil => simp [joinValues]
  | cons v vs ih =>
    match vs, ih with
    | [], _ =>
      have := splitRawOn_escapeText (Or.inl rfl) v rest
      simpa [joinValues] using this
    | w :: ws, ih =>
      have hj : joinValues (v :: w :: ws) = escapeText v ++ ',' :: joinValues (w :: ws) := by
        simp [joinValues, List.intercalate]
      rw [hj, List.append_assoc, splitRawOn_escapeText (Or.inl rfl), List.cons_append,
        splitRawOn_cons (by decide) (by decide), ih]
      simp

theorem splitRawOn_joinCompound (f : List Str) (fs : List (List Str)) :
    splitRawOn ';' (joinCompound (f :: fs)) = (joinValues f, fs.map joinValues) := by
  induction fs generalizing f with
  | nil =>
    have := splitRawOn_semi_joinValues f []
    simpa [joinCompound, splitRawOn] using this
  | cons g gs ih =>
    have hj : joinCompound (f :: g :: gs) = joinValues f ++ ';' :: joinCompound (g :: gs) := by
      simp [joinCompound, List.intercalate]
    rw [hj, splitRawOn_semi_joinValues, splitRawOn_sep (by decide), ih g]
    simp

theorem mapM_unescapeText_escapeText (vs : List Str)
    (h : ∀ v ∈ vs, ∀ c ∈ v, isTextValueChar c = true) :
    (vs.map escapeText).mapM unescapeText = some vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp [List.mapM_cons, unescapeText_escapeText v (h v (List.mem_cons_self ..)),
      ih (fun w hw => h w (List.mem_cons_of_mem _ hw))]

theorem splitValues_joinValues (vs : List Str) (hne : vs ≠ [])
    (h : ∀ v ∈ vs, ∀ c ∈ v, isTextValueChar c = true) :
    splitValues (joinValues vs) = some vs := by
  match vs, hne with
  | v :: vs, _ =>
    have hsemi : (splitRawOn ';' (joinValues (v :: vs))).2 = [] := by
      have := splitRawOn_semi_joinValues (v :: vs) []
      rw [List.append_nil] at this
      rw [this]
      simp [splitRawOn]
    unfold splitValues
    rw [hsemi]
    simp only [List.isEmpty_nil, ite_true]
    unfold joinValues
    rw [splitRawOn_join (Or.inr rfl)]
    have := mapM_unescapeText_escapeText (v :: vs) h
    simpa using this

/-- §3.4 round trip for compound values: components, each a nonempty list of values whose
characters a TEXT value can carry, written and split back into the same components and
values. -/
theorem splitCompound_joinCompound (fs : List (List Str)) (h : fs ≠ [])
    (hne : ∀ vs ∈ fs, vs ≠ []) (hc : ∀ vs ∈ fs, ∀ v ∈ vs, ∀ c ∈ v, isTextValueChar c = true) :
    splitCompound (joinCompound fs) = some fs := by
  match fs, h with
  | f :: fs, _ =>
    unfold splitCompound
    rw [splitRawOn_joinCompound]
    have key : ∀ gs : List (List Str), (∀ vs ∈ gs, vs ≠ []) →
        (∀ vs ∈ gs, ∀ v ∈ vs, ∀ c ∈ v, isTextValueChar c = true) →
        (gs.map joinValues).mapM splitValues = some gs := by
      intro gs
      induction gs with
      | nil => intros; rfl
      | cons g gs ih =>
        intro h1 h2
        simp [List.mapM_cons, splitValues_joinValues g (h1 g (List.mem_cons_self ..))
          (h2 g (List.mem_cons_self ..)),
          ih (fun w hw => h1 w (List.mem_cons_of_mem _ hw))
            (fun w hw => h2 w (List.mem_cons_of_mem _ hw))]
    have := key (f :: fs) hne hc
    simpa using this

end Rfc6350
