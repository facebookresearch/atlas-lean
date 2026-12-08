/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5321Smtp.Bytes

/-!
# RFC 5321 mail data: end of data and transparency

* §2.3.8: lines end with `<CRLF>`; "Conforming implementations MUST NOT
  recognize or generate any other character or character sequence as a line
  terminator."
* §4.1.1.4: "The mail data are terminated by a line containing only a period,
  that is, the character sequence `<CRLF>.<CRLF>`, where the first `<CRLF>` is
  actually the terminator of the previous line", or of the DATA command itself
  when there is no mail data. "the sequence `<LF>.<LF>` ... MUST NOT be treated
  as equivalent to `<CRLF>.<CRLF>`".
* §4.5.2: the client doubles a leading period; the server deletes the first
  character of a line that starts with a period and has other characters.

The reader starts immediately after the `<CRLF>` of the DATA command, so it is
at the start of a line.
-/

namespace Smtp.Spec

open Smtp

/-- §4.5.2 server rule for a line that is not the end-of-data indication. -/
def unstuff (l : Bytes) : Bytes :=
  match l with
  | d :: b :: t => if d = DOT then b :: t else l
  | _ => l

/-- §4.5.2 client rule: a line starting with a period gets one more period. -/
def stuff (l : Bytes) : Bytes :=
  match l with
  | d :: t => if d = DOT then DOT :: d :: t else l
  | [] => []

/-- What a client sends after DATA for the text `lines`: each line dot-stuffed
and terminated by `<CRLF>`, then `.<CRLF>` (§4.1.1.4, §4.5.2). A conforming
client's lines contain neither CR nor LF (§2.3.8). -/
def encodeData (lines : List Bytes) : Bytes :=
  (lines.map fun l => stuff l ++ CRLF).flatten ++ [DOT, CR, LF]

/-- Received text lines and the bytes after the end-of-data indication;
`none` while the end-of-data indication has not been seen. -/
abbrev DataResult := Option (List Bytes × Bytes)

/-- The RFC 5321 DATA reader. `cur` is the current line so far, reversed.
A line ends only at `<CRLF>`; the line `.` ends the mail data; any other line
is unstuffed. -/
def rfcDataAux : Bytes → Bytes → DataResult
  | _, [] => none
  | cur, b :: t =>
    if b = LF ∧ cur.head? = some CR then
      if cur = [CR, DOT] then some ([], t)
      else (rfcDataAux [] t).map fun r => (unstuff cur.tail.reverse :: r.1, r.2)
    else rfcDataAux (b :: cur) t

/-- Read mail data from the start of a line. -/
def rfcData (s : Bytes) : DataResult := rfcDataAux [] s

/-- The octets after the end-of-data indication, if it occurs. The mail data
ends only at `<CRLF>.<CRLF>` (§4.1.1.4), so these octets start the next command. -/
def dataRest (r : DataResult) : Option Bytes := r.map (·.2)

/-- Message text as stored: every line followed by `<CRLF>`. RFC 1870 counts
the message size over these octets. -/
def joinLines (ls : List Bytes) : Bytes := (ls.map (· ++ CRLF)).flatten

theorem unstuff_stuff (l : Bytes) : unstuff (stuff l) = l := by
  cases l with
  | nil => rfl
  | cons d t =>
    by_cases h : d = DOT
    · subst h; simp [stuff, unstuff]
    · simp [stuff, h]
      cases t <;> simp [unstuff, h]

theorem stuff_ne_dot (l : Bytes) : stuff l ≠ [DOT] := by
  cases l with
  | nil => simp [stuff]
  | cons d t =>
    by_cases h : d = DOT
    · simp [stuff, h]
    · simp [stuff, h]

theorem lf_not_mem_stuff {l : Bytes} (h : LF ∉ l) : LF ∉ stuff l := by
  cases l with
  | nil => simp [stuff]
  | cons d t =>
    by_cases hd : d = DOT
    · subst hd; simp [stuff] at h ⊢; exact ⟨DOT_ne_LF.symm, h.2⟩
    · simpa [stuff, hd] using h

theorem rfcDataAux_push (cur rest : Bytes) :
    ∀ l : Bytes, LF ∉ l → rfcDataAux cur (l ++ rest) = rfcDataAux (l.reverse ++ cur) rest := by
  intro l
  induction l generalizing cur with
  | nil => intro; rfl
  | cons x l ih =>
    intro h
    have hx : x ≠ LF := fun e => h (e ▸ List.mem_cons_self)
    have hl : LF ∉ l := fun m => h (List.mem_cons_of_mem _ m)
    simp only [List.cons_append, rfcDataAux, hx, false_and, ite_false]
    rw [ih _ hl]; simp

theorem rfcData_line (l rest : Bytes) (h : LF ∉ l) :
    rfcData (stuff l ++ CRLF ++ rest) = (rfcData rest).map fun r => (l :: r.1, r.2) := by
  unfold rfcData
  rw [List.append_assoc, rfcDataAux_push [] _ (stuff l) (lf_not_mem_stuff h)]
  simp [CRLF, rfcDataAux, CR_ne_LF, unstuff_stuff, stuff_ne_dot]

/-- §4.5.2 round trip: the RFC reader receives exactly the text of any
LF-free lines (a superset of conforming text) and stops right after the
end-of-data indication. -/
theorem rfcData_encodeData (lines : List Bytes) (rest : Bytes) (h : ∀ l ∈ lines, LF ∉ l) :
    rfcData (encodeData lines ++ rest) = some (lines, rest) := by
  induction lines with
  | nil => simp [encodeData, rfcData, rfcDataAux, CR_ne_LF, DOT_ne_LF]
  | cons l ls ih =>
    have hl := h l List.mem_cons_self
    have hls : ∀ x ∈ ls, LF ∉ x := fun x m => h x (List.mem_cons_of_mem _ m)
    have : encodeData (l :: ls) ++ rest = stuff l ++ CRLF ++ (encodeData ls ++ rest) := by
      simp [encodeData, List.append_assoc]
    rw [this, rfcData_line _ _ hl, ih hls]; rfl

end Smtp.Spec
