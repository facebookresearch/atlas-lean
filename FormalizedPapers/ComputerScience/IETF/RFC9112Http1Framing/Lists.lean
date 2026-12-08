/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9112Http1Framing.Spec

/-!
# Lists of field values

Facts about RFC 9110 section 5.6.1 list splitting on values without commas, quotes or
whitespace: such field lines combine and split back into themselves (`members_plain`), every
spelling of `chunked` names the chunked coding (`chunked_coding`), and digit strings are plain
(`digits_plain`). `clStatus_digits` and `chunkedFinal_of` apply them to `Content-Length` and
`Transfer-Encoding`. `serializeFields_lines`: serializing valid field lines adds no line;
`serializeFields_isSome`: serialization succeeds exactly when every field line is valid.
-/

set_option autoImplicit false

namespace Rfc9112

/-- Reduce a statement about all octets to a kernel-decidable bounded one. -/
theorem forall_uint8 {P : UInt8 → Prop} (h : ∀ n, n < 256 → P (UInt8.ofNat n)) (b : UInt8) :
    P b := by
  have := h b.toNat b.toNat_lt
  simpa using this

/-- A letter of `chunked`. Membership is spelled with `decide` so that deciding it stays
within the audited axioms. -/
def inChunked (c : UInt8) : Bool := chunkedName.any (fun x => decide (x = c))

theorem chunked_letter (b : UInt8) (h : inChunked (foldAscii b) = true) :
    ¬ b = 0x2c ∧ isOWS b = false ∧ isFieldVchar b = true ∧ ¬ b = 0x3b ∧ ¬ b = 0x22 :=
  forall_uint8 (P := fun b => inChunked (foldAscii b) = true →
    ¬ b = 0x2c ∧ isOWS b = false ∧ isFieldVchar b = true ∧ ¬ b = 0x3b ∧ ¬ b = 0x22)
    (by decide +kernel) b h

theorem chunked_tchar (b : UInt8) (h : inChunked (foldAscii b) = true) : isTchar b = true :=
  forall_uint8 (P := fun b => inChunked (foldAscii b) = true → isTchar b = true)
    (by decide +kernel) b h

/-- A value without commas or whitespace is one list member that trimming leaves alone. -/
def Plain (v : Bytes) : Prop := v ≠ [] ∧ ∀ b ∈ v, ¬ b = 0x2c ∧ isOWS b = false ∧ ¬ b = 0x22

/-- Outside a quoted string, octets other than the separator and DQUOTE only extend the current
piece. -/
theorem splitOutside_go_plain (sep : UInt8) (v : Bytes) (hv : ∀ b ∈ v, ¬ b = sep ∧ ¬ b = 0x22) :
    ∀ (rest cur : Bytes) (acc : List Bytes),
      splitOutside.go sep (v ++ rest) .plain cur acc =
        splitOutside.go sep rest .plain (v.reverse ++ cur) acc := by
  induction v with
  | nil => intro rest cur acc; simp
  | cons b bs ih =>
    intro rest cur acc
    obtain ⟨hc, hq⟩ := hv b (by simp)
    rw [List.cons_append]
    simp only [splitOutside.go, hc, hq, decide_false, Bool.false_eq_true, ite_false]
    rw [ih (fun x hx => hv x (by simp [hx]))]
    simp

/-- A piece without the separator or quotes splits into itself. -/
theorem splitOutside_plain (sep : UInt8) (v : Bytes) (hv : ∀ b ∈ v, ¬ b = sep ∧ ¬ b = 0x22) :
    splitOutside sep v = [v] := by
  have := splitOutside_go_plain sep v hv [] [] []
  simp only [List.append_nil] at this
  simp only [splitOutside, this, splitOutside.go, List.reverse_reverse, List.reverse_cons,
    List.reverse_nil, List.nil_append]

/-- Lines without commas or quotes combine and split back into themselves. -/
theorem splitList_combine : ∀ (vals : List Bytes), vals ≠ [] →
    (∀ v ∈ vals, ∀ b ∈ v, ¬ b = 0x2c ∧ ¬ b = 0x22) →
    ∀ acc, splitOutside.go 0x2c (combine vals) .plain [] acc = acc.reverse ++ vals
  | [], h, _, _ => absurd rfl h
  | [v], _, hv, acc => by
    have := splitOutside_go_plain 0x2c v (hv v (by simp)) [] [] acc
    simp only [List.append_nil] at this
    simp only [combine]
    rw [this]
    simp [splitOutside.go]
  | v :: w :: ws, _, hv, acc => by
    simp only [combine]
    rw [splitOutside_go_plain 0x2c v (hv v (by simp)) (0x2c :: combine (w :: ws)) [] acc]
    simp only [splitOutside.go, decide_true, ite_true, List.append_nil, List.reverse_reverse]
    rw [splitList_combine (w :: ws) (by simp) (fun x hx => hv x (by simp [hx])) (v :: acc)]
    simp

theorem plain_members (v : Bytes) (h : Plain v) : splitList v = [v] ∧ trimOWS v = v := by
  refine ⟨?_, ?_⟩
  · exact splitOutside_plain 0x2c v (fun b hb => ⟨(h.2 b hb).1, (h.2 b hb).2.2⟩)
  have hd : ∀ l : Bytes, (∀ b ∈ l, isOWS b = false) → l.dropWhile isOWS = l := by
    intro l hl; cases l with
    | nil => rfl
    | cons x xs => simp [List.dropWhile, hl x (by simp)]
  unfold trimOWS
  rw [hd v (fun b hb => (h.2 b hb).2.1),
    hd v.reverse (fun b hb => (h.2 b (by simpa using hb)).2.1), List.reverse_reverse]

theorem trim_filter : ∀ (vals : List Bytes), (∀ v ∈ vals, Plain v) →
    (vals.map trimOWS).filter (fun m => !m.isEmpty) = vals
  | [], _ => rfl
  | v :: vs, h => by
    have ht := (plain_members v (h v (by simp))).2
    have hne : v ≠ [] := (h v (by simp)).1
    simp only [List.map_cons, ht, List.filter_cons]
    rw [trim_filter vs (fun w hw => h w (by simp [hw]))]
    simp [hne]

theorem members_plain (vals : List Bytes) (h : ∀ v ∈ vals, Plain v) : members vals = vals := by
  cases vals with
  | nil => rfl
  | cons v vs =>
    have hs := splitList_combine (v :: vs) (by simp)
      (fun x hx b hb => ⟨((h x hx).2 b hb).1, ((h x hx).2 b hb).2.2⟩) []
    simp only [List.reverse_nil, List.nil_append] at hs
    simp only [members, splitList, splitOutside, hs]
    exact trim_filter (v :: vs) h

theorem chunked_letters (v : Bytes) (h : eqFold v chunkedName = true) :
    v ≠ [] ∧ ∀ b ∈ v,
      ¬ b = 0x2c ∧ isOWS b = false ∧ isFieldVchar b = true ∧ ¬ b = 0x3b ∧ ¬ b = 0x22 := by
  have hc : chunkedName.map foldAscii = chunkedName := by decide
  simp only [eqFold, decide_eq_true_eq, hc] at h
  refine ⟨fun hv => by rw [hv] at h; simp [chunkedName] at h, fun b hb => chunked_letter b ?_⟩
  have hm : foldAscii b ∈ chunkedName := h ▸ List.mem_map_of_mem hb
  simp only [inChunked, List.any_eq_true, decide_eq_true_eq]
  exact ⟨_, hm, rfl⟩

theorem chunked_plain (v : Bytes) (h : eqFold v chunkedName = true) : Plain v :=
  ⟨(chunked_letters v h).1, fun b hb => ⟨((chunked_letters v h).2 b hb).1,
    ((chunked_letters v h).2 b hb).2.1, ((chunked_letters v h).2 b hb).2.2.2.2⟩⟩

theorem takeWhile_all (p : UInt8 → Bool) :
    ∀ (l : Bytes), (∀ b ∈ l, p b = true) → l.takeWhile p = l
  | [], _ => rfl
  | b :: bs, h => by
    simp [List.takeWhile, h b (by simp), takeWhile_all p bs (fun x hx => h x (by simp [hx]))]

/-- The value `chunked`, in any letter case, names the chunked coding. -/
theorem chunked_coding (v : Bytes) (h : eqFold v chunkedName = true) :
    isChunkedCoding v = true := by
  have htw : v.takeWhile (fun b => !decide (b = 0x3b)) = v :=
    takeWhile_all _ v (fun b hb => by simp [((chunked_letters v h).2 b hb).2.2.2.1])
  have hsplit : splitOutside 0x3b v = [v] := splitOutside_plain 0x3b v
    (fun b hb => ⟨((chunked_letters v h).2 b hb).2.2.2.1, ((chunked_letters v h).2 b hb).2.2.2.2⟩)
  have htrim := (plain_members v (chunked_plain v h)).2
  have hc : chunkedName.map foldAscii = chunkedName := by decide
  have hname : validName v = true := by
    have h' := h
    simp only [eqFold, decide_eq_true_eq, hc] at h'
    simp only [validName, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true]
    refine ⟨(chunked_letters v h).1, fun b hb => chunked_tchar b ?_⟩
    have hm : foldAscii b ∈ chunkedName := h' ▸ List.mem_map_of_mem hb
    simp only [inChunked, List.any_eq_true, decide_eq_true_eq]
    exact ⟨_, hm, rfl⟩
  simp only [isChunkedCoding, validCoding, hsplit, htrim, hname, List.all_nil, Bool.and_true,
    codingName, htw, h]

theorem digits_plain (v : Bytes) (h : isDigits v = true) : Plain v := by
  simp only [isDigits, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true] at h
  refine ⟨h.1, fun b hb => ?_⟩
  have hd := h.2 b hb
  exact forall_uint8 (P := fun b => isDigit b = true → ¬ b = 0x2c ∧ isOWS b = false ∧ ¬ b = 0x22)
    (by decide +kernel) b hd

theorem valuesOf_cons (f : Field) (fs : List Field) (name : Bytes) :
    valuesOf (f :: fs) name = (if eqFold f.name name then [f.value] else []) ++ valuesOf fs name := by
  simp only [valuesOf, List.filter_cons]; split <;> simp

theorem clStatus_digits (fs : List Field) (v : Bytes) (vs : List Bytes)
    (hv : valuesOf fs contentLengthName = v :: vs) (hdig : ∀ w ∈ v :: vs, isDigits w = true)
    (hall : ∀ w ∈ vs, w = v) :
    clStatus fs = .valid (decimal v) ∨ clStatus fs = .sameList (decimal v) := by
  unfold clStatus
  rw [hv]
  cases vs with
  | nil => left; simp [hdig v (by simp)]
  | cons w ws =>
    right
    simp only [clStatus.listStatus,
      members_plain _ (fun x hx => digits_plain x (hdig x hx)), List.all_cons]
    have hw : ∀ x ∈ w :: ws, x = v := hall
    have hc : ((v :: w :: ws).all isDigits &&
        (w :: ws).all (fun x => decide (decimal x = decimal v))) = true := by
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      exact ⟨hdig, fun x hx => by rw [hw x hx]⟩
    simp only [List.all_cons] at hc
    simp [hc]

theorem chunkedFinal_of (fs : List Field)
    (hte : ∀ v ∈ valuesOf fs transferEncodingName, eqFold v chunkedName = true)
    (ht : hasTE fs = true) :
    chunkedFinal fs = true ∧ (teCodings fs).any isChunkedCoding = true := by
  have hm : teCodings fs = valuesOf fs transferEncodingName :=
    members_plain _ (fun v hv => chunked_plain v (hte v hv))
  simp only [hasTE, Bool.not_eq_true', List.isEmpty_eq_false_iff] at ht
  have hall : (valuesOf fs transferEncodingName).all validCoding = true := by
    rw [List.all_eq_true]
    intro v hv
    have hc := chunked_coding v (hte v hv)
    simp only [isChunkedCoding, Bool.and_eq_true] at hc
    exact hc.1
  cases hl : (valuesOf fs transferEncodingName).getLast? with
  | none => simp_all
  | some w =>
    have hw := chunked_coding w (hte w (List.mem_of_getLast? hl))
    refine ⟨by simp only [chunkedFinal, hm, hl, hall, hw, Bool.and_self], ?_⟩
    rw [hm, List.any_eq_true]
    exact ⟨w, List.mem_of_getLast? hl, hw⟩

/-! ## Serialization -/

/-- No `tchar` is CR or LF. -/
theorem tchar_ne_crlf (b : UInt8) (h : isTchar b = true) : b ≠ CR ∧ b ≠ LF :=
  forall_uint8 (P := fun b => isTchar b = true → b ≠ CR ∧ b ≠ LF) (by decide +kernel) b h

/-- No octet allowed in a `field-value` is CR or LF. -/
theorem valueOctet_ne_crlf (b : UInt8) (h : (isFieldVchar b || isOWS b) = true) :
    b ≠ CR ∧ b ≠ LF :=
  forall_uint8 (P := fun b => (isFieldVchar b || isOWS b) = true → b ≠ CR ∧ b ≠ LF)
    (by decide +kernel) b h

/-- The text of a valid field line contains neither CR nor LF. -/
theorem fieldText_no_crlf (f : Field) (h : f.valid = true) :
    ∀ b ∈ fieldText f, b ≠ CR ∧ b ≠ LF := by
  have hn : ∀ b ∈ f.name, isTchar b = true := by
    simp only [Field.valid, validName, Bool.and_eq_true, List.all_eq_true] at h
    exact h.1.2
  have hv : ∀ b ∈ f.value, (isFieldVchar b || isOWS b) = true := by
    simp only [Field.valid, validValue, Bool.and_eq_true, List.all_eq_true] at h
    exact h.2.1.1
  intro b hb
  simp only [fieldText, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hb
  rcases hb with (hb | hb | hb) | hb
  · exact tchar_ne_crlf b (hn b hb)
  · rw [hb]; decide
  · rw [hb]; decide
  · exact valueOctet_ne_crlf b (hv b hb)

/-- Serialization adds no field line: the output for a field section is one CRLF-terminated line
per field line, whose text contains neither CR nor LF, then the empty line. -/
theorem serializeFields_lines (fs : List Field) (out : Bytes) (h : serializeFields fs = some out) :
    out = fs.flatMap (fun f => fieldText f ++ [CR, LF]) ++ [CR, LF] ∧
      ∀ f ∈ fs, ∀ b ∈ fieldText f, b ≠ CR ∧ b ≠ LF := by
  unfold serializeFields at h
  split at h
  · rename_i hall
    exact ⟨(Option.some.inj h).symm,
      fun f hf => fieldText_no_crlf f (List.all_eq_true.mp hall f hf)⟩
  · exact absurd h (by simp)

/-- A field section serializes exactly when every field line is valid. -/
theorem serializeFields_isSome (fs : List Field) :
    (serializeFields fs).isSome = fs.all Field.valid := by
  unfold serializeFields
  cases fs.all Field.valid <;> rfl

end Rfc9112
