/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8259Json.Folly.Parse
import FormalizedPapers.ComputerScience.IETF.RFC8259Json.Spec.Facts
import FormalizedPapers.ComputerScience.IETF.RFC8259Json.Spec.Serialize

/-!
# Relation: folly `parseJson` against RFC 8259

`parseJson_complete`: folly accepts every RFC 8259 text within its limits
(`fits`) and reads it as `toFolly` of the specification's value: numbers by
`follyNum`, repeated names emplaced (last value). A `dynamic` object is an
F14 map with no specified order; the model's association lists keep
insertion order, so only an object's name-to-value content is folly's.
-/

open Rfc8259Json

namespace Rfc8259Json.FollyParseRelation


theorem takeWhile_append_of_all {p : Char → Bool} (ds rest : List Char) (h : ds.all p = true) :
    (ds ++ rest).takeWhile p = ds ++ rest.takeWhile p := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [h.1, ih h.2]

theorem dropWhile_append_of_all {p : Char → Bool} (ds rest : List Char) (h : ds.all p = true) :
    (ds ++ rest).dropWhile p = rest.dropWhile p := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [h.1, ih h.2]

theorem takeWhile_all {p : Char → Bool} (l : List Char) : (l.takeWhile p).all p = true := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases ha : p a <;> simp [ha, ih]

theorem dropWhile_head {p : Char → Bool} (l : List Char) (c : Char)
    (h : (l.dropWhile p).head? = some c) : p c = false := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : p a
    · simp [ha] at h; exact ih h
    · simp [ha] at h; subst h; simpa using ha

theorem takeWhile_dropWhile_of_head {p : Char → Bool} (l : List Char) (h : ∀ c, l.head? = some c → p c = false) :
    l.takeWhile p = [] ∧ l.dropWhile p = l := by
  cases l with
  | nil => simp
  | cons a l => have := h a rfl; simp [this]

/-- The facts the specification's number reader establishes about a token and
the text after it. -/
structure NumFacts (s r : List Char) (num : Num) : Prop where
  text : s = Spec.serNum num ++ r
  intNe : num.int ≠ []
  intDigits : num.int.all Spec.isDigit = true
  fracDigits : num.frac.all Spec.isDigit = true
  expDigits : ∀ e, num.exp = some e → e.digits ≠ [] ∧ e.digits.all Spec.isDigit = true
  noFracNoExp : num.frac = [] → num.exp = none → ∀ c, r.head? = some c → c ≠ '.' ∧ c ≠ 'e' ∧ c ≠ 'E'
  noExp : num.exp = none → ∀ c, r.head? = some c → c ≠ 'e' ∧ c ≠ 'E'

theorem scanInt_facts (s₁ i s₂ : List Char) (h : Spec.scanInt s₁ = some (i, s₂)) :
    s₁ = i ++ s₂ ∧ i ≠ [] ∧ i.all Spec.isDigit = true ∧
      (i ≠ ['0'] → ∀ c, s₂.head? = some c → Spec.isDigit c = false) := by
  unfold Spec.scanInt at h
  cases s₁ with
  | nil => simp at h
  | cons c t =>
    by_cases h0 : c = '0'
    · subst h0; simp at h; obtain ⟨rfl, rfl⟩ := h; simp [Spec.isDigit]
    · simp only [h0, ite_false] at h
      split at h
      · rename_i hd
        simp at h; obtain ⟨rfl, rfl⟩ := h
        refine ⟨by simp [List.takeWhile_append_dropWhile], by simp, by simp [hd], ?_⟩
        intro _ c' hc'; exact dropWhile_head _ _ hc'
      · simp at h

theorem scanFrac_facts (s₂ f s₃ : List Char) (h : Spec.scanFrac s₂ = some (f, s₃)) :
    (f = [] ∧ s₃ = s₂ ∧ s₂.head? ≠ some '.') ∨
    (f ≠ [] ∧ s₂ = '.' :: (f ++ s₃) ∧ f.all Spec.isDigit = true ∧ ∀ c, s₃.head? = some c → Spec.isDigit c = false) := by
  unfold Spec.scanFrac at h
  cases s₂ with
  | nil => simp at h; obtain ⟨rfl, rfl⟩ := h; simp
  | cons c t =>
    by_cases hp : c = '.'
    · subst hp
      simp only [ite_true] at h
      split at h
      · simp at h
      · rename_i hne
        simp at h; obtain ⟨rfl, rfl⟩ := h
        right
        refine ⟨by simpa using hne, by simp [List.takeWhile_append_dropWhile], takeWhile_all _, ?_⟩
        intro c' hc'; exact dropWhile_head _ _ hc'
    · simp [hp] at h; obtain ⟨rfl, rfl⟩ := h; simp [hp]

/-- The text of an exponent part. -/
def expText (e : Exp) : List Char :=
  (if e.upper then 'E' else 'e') ::
    ((match e.sign with | none => [] | some true => ['-'] | some false => ['+']) ++ e.digits)

theorem scanExp_facts (s₃ s₄ : List Char) (e : Option Exp) (h : Spec.scanExp s₃ = some (e, s₄)) :
    (e = none ∧ s₄ = s₃ ∧ ∀ c, s₃.head? = some c → c ≠ 'e' ∧ c ≠ 'E') ∨
    (∃ x, e = some x ∧ s₃ = expText x ++ s₄ ∧ x.digits ≠ [] ∧ x.digits.all Spec.isDigit = true ∧
      ∀ c, s₄.head? = some c → Spec.isDigit c = false) := by
  unfold Spec.scanExp at h
  cases s₃ with
  | nil => simp at h; obtain ⟨rfl, rfl⟩ := h; simp
  | cons c t =>
    by_cases hc : c = 'e' ∨ c = 'E'
    · simp only [hc, ite_true] at h
      split at h
      · simp at h
      · rename_i hne
        simp at h; obtain ⟨rfl, rfl⟩ := h
        right
        refine ⟨_, rfl, ?_, by simpa using hne, takeWhile_all _, fun c' hc' => dropWhile_head _ _ hc'⟩
        unfold expText Spec.scanSign
        rcases hc with rfl | rfl
        all_goals
          cases t with
          | nil => simp
          | cons x t' =>
            by_cases hm : x = '-'
            · subst hm; simp [List.takeWhile_append_dropWhile]
            · by_cases hpl : x = '+'
              · subst hpl; simp [List.takeWhile_append_dropWhile]
              · simp [hm, hpl, List.takeWhile_append_dropWhile]
    · simp [hc] at h; obtain ⟨rfl, rfl⟩ := h
      left; refine ⟨rfl, rfl, ?_⟩
      intro c' hc'; simp at hc'; subst hc'; simpa [not_or] using hc

theorem numFacts (s r : List Char) (num : Num) (h : Spec.scanNumber s = some (num, r)) : NumFacts s r num := by
  have hminus : s = (if (Spec.scanMinus s).1 then ['-'] else []) ++ (Spec.scanMinus s).2 := by
    unfold Spec.scanMinus
    cases s with
    | nil => rfl
    | cons c t => by_cases hc : c = '-' <;> simp [hc]
  unfold Spec.scanNumber at h
  generalize hm : Spec.scanMinus s = m at h hminus
  obtain ⟨neg, s₁⟩ := m
  simp only at h hminus
  subst hminus
  cases hi : Spec.scanInt s₁ with
  | none => simp [hi] at h
  | some p =>
    obtain ⟨i, s₂⟩ := p
    simp only [hi] at h
    cases hf : Spec.scanFrac s₂ with
    | none => simp [hf] at h
    | some q =>
      obtain ⟨f, s₃⟩ := q
      simp only [hf] at h
      cases he : Spec.scanExp s₃ with
      | none => simp [he] at h
      | some q' =>
        obtain ⟨e, s₄⟩ := q'
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hs₁, hine, hidig, _⟩ := scanInt_facts _ _ _ hi
        subst hs₁
        rcases scanFrac_facts _ _ _ hf with ⟨rfl, rfl, hnd⟩ | ⟨hfne, hs₂, hfdig, _⟩
        · rcases scanExp_facts _ _ _ he with ⟨rfl, rfl, hne⟩ | ⟨x, rfl, hs₃, hxne, hxdig, _⟩
          · refine ⟨?_, hine, hidig, rfl, by simp, ?_, ?_⟩
            · simp [Spec.serNum]
            · intro _ _ c hc
              refine ⟨?_, (hne c hc).1, (hne c hc).2⟩
              intro hc'; subst hc'; exact hnd hc
            · intro _ c hc; exact hne c hc
          · refine ⟨?_, hine, hidig, rfl, ?_, by simp, by simp⟩
            · rw [hs₃]; simp [Spec.serNum, expText]; cases hsg : x.sign <;> rfl
            · intro e' he'; simp at he'; subst he'; exact ⟨hxne, hxdig⟩
        · subst hs₂
          rcases scanExp_facts _ _ _ he with ⟨rfl, rfl, hne⟩ | ⟨x, rfl, hs₃, hxne, hxdig, _⟩
          · refine ⟨?_, hine, hidig, hfdig, by simp, by simp [hfne], ?_⟩
            · simp [Spec.serNum, hfne]
            · intro _ c hc; exact hne c hc
          · refine ⟨?_, hine, hidig, hfdig, ?_, by simp [hfne], by simp⟩
            · rw [hs₃]; simp [Spec.serNum, hfne, expText]; cases hsg : x.sign <;> rfl
            · intro e' he'; simp at he'; subst he'; exact ⟨hxne, hxdig⟩


/-- folly's value of a number token. -/
def follyNum (num : Num) : Folly.FNum :=
  if num.isInteger then .int num.intValue else .double (Spec.serNum num)

theorem isDigit_minus : Spec.isDigit '-' = false := by decide
theorem isDigit_dot : Spec.isDigit '.' = false := by decide

theorem expText_head (x : Exp) : ∃ c t, expText x = c :: t ∧ (c = 'e' ∨ c = 'E') := by
  unfold expText; cases x.upper <;> simp

theorem expText_noDigit (x : Exp) : ∀ c, (expText x).head? = some c → Spec.isDigit c = false := by
  intro c hc; unfold expText at hc; cases hu : x.upper <;> simp [hu] at hc <;> subst hc <;> decide

theorem expText_append_noDigit (x : Exp) (r : List Char) :
    ∀ c, (expText x ++ r).head? = some c → Spec.isDigit c = false := by
  intro c hc
  unfold expText at hc
  cases hu : x.upper <;> simp [hu] at hc <;> subst hc <;> decide

theorem head_append_ne {l rest : List Char} (hl : l ≠ []) : (l ++ rest).head? = l.head? := by
  cases l with
  | nil => exact absurd rfl hl
  | cons _ _ => rfl

theorem skipSignAndDigits_eq (neg : Bool) (i rest : List Char) (hine : i ≠ []) (hidig : i.all Spec.isDigit = true)
    (hrest : ∀ c, rest.head? = some c → Spec.isDigit c = false) :
    Folly.skipSignAndDigits ((if neg then ['-'] else []) ++ (i ++ rest)) =
      ((if neg then ['-'] else []) ++ i, rest) := by
  cases i with
  | nil => exact absurd rfl hine
  | cons d i' =>
    simp only [List.all_cons, Bool.and_eq_true] at hidig
    have hdr := takeWhile_dropWhile_of_head rest hrest
    cases neg
    · simp [Folly.skipSignAndDigits, hidig.1, takeWhile_append_of_all _ _ hidig.2,
        dropWhile_append_of_all _ _ hidig.2, hdr.1, hdr.2]
    · simp [Folly.skipSignAndDigits, hidig.1,
        takeWhile_append_of_all _ _ hidig.2, dropWhile_append_of_all _ _ hidig.2, hdr.1, hdr.2]

theorem expParse (x : Exp) (r : List Char) (hxne : x.digits ≠ []) (hxdig : x.digits.all Spec.isDigit = true)
    (hr : ∀ c, r.head? = some c → Spec.isDigit c = false) :
    (match expText x ++ r with
      | c :: r' =>
        if c = 'e' ∨ c = 'E' then
          (c :: (if r'.head? = some '+' ∨ r'.head? = some '-' then r'.take 1 else []) ++
              (r'.drop (if r'.head? = some '+' ∨ r'.head? = some '-' then r'.take 1 else []).length).takeWhile
                Spec.isDigit,
            (r'.drop (if r'.head? = some '+' ∨ r'.head? = some '-' then r'.take 1 else []).length).dropWhile
              Spec.isDigit)
        else ([], expText x ++ r)
      | [] => ([], [])) = (expText x, r) := by
  obtain ⟨u, sg, ds⟩ := x
  simp only at hxne hxdig
  have hdr := takeWhile_dropWhile_of_head r hr
  have hds : ∀ c, ds.head? = some c → c ≠ '+' ∧ c ≠ '-' := by
    intro c hc
    cases ds with
    | nil => simp at hc
    | cons d _ =>
      simp at hc; subst hc
      simp only [List.all_cons, Bool.and_eq_true] at hxdig
      constructor <;> intro h <;> subst h <;> simp [Spec.isDigit] at hxdig
  cases ds with
  | nil => exact absurd rfl hxne
  | cons d ds' =>
    have hd := hds d rfl
    simp only [List.all_cons, Bool.and_eq_true] at hxdig
    unfold expText
    cases u <;> cases sg with
    | none => simp [hd.1, hd.2, hxdig.1,
        takeWhile_append_of_all _ _ hxdig.2, dropWhile_append_of_all _ _ hxdig.2, hdr.1, hdr.2]
    | some b => cases b <;> simp [hxdig.1,
        takeWhile_append_of_all _ _ hxdig.2, dropWhile_append_of_all _ _ hxdig.2, hdr.1, hdr.2]


theorem toDoubleAccepts_exp (x : Exp) (hxne : x.digits ≠ []) (hxdig : x.digits.all Spec.isDigit = true) :
    (match expText x with
      | [] => true
      | c :: r =>
        if c = 'e' ∨ c = 'E' then
          !((Folly.dropOne '+' '-' r).takeWhile Spec.isDigit).isEmpty &&
            ((Folly.dropOne '+' '-' r).dropWhile Spec.isDigit).isEmpty
        else false) = true := by
  obtain ⟨u, sg, ds⟩ := x
  simp only at hxne hxdig
  cases ds with
  | nil => exact absurd rfl hxne
  | cons d ds' =>
    simp only [List.all_cons, Bool.and_eq_true] at hxdig
    have hd : d ≠ '+' ∧ d ≠ '-' := by
      constructor <;> intro h <;> subst h <;> simp [Spec.isDigit] at hxdig
    have hall : (ds'.dropWhile Spec.isDigit) = [] := by
      have := dropWhile_append_of_all ds' [] hxdig.2; simpa using this
    unfold expText
    cases u <;> cases sg with
    | none => simp [Folly.dropOne, hd.1, hd.2, hxdig.1, hall]
    | some b => cases b <;> simp [Folly.dropOne, hxdig.1, hall]

theorem toDoubleAccepts_text (neg : Bool) (i tail : List Char)
    (hine : i ≠ []) (hidig : i.all Spec.isDigit = true)
    (htail : ∀ c, tail.head? = some c → Spec.isDigit c = false) :
    Folly.toDoubleAccepts ((if neg then ['-'] else []) ++ (i ++ tail)) =
      (match (if tail.head? = some '.' then tail.tail.dropWhile Spec.isDigit else tail) with
        | [] => true
        | c :: r =>
          if c = 'e' ∨ c = 'E' then
            !((Folly.dropOne '+' '-' r).takeWhile Spec.isDigit).isEmpty &&
              ((Folly.dropOne '+' '-' r).dropWhile Spec.isDigit).isEmpty
          else false) := by
  have hi0 : ∀ c, i.head? = some c → c ≠ '-' := by
    intro c hc; cases i with
    | nil => simp at hc
    | cons d _ =>
      simp at hc; subst hc; simp only [List.all_cons, Bool.and_eq_true] at hidig
      intro h; subst h; simp [Spec.isDigit] at hidig
  have hdr := takeWhile_dropWhile_of_head tail htail
  have hdrop : Folly.dropOne '-' '-' ((if neg then ['-'] else []) ++ (i ++ tail)) = i ++ tail := by
    cases neg
    · cases i with
      | nil => exact absurd rfl hine
      | cons d i' => simp [Folly.dropOne, hi0 d rfl]
    · simp [Folly.dropOne]
  unfold Folly.toDoubleAccepts
  simp only
  rw [hdrop, takeWhile_append_of_all _ _ hidig, dropWhile_append_of_all _ _ hidig, hdr.1, hdr.2]
  simp only [List.append_nil, hine, List.isEmpty_iff, ite_false]
  cases (if tail.head? = some '.' then List.dropWhile Spec.isDigit tail.tail else tail) <;> rfl


theorem infPrefix_false (neg : Bool) (i rest : List Char) (hine : i ≠ []) (hidig : i.all Spec.isDigit = true) :
    ['-', 'I', 'n', 'f', 'i', 'n', 'i', 't', 'y'].isPrefixOf ((if neg then ['-'] else []) ++ (i ++ rest)) = false := by
  cases i with
  | nil => exact absurd rfl hine
  | cons d i' =>
    simp only [List.all_cons, Bool.and_eq_true] at hidig
    have hI : d ≠ 'I' := by intro h; subst h; simp [Spec.isDigit] at hidig
    have hm : d ≠ '-' := by intro h; subst h; simp [Spec.isDigit] at hidig
    cases neg <;> simp [List.isPrefixOf, Ne.symm hI, Ne.symm hm]

theorem toInt64_eq (neg : Bool) (i : List Char) (hine : i ≠ []) (hidig : i.all Spec.isDigit = true)
    (hr : Folly.int64Min ≤ (if neg then -(digitsValue i : Int) else digitsValue i) ∧
      (if neg then -(digitsValue i : Int) else digitsValue i) ≤ Folly.int64Max) :
    Folly.toInt64 ((if neg then ['-'] else []) ++ i) = .ok (if neg then -(digitsValue i : Int) else digitsValue i) := by
  cases i with
  | nil => exact absurd rfl hine
  | cons d i' =>
    have hidig' := hidig
    simp only [List.all_cons, Bool.and_eq_true] at hidig'
    have hm : d ≠ '-' := by intro h; subst h; simp [Spec.isDigit] at hidig'
    have hp : d ≠ '+' := by intro h; subst h; simp [Spec.isDigit] at hidig'
    cases neg
    · simp only [Bool.false_eq_true, ite_false] at hr
      simp [Folly.toInt64, hm, hp, hidig, hr.1, hr.2]
    · simp only [ite_true] at hr
      simp [Folly.toInt64, hidig, hr.1, hr.2]

/-- folly reads every number token of the specification as `follyNum`, when
the text after it does not continue it with a digit and an integer fits
`int64_t` (without `double_fallback`); after an integer it skips whitespace. -/
theorem parseNumber_complete (o : Folly.Opts) (s r : List Char) (num : Num)
    (h : Spec.scanNumber s = some (num, r)) (hfol : ∀ c, r.head? = some c → Spec.isDigit c = false)
    (hdf : o.doubleFallback = false)
    (hint : num.isInteger = true → Folly.int64Min ≤ num.intValue ∧ num.intValue ≤ Folly.int64Max) :
    Folly.parseNumber o s = .ok (follyNum num, if num.isInteger then Folly.skipWhitespace r else r) := by
  obtain ⟨htext, hine, hidig, hfdig, hexp, hnfne, hne⟩ := numFacts s r num h
  subst htext
  obtain ⟨neg, i, f, e⟩ := num
  simp only at hine hidig hfdig hexp hnfne hne hint
  have hlen : ∀ (b : Bool), b = true → 2 ≤ (['-'] ++ i).length := by
    intro _ _; cases i with
    | nil => exact absurd rfl hine
    | cons _ _ => simp
  have hhead : neg = false → ((if neg then ['-'] else []) ++ (i ++ [])).head? ≠ some '-' := by
    intro hn; subst hn; cases i with
    | nil => exact absurd rfl hine
    | cons d _ =>
      simp only [List.all_cons, Bool.and_eq_true] at hidig
      simp; intro h; subst h; simp [Spec.isDigit] at hidig
  by_cases hf : f = []
  · subst hf
    cases e with
    | none =>
      have hsign := skipSignAndDigits_eq neg i r hine hidig hfol
      have hrh := hnfne rfl rfl
      have hint' := hint (by simp [Num.isInteger])
      simp only [Num.intValue] at hint'
      unfold Folly.parseNumber
      simp only [Spec.serNum, List.isEmpty_nil, ite_true, List.append_nil, List.append_assoc]
      rw [infPrefix_false neg i r hine hidig, hsign]
      have hr1 : r.head? ≠ some '.' := fun h' => (hrh '.' h').1 rfl
      have hr2 : r.head? ≠ some 'e' := fun h' => (hrh 'e' h').2.1 rfl
      have hr3 : r.head? ≠ some 'E' := fun h' => (hrh 'E' h').2.2 rfl
      rw [toInt64_eq neg i hine hidig hint']
      cases neg <;> simp [hr1, hr2, hr3, hdf, follyNum, Num.isInteger, Num.intValue] <;>
        cases i <;> simp_all [Spec.isDigit]
    | some x =>
      obtain ⟨hxne, hxdig⟩ := hexp x rfl
      have hsign := skipSignAndDigits_eq neg i (expText x ++ r) hine hidig
        (fun c hc => by
          obtain ⟨c', t, ht, _⟩ := expText_head x
          rw [ht] at hc; simp at hc; subst hc
          exact expText_noDigit x _ (by rw [ht]; rfl))
      have hser : Spec.serNum ⟨neg, i, [], some x⟩ = (if neg then ['-'] else []) ++ (i ++ expText x) := by
        simp [Spec.serNum, expText]; cases x.sign <;> rfl
      obtain ⟨c, t, ht, hc⟩ := expText_head x
      have hacc := toDoubleAccepts_text neg i (expText x) hine hidig (expText_noDigit x)
      have hexpacc := toDoubleAccepts_exp x hxne hxdig
      have hep := expParse x r hxne hxdig hfol
      unfold Folly.parseNumber
      rw [hser]
      simp only [List.append_assoc]
      rw [infPrefix_false neg i _ hine hidig, hsign]
      simp only [ht] at hacc hexpacc hep ⊢
      rcases hc with rfl | rfl <;> cases neg <;>
        simp_all [follyNum, Num.isInteger, List.append_assoc] <;>
        cases i <;> simp_all [Spec.isDigit]
  · have hfne : f.isEmpty = false := by cases f <;> simp_all
    have hfh : ∀ c, f.head? = some c → Spec.isDigit c = true := by
      intro c hc; cases f with
      | nil => simp at hc
      | cons d _ => simp at hc; subst hc; simp only [List.all_cons, Bool.and_eq_true] at hfdig; exact hfdig.1
    cases e with
    | none =>
      have hsign := skipSignAndDigits_eq neg i ('.' :: (f ++ r)) hine hidig
        (fun c hc => by simp at hc; subst hc; decide)
      have hser : Spec.serNum ⟨neg, i, f, none⟩ = (if neg then ['-'] else []) ++ (i ++ '.' :: f) := by
        simp [Spec.serNum, hfne]
      have hacc := toDoubleAccepts_text neg i ('.' :: f) hine hidig (fun c hc => by simp at hc; subst hc; decide)
      have hdr := takeWhile_dropWhile_of_head r hfol
      have hre := hne rfl
      have hr2 : ∀ c t, r = c :: t → ¬ (c = 'e' ∨ c = 'E') := by
        intro c t hr hc'; subst hr; have := hre c rfl; rcases hc' with rfl | rfl <;> simp_all
      unfold Folly.parseNumber
      rw [hser]
      simp only [List.append_assoc, List.cons_append]
      rw [infPrefix_false neg i _ hine hidig, hsign]
      have hfd : (f.dropWhile Spec.isDigit) = [] := by
        have := dropWhile_append_of_all f [] hfdig; simpa using this
      simp only [List.head?_cons, List.tail_cons, takeWhile_append_of_all _ _ hfdig,
        dropWhile_append_of_all _ _ hfdig, hdr.1, hdr.2, List.append_nil] at hacc ⊢
      simp only [hfd, ite_true] at hacc
      cases r with
      | nil =>
        cases neg <;> simp_all [follyNum, Num.isInteger] <;> cases i <;> simp_all [Spec.isDigit]
      | cons c t =>
        have hct := hr2 c t rfl
        cases neg <;> simp_all [follyNum, Num.isInteger] <;> cases i <;> simp_all [Spec.isDigit]
    | some x =>
      obtain ⟨hxne, hxdig⟩ := hexp x rfl
      have hsign := skipSignAndDigits_eq neg i ('.' :: (f ++ (expText x ++ r))) hine hidig
        (fun c hc => by simp at hc; subst hc; decide)
      have hser : Spec.serNum ⟨neg, i, f, some x⟩ =
          (if neg then ['-'] else []) ++ (i ++ '.' :: (f ++ expText x)) := by
        simp [Spec.serNum, hfne, expText]; cases x.sign <;> rfl
      have hacc := toDoubleAccepts_text neg i ('.' :: (f ++ expText x)) hine hidig
        (fun c hc => by simp at hc; subst hc; decide)
      have hexpacc := toDoubleAccepts_exp x hxne hxdig
      have hep := expParse x r hxne hxdig hfol
      have hx := takeWhile_dropWhile_of_head (expText x ++ r) (expText_append_noDigit x r)
      have hx2 := takeWhile_dropWhile_of_head (expText x) (expText_noDigit x)
      unfold Folly.parseNumber
      rw [hser]
      simp only [List.append_assoc, List.cons_append]
      rw [infPrefix_false neg i _ hine hidig, hsign]
      simp only [List.head?_cons, List.tail_cons, takeWhile_append_of_all _ _ hfdig,
        dropWhile_append_of_all _ _ hfdig, hx.1, hx.2, hx2.2, List.append_nil] at hacc ⊢
      obtain ⟨c, t, ht, hc⟩ := expText_head x
      simp only [ht, List.cons_append] at hacc hexpacc hep ⊢
      rcases hc with rfl | rfl <;> cases neg <;>
        simp_all [follyNum, Num.isInteger, List.append_assoc] <;>
        cases i <;> simp_all [Spec.isDigit]


/-- folly reads every specification string as the specification does
(it also reads control characters and NUL, which the specification refuses). -/
theorem stringBody_complete : ∀ n (s x r : List Char), s.length ≤ n →
    Spec.stringBody s = some (x, r) → Folly.stringBody s = .ok (x, r) := by
  intro n
  induction n with
  | zero => intro s x r hs h; cases s with | nil => simp [Spec.stringBody] at h | cons _ _ => simp at hs
  | succ n ih =>
    intro s x r hs h
    cases s with
    | nil => simp [Spec.stringBody] at h
    | cons c t =>
      have ht : t.length ≤ n := by simp at hs; omega
      rw [Spec.stringBody.eq_def] at h
      rw [Folly.stringBody.eq_def]
      simp only at h ⊢
      by_cases hq : c = '"'
      · simp [hq] at h ⊢; exact h
      simp only [hq, ite_false] at h ⊢
      by_cases hb : c = '\\'
      · subst hb
        simp only [ite_true] at h ⊢
        rcases t with _ | ⟨e, r₁⟩
        · simp at h
        by_cases he : e = 'u'
        · subst he
          simp only [ite_true] at h ⊢
          rcases r₁ with _ | ⟨a, _ | ⟨b, _ | ⟨c₁, _ | ⟨d, r₂⟩⟩⟩⟩
          all_goals try simp at h
          cases hx : Spec.hex4 a b c₁ d with
          | none => simp [hx] at h
          | some u =>
            simp only [hx] at h ⊢
            by_cases hh : Spec.isHigh u = true
            · simp only [hh, ite_true] at h ⊢
              rcases r₂ with _ | ⟨b₁, _ | ⟨b₂, _ | ⟨a', _ | ⟨b', _ | ⟨c', _ | ⟨d', r₃⟩⟩⟩⟩⟩⟩
              all_goals try simp at h
              by_cases hbu : b₁ = '\\' ∧ b₂ = 'u'
              · simp only [hbu, and_self, ite_true] at h ⊢
                cases hy : Spec.hex4 a' b' c' d' with
                | none => simp [hy] at h
                | some l =>
                  simp only [hy] at h ⊢
                  by_cases hl : Spec.isLow l = true
                  · simp only [hl, ite_true] at h ⊢
                    cases hr : Spec.stringBody r₃ with
                    | none => simp [hr, Spec.consChar] at h
                    | some p =>
                      obtain ⟨xs, rest⟩ := p
                      simp [hr, Spec.consChar] at h; obtain ⟨rfl, rfl⟩ := h
                      rw [ih r₃ xs rest (by simp at ht ⊢; omega) hr]
                  · simp [hl] at h
              · simp [hbu] at h
            · simp only [hh, Bool.false_eq_true, ite_false] at h ⊢
              by_cases hl : Spec.isLow u = true
              · simp [hl] at h
              · simp only [hl, Bool.false_eq_true, ite_false] at h ⊢
                cases hr : Spec.stringBody r₂ with
                | none => simp [hr, Spec.consChar] at h
                | some p =>
                  obtain ⟨xs, rest⟩ := p
                  simp [hr, Spec.consChar] at h; obtain ⟨rfl, rfl⟩ := h
                  rw [ih r₂ xs rest (by simp at ht ⊢; omega) hr]
        · simp only [he, ite_false] at h ⊢
          cases hs' : Spec.shortEscape e with
          | none => simp [hs'] at h
          | some y =>
            simp only [hs', Folly.shortEscape] at h ⊢
            cases hr : Spec.stringBody r₁ with
            | none => simp [hr, Spec.consChar] at h
            | some p =>
              obtain ⟨xs, rest⟩ := p
              simp [hr, Spec.consChar] at h; obtain ⟨rfl, rfl⟩ := h
              rw [ih r₁ xs rest (by simp at ht ⊢; omega) hr]
      · simp only [hb, ite_false] at h ⊢
        by_cases hu : Spec.isUnescaped c = true
        · simp only [hu, ite_true] at h
          cases hr : Spec.stringBody t with
          | none => simp [hr, Spec.consChar] at h
          | some p =>
            obtain ⟨xs, rest⟩ := p
            simp [hr, Spec.consChar] at h; obtain ⟨rfl, rfl⟩ := h
            rw [ih t xs rest ht hr]
        · simp [hu] at h


/-- `emplace` without the duplicate check: replace a stored key's value, or append. -/
def upsert (k : List Char) (v : Folly.FValue) : List (List Char × Folly.FValue) → List (List Char × Folly.FValue)
  | [] => [(k, v)]
  | (k', v') :: ms => if k' = k then (k', v) :: ms else (k', v') :: upsert k v ms

theorem emplace_false (k : List Char) (v : Folly.FValue) :
    ∀ acc, Folly.emplace false k v acc = .ok (upsert k v acc)
  | [] => rfl
  | (k', v') :: ms => by
    by_cases hk : k' = k
    · simp [Folly.emplace, upsert, hk]
    · simp [Folly.emplace, upsert, hk, emplace_false k v ms]

theorem emplace_true_new (k : List Char) (v : Folly.FValue) :
    ∀ acc : List (List Char × Folly.FValue), k ∉ acc.map Prod.fst → Folly.emplace true k v acc = .ok (upsert k v acc)
  | [], _ => rfl
  | (k', v') :: ms, h => by
    have hk : k' ≠ k := by intro e; subst e; simp at h
    have h' : k ∉ ms.map Prod.fst := by intro hm; exact h (by simp at hm ⊢; exact Or.inr hm)
    simp [Folly.emplace, upsert, hk, emplace_true_new k v ms h']

theorem mem_upsert (k k' : List Char) (v : Folly.FValue) :
    ∀ acc : List (List Char × Folly.FValue), k' ∈ (upsert k v acc).map Prod.fst ↔ k' = k ∨ k' ∈ acc.map Prod.fst
  | [] => by simp [upsert]
  | (k₀, v₀) :: ms => by
    by_cases hk : k₀ = k
    · subst hk; simp [upsert]
    · simp only [upsert, hk, ite_false, List.map_cons, List.mem_cons, mem_upsert k k' v ms]
      constructor <;> intro h <;> rcases h with h | h | h <;> simp_all

mutual
/-- folly's value of a specification value: numbers by `follyNum`, and each
object's members emplaced in order, a repeated name taking its last value.
The list order is the model's; a `dynamic` object's order is unspecified. -/
def toFolly : JValue → Folly.FValue
  | .null => .null
  | .bool b => .bool b
  | .num n => .num (follyNum n)
  | .str s => .str s
  | .arr xs => .arr (toFollyList xs)
  | .obj ms => .obj (toFollyMembers [] ms)
/-- `toFolly` of each element. -/
def toFollyList : List JValue → List Folly.FValue
  | [] => []
  | x :: xs => toFolly x :: toFollyList xs
/-- The members emplaced after `acc`. -/
def toFollyMembers (acc : List (List Char × Folly.FValue)) : List (List Char × JValue) → List (List Char × Folly.FValue)
  | [] => acc
  | (k, v) :: ms => toFollyMembers (upsert k (toFolly v) acc) ms
end

mutual
/-- folly's limits on a value it reads at recursion level `lvl`: every value
and key found at a level of at most `recursion_limit`, every integer within
`int64_t`, and, with `validate_keys`, no name repeated in an object. -/
def fits (o : Folly.Opts) (lvl : Nat) : JValue → Bool
  | .null => decide (lvl ≤ o.recursionLimit)
  | .bool _ => decide (lvl ≤ o.recursionLimit)
  | .num n => decide (lvl ≤ o.recursionLimit) &&
      (!n.isInteger || (decide (Folly.int64Min ≤ n.intValue) && decide (n.intValue ≤ Folly.int64Max)))
  | .str _ => decide (lvl ≤ o.recursionLimit)
  | .arr xs => decide (lvl ≤ o.recursionLimit) && fitsList o (lvl + 1) xs
  | .obj ms => decide (lvl ≤ o.recursionLimit) && fitsMembers o (lvl + 1) [] ms
/-- `fits` for every element. -/
def fitsList (o : Folly.Opts) (lvl : Nat) : List JValue → Bool
  | [] => true
  | x :: xs => fits o lvl x && fitsList o lvl xs
/-- `fits` for every key (a string at `lvl`) and value; with `validate_keys`,
names new to `seen` and to each other. -/
def fitsMembers (o : Folly.Opts) (lvl : Nat) (seen : List (List Char)) :
    List (List Char × JValue) → Bool
  | [] => true
  | (k, v) :: ms =>
    decide (lvl ≤ o.recursionLimit) && (!o.validateKeys || !seen.contains k) && fits o lvl v &&
      fitsMembers o lvl (k :: seen) ms
end


theorem isWs_eq : Folly.isWs = Spec.isWs := by
  funext c
  simp only [Folly.isWs, Spec.isWs]
  cases (c == ' ') <;> cases (c == '\n') <;> cases (c == '\t') <;> cases (c == '\r') <;> rfl

theorem skipWhitespace_eq (s : List Char) : Folly.skipWhitespace s = Spec.skipWs s := by
  simp [Folly.skipWhitespace, Spec.skipWs, isWs_eq]


/-- Text after a value that does not continue a number. -/
def NoDigit (r : List Char) : Prop := ∀ c, r.head? = some c → Spec.isDigit c = false

theorem noDigit_of_skipWs (r : List Char) (h : ∀ c, (Spec.skipWs r).head? = some c → c = ',' ∨ c = ']' ∨ c = '}') :
    NoDigit r := by
  intro c hc
  cases r with
  | nil => simp at hc
  | cons a l =>
    simp at hc; subst hc
    by_cases hw : Spec.isWs a = true
    · simp [Spec.isWs] at hw
      rcases hw with ((h1 | h1) | h1) | h1 <;> subst h1 <;> decide
    · have : (Spec.skipWs (a :: l)).head? = some a := by simp [Spec.skipWs, hw]
      rcases h a this with h1 | h1 | h1 <;> subst h1 <;> decide

theorem noDigit_of_ws (r : List Char) (h : Spec.skipWs r = []) : NoDigit r := by
  apply noDigit_of_skipWs; intro c hc; simp [h] at hc

theorem specArrayRest_head (n : Nat) (t : List Char) (p : List JValue × List Char)
    (h : Spec.arrayRest n t = some p) : ∀ c, t.head? = some c → c = ',' ∨ c = ']' ∨ c = '}' := by
  intro c hc
  cases n with
  | zero => simp [Spec.arrayRest] at h
  | succ n =>
    cases t with
    | nil => simp at hc
    | cons a l =>
      simp at hc; subst hc
      simp only [Spec.arrayRest] at h
      by_cases h1 : a = ']'
      · simp [h1]
      · by_cases h2 : a = ','
        · simp [h2]
        · simp [h1, h2] at h

theorem specObjectRest_head (n : Nat) (t : List Char) (p : List (List Char × JValue) × List Char)
    (h : Spec.objectRest n t = some p) : ∀ c, t.head? = some c → c = ',' ∨ c = ']' ∨ c = '}' := by
  intro c hc
  cases n with
  | zero => simp [Spec.objectRest] at h
  | succ n =>
    cases t with
    | nil => simp at hc
    | cons a l =>
      simp at hc; subst hc
      simp only [Spec.objectRest] at h
      by_cases h1 : a = '}'
      · simp [h1]
      · by_cases h2 : a = ','
        · simp [h2]
        · simp [h1, h2] at h






theorem skipWs_cons (c : Char) (t : List Char) (h : Spec.isWs c = false) : Spec.skipWs (c :: t) = c :: t := by
  simp [Spec.skipWs, h]

theorem complete (o : Folly.Opts) (hdf : o.doubleFallback = false) : ∀ n,
    (∀ lvl s v r, Spec.value n s = some (v, r) → Spec.skipWs s = s → NoDigit r → fits o lvl v = true →
      ∃ r', Folly.value o n lvl s = .ok (toFolly v, r') ∧ Spec.skipWs r' = Spec.skipWs r) ∧
    (∀ lvl s xs r, Spec.arrayBody n s = some (.arr xs, r) → Spec.skipWs s = s → fitsList o lvl xs = true →
      Folly.arrayBody o n lvl s = .ok (.arr (toFollyList xs), r)) ∧
    (∀ lvl s vs r, Spec.arrayRest n s = some (vs, r) → fitsList o lvl vs = true →
      Folly.arrayRest o n lvl s = .ok (toFollyList vs, r)) ∧
    (∀ lvl s k v r, Spec.member n s = some ((k, v), r) → NoDigit r → lvl ≤ o.recursionLimit →
      fits o lvl v = true →
      ∃ r', Folly.member o n lvl s = .ok ((k, toFolly v), r') ∧ Spec.skipWs r' = Spec.skipWs r) ∧
    (∀ lvl s ms r, Spec.objectBody n s = some (.obj ms, r) → Spec.skipWs s = s →
      fitsMembers o lvl [] ms = true → Folly.objectBody o n lvl s = .ok (.obj (toFollyMembers [] ms), r)) ∧
    (∀ lvl acc seen s ms r, Spec.objectRest n s = some (ms, r) → fitsMembers o lvl seen ms = true →
      (∀ k, k ∈ seen ↔ k ∈ acc.map Prod.fst) →
      Folly.objectRest o n lvl acc s = .ok (.obj (toFollyMembers acc ms), r))
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp_all [Spec.value, Spec.arrayBody, Spec.arrayRest, Spec.member, Spec.objectBody, Spec.objectRest]
  | n + 1 => by
    obtain ⟨ihv, iha, ihr, ihm, iho, ihor⟩ := complete o hdf n
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro lvl s v r h hs hnd hfit
      cases s with
      | nil => simp [Spec.value] at h
      | cons c r0 =>
        have hlvl : ¬ lvl > o.recursionLimit := by
          cases v <;> simp [fits] at hfit <;> omega
        simp only [Spec.value] at h
        simp only [Folly.value, hlvl, ite_false, skipWhitespace_eq, hs]
        by_cases h1 : c = '{'
        · subst h1
          simp only [ite_true] at h
          obtain ⟨ms, rfl⟩ := Spec.objectBody_obj _ _ _ _ h
          simp [fits] at hfit
          refine ⟨r, ?_, rfl⟩
          simp only [show ('{' : Char) ≠ '[' by decide, ite_false, ite_true]
          rw [iho _ _ _ _ h (Spec.skipWs_skipWs _) hfit.2]
          rfl
        by_cases h2 : c = '['
        · subst h2
          simp only [h1, ite_false, ite_true] at h
          obtain ⟨xs, rfl⟩ := Spec.arrayBody_arr _ _ _ _ h
          simp [fits] at hfit
          refine ⟨r, ?_, rfl⟩
          simp only [ite_true]
          rw [iha _ _ _ _ h (Spec.skipWs_skipWs _) hfit.2]
          rfl
        simp only [h1, h2, ite_false] at h ⊢
        by_cases h3 : c = '"'
        · subst h3
          simp only [ite_true] at h ⊢
          cases hsb : Spec.stringBody r0 with
          | none => simp [hsb] at h
          | some p =>
            obtain ⟨x, r'⟩ := p
            simp [hsb] at h; obtain ⟨rfl, rfl⟩ := h
            refine ⟨_, ?_, rfl⟩
            rw [stringBody_complete r0.length r0 x _ (Nat.le_refl _) hsb]
            rfl
        simp only [h3, ite_false] at h ⊢
        by_cases h4 : c = 't'
        · subst h4
          simp only [ite_true, Spec.lit] at h
          split at h
          · rename_i hp
            simp at h; obtain ⟨rfl, rfl⟩ := h
            refine ⟨_, ?_, rfl⟩
            simp [Folly.lit, List.isPrefixOf, hp, Spec.isDigit, toFolly]
          · simp at h
        by_cases h5 : c = 'f'
        · subst h5
          simp only [h4, ite_false, ite_true, Spec.lit] at h
          split at h
          · rename_i hp
            simp at h; obtain ⟨rfl, rfl⟩ := h
            refine ⟨_, ?_, rfl⟩
            simp [Folly.lit, List.isPrefixOf, hp, Spec.isDigit, toFolly]
          · simp at h
        by_cases h6 : c = 'n'
        · subst h6
          simp only [h4, h5, ite_false, ite_true, Spec.lit] at h
          split at h
          · rename_i hp
            simp at h; obtain ⟨rfl, rfl⟩ := h
            refine ⟨_, ?_, rfl⟩
            simp [Folly.lit, List.isPrefixOf, hp, Spec.isDigit, toFolly]
          · simp at h
        simp only [h4, h5, h6, ite_false] at h
        cases hn : Spec.scanNumber (c :: r0) with
        | none => simp [hn] at h
        | some p =>
          obtain ⟨num, r'⟩ := p
          simp [hn] at h; obtain ⟨rfl, rfl⟩ := h
          have hcd := Spec.scanNumber_head _ _ hn c rfl
          simp [fits] at hfit
          have hpn := parseNumber_complete o (c :: r0) r' num hn hnd hdf
            (fun hi => by simp [hi] at hfit; exact hfit.2)
          refine ⟨if num.isInteger then Folly.skipWhitespace r' else r', ?_, ?_⟩
          · simp only [hcd, ite_true, hpn]
            rfl
          · split
            · rw [skipWhitespace_eq, Spec.skipWs_skipWs]
            · rfl
    · intro lvl s xs r h hs hfit
      simp only [Spec.arrayBody] at h
      simp only [Folly.arrayBody]
      by_cases hb : s.head? = some ']'
      · simp [hb] at h ⊢; obtain ⟨rfl, rfl⟩ := h; simp [toFollyList]
      simp only [hb, ite_false] at h ⊢
      cases h1 : Spec.value n s with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨v1, r1⟩ := p
        simp only [h1] at h
        cases h2 : Spec.arrayRest n (Spec.skipWs r1) with
        | none => simp [h2] at h
        | some q =>
          obtain ⟨vs, r2⟩ := q
          simp only [h2, Option.some.injEq, Prod.mk.injEq, Value.arr.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [fitsList] at hfit
          have hnd := noDigit_of_skipWs r1 (specArrayRest_head n _ _ h2)
          obtain ⟨r1', hv, hr1⟩ := ihv _ _ _ _ h1 hs hnd hfit.1
          simp only [hv, skipWhitespace_eq, hr1, ihr _ _ _ _ h2 hfit.2]
          rfl
    · intro lvl s vs r h hfit
      cases s with
      | nil => simp [Spec.arrayRest] at h
      | cons c r0 =>
        simp only [Spec.arrayRest] at h
        simp only [Folly.arrayRest]
        by_cases h1 : c = ']'
        · subst h1; simp at h ⊢; obtain ⟨rfl, rfl⟩ := h; simp [toFollyList]
        simp only [h1, ite_false] at h
        by_cases h2 : c = ','
        · subst h2
          simp only [ite_true] at h ⊢
          cases h3 : Spec.value n (Spec.skipWs r0) with
          | none => simp [h3] at h
          | some p =>
            obtain ⟨v1, r1⟩ := p
            simp only [h3] at h
            cases h4 : Spec.arrayRest n (Spec.skipWs r1) with
            | none => simp [h4] at h
            | some q =>
              obtain ⟨vs', r2⟩ := q
              simp only [h4, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              simp [fitsList] at hfit
              have hnot : ¬ (o.allowTrailingComma = true ∧ (Spec.skipWs r0).head? = some ']') := by
                rintro ⟨_, hh⟩; exact (Spec.value_head _ _ _ h3 ']' hh).1 rfl
              have hnd := noDigit_of_skipWs r1 (specArrayRest_head n _ _ h4)
              obtain ⟨r1', hv, hr1⟩ := ihv _ _ _ _ h3 (Spec.skipWs_skipWs _) hnd hfit.1
              simp only [skipWhitespace_eq, hnot, ite_false, hv, hr1, ihr _ _ _ _ h4 hfit.2]
              rfl
        · simp [h2] at h
    · intro lvl s k v r h hnd hlvl hfit
      cases n with
      | zero =>
        cases s with
        | nil => simp [Spec.member] at h
        | cons c r0 =>
          simp only [Spec.member] at h
          by_cases h1 : c = '"'
          · subst h1
            simp only [ite_true] at h
            split at h
            · simp at h
            · split at h
              · split at h
                · simp [Spec.value] at h
                · simp at h
              · simp at h
          · simp [h1] at h
      | succ m =>
        cases s with
        | nil => simp [Spec.member] at h
        | cons c r0 =>
          simp only [Spec.member] at h
          by_cases h1 : c = '"'
          · subst h1
            simp only [ite_true] at h
            cases hsb : Spec.stringBody r0 with
            | none => simp [hsb] at h
            | some p =>
              obtain ⟨key, r1⟩ := p
              simp only [hsb] at h
              cases hw : Spec.skipWs r1 with
              | nil => simp [hw] at h
              | cons d r2 =>
                simp only [hw] at h
                by_cases hd : d = ':'
                · subst hd
                  simp only [ite_true] at h
                  cases hv : Spec.value (m + 1) (Spec.skipWs r2) with
                  | none => simp [hv] at h
                  | some q =>
                    obtain ⟨v1, r3⟩ := q
                    simp only [hv, Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
                    obtain ⟨r3', hv', hr3⟩ := ihv _ _ _ _ hv (Spec.skipWs_skipWs _) hnd hfit
                    refine ⟨r3', ?_, hr3⟩
                    have hkey : Folly.value o (m + 1) lvl ('"' :: r0) = .ok (.str key, r1) := by
                      have hns : ¬ lvl > o.recursionLimit := by omega
                      simp only [Folly.value, hns, ite_false, skipWhitespace_eq]
                      rw [skipWs_cons '"' r0 (by decide)]
                      simp only [show ('"' : Char) ≠ '[' by decide, show ('"' : Char) ≠ '{' by decide,
                        ite_false, ite_true, stringBody_complete r0.length r0 key r1 (Nat.le_refl _) hsb]
                    simp only [Folly.member, hkey, skipWhitespace_eq, hw, ite_true, hv']
                · simp [hd] at h
          · simp [h1] at h
    · intro lvl s ms r h hs hfit
      simp only [Spec.objectBody] at h
      simp only [Folly.objectBody]
      by_cases hb : s.head? = some '}'
      · simp [hb] at h ⊢; obtain ⟨rfl, rfl⟩ := h; simp [toFollyMembers]
      simp only [hb, ite_false] at h ⊢
      cases h1 : Spec.member n s with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨⟨k, v1⟩, r1⟩ := p
        simp only [h1] at h
        cases h2 : Spec.objectRest n (Spec.skipWs r1) with
        | none => simp [h2] at h
        | some q =>
          obtain ⟨ms', r2⟩ := q
          simp only [h2, Option.some.injEq, Prod.mk.injEq, Value.obj.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [fitsMembers, Bool.and_eq_true, decide_eq_true_eq] at hfit
          obtain ⟨⟨⟨hlvl, _⟩, hv⟩, hrest⟩ := hfit
          have hnd := noDigit_of_skipWs r1 (specObjectRest_head n _ _ h2)
          obtain ⟨r1', hm, hr1⟩ := ihm _ _ _ _ _ h1 hnd hlvl hv
          have hemp : Folly.emplace o.validateKeys k (toFolly v1) [] = .ok (upsert k (toFolly v1) []) := by
            cases o.validateKeys <;> rfl
          have hrest' := ihor lvl (upsert k (toFolly v1) []) [k] _ _ _ h2 hrest
            (fun k' => by simp [upsert])
          simp only [hm, hemp, skipWhitespace_eq, hr1, hrest']
          rfl
    · intro lvl acc seen s ms r h hfit hinv
      cases s with
      | nil => simp [Spec.objectRest] at h
      | cons c r0 =>
        simp only [Spec.objectRest] at h
        simp only [Folly.objectRest]
        by_cases h1 : c = '}'
        · subst h1; simp at h ⊢; obtain ⟨rfl, rfl⟩ := h; simp [toFollyMembers]
        simp only [h1, ite_false] at h
        by_cases h2 : c = ','
        · subst h2
          simp only [ite_true] at h ⊢
          cases h3 : Spec.member n (Spec.skipWs r0) with
          | none => simp [h3] at h
          | some p =>
            obtain ⟨⟨k, v1⟩, r1⟩ := p
            simp only [h3] at h
            cases h4 : Spec.objectRest n (Spec.skipWs r1) with
            | none => simp [h4] at h
            | some q =>
              obtain ⟨ms', r2⟩ := q
              simp only [h4, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              simp only [fitsMembers, Bool.and_eq_true, decide_eq_true_eq] at hfit
              obtain ⟨⟨⟨hlvl, hnew⟩, hv⟩, hrest⟩ := hfit
              have hnot : ¬ (o.allowTrailingComma = true ∧ (Spec.skipWs r0).head? = some '}') := by
                rintro ⟨_, hh⟩; have := Spec.member_head _ _ _ h3 '}' hh; simp at this
              have hnd := noDigit_of_skipWs r1 (specObjectRest_head n _ _ h4)
              obtain ⟨r1', hm, hr1⟩ := ihm _ _ _ _ _ h3 hnd hlvl hv
              have hemp : Folly.emplace o.validateKeys k (toFolly v1) acc = .ok (upsert k (toFolly v1) acc) := by
                cases hvk : o.validateKeys
                · exact emplace_false k _ acc
                · simp [hvk] at hnew
                  exact emplace_true_new k _ acc (fun hm' => hnew ((hinv k).2 hm'))
              have hrest' := ihor lvl (upsert k (toFolly v1) acc) (k :: seen) _ _ _ h4 hrest
                (fun k' => by rw [mem_upsert]; simp [hinv k'])
              simp only [skipWhitespace_eq, hnot, ite_false, hm, hemp, hr1, hrest']
              rfl
        · simp [h2] at h


theorem value_skip (o : Folly.Opts) (n lvl : Nat) (s : List Char) :
    Folly.value o (n + 1) lvl (Spec.skipWs s) = Folly.value o (n + 1) lvl s := by
  simp only [Folly.value, skipWhitespace_eq, Spec.skipWs_skipWs]

/-- folly accepts every RFC 8259 text within its limits (`fits`; without
`double_fallback`), whatever the trailing-comma, key-validation and
recursion-limit options, and reads it as `toFolly` of the specification's
value. -/
theorem parseJson_complete (o : Folly.Opts) (hdf : o.doubleFallback = false) (s : List Char) (v : JValue)
    (h : Spec.parse s = some v) (hfit : fits o 0 v = true) : Folly.parseJson o s = .ok (toFolly v) := by
  unfold Spec.parse at h
  unfold Folly.parseJson
  cases hv : Spec.value (Spec.fuelFor s) (Spec.skipWs s) with
  | none => simp [hv] at h
  | some p =>
    obtain ⟨v1, r⟩ := p
    simp only [hv] at h
    by_cases hr : Spec.skipWs r = []
    · simp [hr] at h; subst h
      obtain ⟨r', hf, hr'⟩ := (complete o hdf _).1 0 _ _ _ hv (Spec.skipWs_skipWs _) (noDigit_of_ws r hr) hfit
      have hfuel : Spec.fuelFor s = (2 * s.length + 1) + 1 := by simp [Spec.fuelFor]
      rw [hfuel] at hf
      rw [hfuel, ← value_skip, hf]
      simp [skipWhitespace_eq, hr', hr]
    · simp [hr] at h

end Rfc8259Json.FollyParseRelation
