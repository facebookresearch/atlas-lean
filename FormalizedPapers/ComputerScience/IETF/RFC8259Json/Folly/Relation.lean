/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8259Json.Folly.Dynamic

/-!
# Relation: folly `json_pointer`, `try_get_ptr`, `merge_patch`, `escapeString`
against RFC 6901, RFC 7396 and RFC 8259 §7
-/

namespace Rfc8259Json.FollyRelation

open Spec.Pointer (unescapeToken splitSlash parsePointer arrayIndex lookup eval)
open Spec.MergePatch (setMember removeMember mergeMembers)

/-! ## RFC 6901: `json_pointer::try_parse` is the specification's parser -/

theorem unescape_eq : ∀ t : List Char, Folly.unescape t = unescapeToken t
  | [] => by simp [Folly.unescape, unescapeToken]
  | [c] => by by_cases h : c = '~' <;> simp [Folly.unescape, unescapeToken, h]
  | c :: d :: r => by
    by_cases h : c = '~'
    · subst h
      by_cases h1 : d = '1'
      · subst h1; simp [Folly.unescape, unescapeToken, unescape_eq r]
      · by_cases h0 : d = '0'
        · subst h0; simp [Folly.unescape, unescapeToken, unescape_eq r]
        · simp [Folly.unescape, unescapeToken, h1, h0]
    · simp only [Folly.unescape, unescapeToken, h, ne_eq, not_false_eq_true, ite_true, ite_false]
      rw [unescape_eq (d :: r)]

theorem splitTo_ne_nil : ∀ s : List Char, Folly.splitTo s ≠ []
  | [] => by simp [Folly.splitTo]
  | c :: r => by
    unfold Folly.splitTo
    cases h : Folly.splitTo r with
    | nil => exact absurd h (splitTo_ne_nil r)
    | cons t ts => by_cases hc : c = '/' <;> simp [hc]

theorem splitTo_eq : ∀ s : List Char, Folly.splitTo s = splitSlash s
  | [] => rfl
  | c :: r => by
    unfold Folly.splitTo splitSlash
    rw [← splitTo_eq r]
    cases h : Folly.splitTo r with
    | nil => exact absurd h (splitTo_ne_nil r)
    | cons t ts => by_cases hc : c = '/' <;> simp [hc]

/-- folly's pointer parser accepts exactly the RFC 6901 pointers and yields the
same unescaped tokens. -/
theorem tryParse_eq (s : List Char) : Folly.tryParse s = parsePointer s := by
  cases s with
  | nil => rfl
  | cons c r =>
    unfold Folly.tryParse parsePointer
    by_cases hc : c = '/'
    · subst hc
      have : Folly.splitTo ('/' :: r) = [] :: splitSlash r := by
        unfold Folly.splitTo
        rw [splitTo_eq r]
        cases h : splitSlash r with
        | nil => exact absurd (splitTo_eq r ▸ h) (splitTo_ne_nil r)
        | cons t ts => simp
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.head?_cons, ne_eq,
        not_true_eq_false, this, List.tail_cons, ite_true]
      congr 1
      funext t
      exact unescape_eq t
    · simp [hc]

/-! ## RFC 6901 §4: `try_get_ptr` evaluates as the specification does -/

theorem getPtrLoop_none {N : Type} (ts : List (List Char)) :
    ∃ e, Folly.getPtrLoop (none : Option (Value N)) ts = .error e := by
  cases ts <;> exact ⟨_, rfl⟩

theorem arrayIndex_some (t : List Char) (i : Nat) (h : arrayIndex t = some i) :
    ¬ (t.length > 1 ∧ t.head? = some '0') ∧ t ≠ ['-'] ∧ t ≠ [] ∧ t.all Spec.isDigit = true ∧
      Rfc8259Json.digitsValue t = i := by
  unfold arrayIndex at h
  cases t with
  | nil => simp at h
  | cons c r =>
    by_cases h0 : c = '0'
    · subst h0
      cases r with
      | nil => simp at h; subst h; simp [Spec.isDigit, Rfc8259Json.digitsValue]
      | cons _ _ => simp at h
    · simp only [h0, ite_false, Bool.and_eq_true] at h
      split at h
      · rename_i hd
        simp at h
        refine ⟨by simp [h0], ?_, by simp, by simp [hd.1, hd.2], h⟩
        intro e; injection e with e1 e2; subst e1; simp [Spec.isDigit] at hd
      · simp at h

theorem arrayIndex_none (t : List Char) (h : arrayIndex t = none)
    (hd : ¬ (t.length > 1 ∧ t.head? = some '0')) (hm : t ≠ ['-']) :
    t = [] ∨ t.all Spec.isDigit = false := by
  unfold arrayIndex at h
  cases t with
  | nil => exact Or.inl rfl
  | cons c r =>
    right
    by_cases h0 : c = '0'
    · subst h0
      cases r with
      | nil => simp at h
      | cons _ _ => simp at hd
    · simp only [h0, ite_false, Bool.and_eq_true] at h
      split at h
      · simp at h
      · rename_i hn
        simp only [List.all_cons, Bool.and_eq_false_iff]
        cases hc : Spec.isDigit c
        · exact Or.inl rfl
        · right
          cases hr : r.all Spec.isDigit
          · rfl
          · exact absurd ⟨hc, hr⟩ hn

/-- On every value whose objects have distinct names (a `dynamic` object is a
map), `try_get_ptr` finds a value exactly when RFC 6901 evaluation references
one, and it is the same value. The hypothesis bounds every all-digit token
below `2^64`, member names included: stronger than folly's `size_t` index
bound, which applies only to tokens that index an array. -/
theorem getPtrLoop_eq {N : Type} : ∀ (v : Value N) (ts : List (List Char)),
    (∀ t ∈ ts, t.all Spec.isDigit = true → Rfc8259Json.digitsValue t < 2 ^ 64) →
    Spec.Pointer.distinctNames v = true →
    (match Folly.getPtrLoop (some v) ts with | .ok x => some x | .error _ => none) = eval v ts
  | v, [], _, _ => by simp [Folly.getPtrLoop, eval]
  | .obj ms, t :: ts, h, hd => by
    simp only [Spec.Pointer.distinctNames, Bool.and_eq_true, decide_eq_true_eq] at hd
    simp only [Folly.getPtrLoop, eval]
    rw [← Spec.Pointer.lookup_eq_member t ms hd.1]
    cases hl : lookup t ms with
    | none => simp
    | some x =>
      exact getPtrLoop_eq x ts (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))
        (Spec.Pointer.distinctNamesMembers_lookup t ms x hd.2 hl)
  | .arr xs, t :: ts, h, hd => by
    simp only [Folly.getPtrLoop, eval]
    cases ha : arrayIndex t with
    | some i =>
      obtain ⟨h0, hm, hne, hdig, hv⟩ := arrayIndex_some t i ha
      have hlt : Rfc8259Json.digitsValue t < 2 ^ 64 := h t (List.mem_cons_self) hdig
      have hne' : t.isEmpty = false := by cases t <;> simp_all
      have hi : ¬ (2 ^ 64 ≤ i) := by omega
      simp only [h0, ite_false, hm, hne', hdig, Bool.not_true, Bool.or_false, Bool.false_eq_true, hv, hi]
      cases hx : xs[i]? with
      | none => simp
      | some x =>
        exact getPtrLoop_eq x ts (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))
          (Spec.Pointer.distinctNamesList_getElem? xs i x hd hx)
    | none =>
      by_cases h0 : t.length > 1 ∧ t.head? = some '0'
      · simp [h0]
      · by_cases hm : t = ['-']
        · subst hm
          cases ts with
          | nil => simp
          | cons t' ts' => simp [Folly.getPtrLoop]
        · rcases arrayIndex_none t ha h0 hm with he | hn
          · subst he; simp
          · simp [h0, hm, hn]
  | .null, _ :: _, _, _ => by simp [Folly.getPtrLoop, eval]
  | .bool _, _ :: _, _, _ => by simp [Folly.getPtrLoop, eval]
  | .num _, _ :: _, _, _ => by simp [Folly.getPtrLoop, eval]
  | .str _, _ :: _, _, _ => by simp [Folly.getPtrLoop, eval]

/-! ## RFC 7396: `merge_patch` is MergePatch -/


theorem lookup_isSome_assign {N : Type} (k : List Char) (y : Value N) :
    ∀ ms : List (List Char × Value N), (lookup k ms).isSome → Folly.assign k y ms = setMember k y ms
  | [], h => by simp [lookup] at h
  | (k', v') :: ms, h => by
    by_cases hk : k' = k
    · subst hk; simp [Folly.assign, setMember]
    · simp only [lookup, hk, ite_false] at h
      simp [Folly.assign, setMember, hk, lookup_isSome_assign k y ms h]

theorem assign_append_absent {N : Type} (k : List Char) (x y : Value N) :
    ∀ ms : List (List Char × Value N), lookup k ms = none →
      Folly.assign k y (ms ++ [(k, x)]) = setMember k y ms
  | [], _ => by simp [Folly.assign, setMember]
  | (k', v') :: ms, h => by
    by_cases hk : k' = k
    · subst hk; simp [lookup] at h
    · simp only [lookup, hk, ite_false] at h
      simp [Folly.assign, setMember, hk, assign_append_absent k x y ms h]

theorem lookup_append_absent {N : Type} (k : List Char) (x : Value N) :
    ∀ ms : List (List Char × Value N), lookup k ms = none → lookup k (ms ++ [(k, x)]) = some x
  | [], _ => by simp [lookup]
  | (k', v') :: ms, h => by
    by_cases hk : k' = k
    · subst hk; simp [lookup] at h
    · simp only [lookup, hk, ite_false] at h
      simp [lookup, hk, lookup_append_absent k x ms h]

theorem eraseKey_eq {N : Type} (k : List Char) :
    ∀ ms : List (List Char × Value N), Folly.eraseKey k ms = removeMember k ms
  | [] => rfl
  | (k', v') :: ms => by simp [Folly.eraseKey, removeMember, eraseKey_eq k ms]

mutual
/-- The merge-patch model equals the specification's MergePatch on every pair
of association lists. A `dynamic` object is a map, so only values with
distinct names are representable; see `mergePatch_rfc`. -/
theorem mergePatch_eq {N : Type} (t : Value N) : ∀ p : Value N, Folly.mergePatch t p = Spec.MergePatch.mergePatch t p
  | .obj ps => by
    simp only [Folly.mergePatch, Spec.MergePatch.mergePatch]
    rw [mergeLoop_eq]
    cases t <;> rfl
  | .null => rfl
  | .bool _ => rfl
  | .num _ => rfl
  | .str _ => rfl
  | .arr _ => rfl
theorem mergeLoop_eq {N : Type} (ms : List (List Char × Value N)) :
    ∀ ps : List (List Char × Value N), Folly.mergeLoop ms ps = mergeMembers ms ps
  | [] => rfl
  | (k, v) :: ps => by
    cases v with
    | null => simp only [Folly.mergeLoop, mergeMembers, eraseKey_eq]; exact mergeLoop_eq _ ps
    | obj qs =>
      simp only [Folly.mergeLoop, mergeMembers]
      cases hl : lookup k ms with
      | some x =>
        simp only [hl, Option.isSome_some, ite_true, Option.getD_some]
        rw [lookup_isSome_assign k _ ms (by simp [hl]), mergePatch_eq x (.obj qs)]
        exact mergeLoop_eq _ ps
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Option.getD_none]
        rw [lookup_append_absent k _ ms hl, Option.getD_some, assign_append_absent k _ _ ms hl,
          mergePatch_eq .null (.obj qs)]
        exact mergeLoop_eq _ ps
    | bool b | num b | str b | arr b =>
      simp only [Folly.mergeLoop, mergeMembers]
      cases hl : lookup k ms with
      | some x =>
        simp only [hl, Option.isSome_some, ite_true, Option.getD_some]
        rw [lookup_isSome_assign k _ ms (by simp [hl])]
        exact mergeLoop_eq _ ps
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Option.getD_none]
        rw [lookup_append_absent k _ ms hl, Option.getD_some, assign_append_absent k _ _ ms hl]
        exact mergeLoop_eq _ ps
end

/-- On values a `dynamic` holds (objects with distinct names),
`dynamic::merge_patch` computes RFC 7396 MergePatch. The two sides are equal
association lists, so they are equal as maps whatever the key order; on
repeated names, which RFC 7396 leaves undefined, both take the first member. -/
theorem mergePatch_rfc {N : Type} (t p : Value N) (_ht : Spec.Pointer.distinctNames t = true)
    (_hp : Spec.Pointer.distinctNames p = true) :
    Folly.mergePatch t p = Spec.MergePatch.mergePatch t p :=
  mergePatch_eq t p

/-! ## RFC 8259 §7, §10: `escapeString` writes a string the reader returns exactly -/

theorem stringBody_escapeChar (c : Char) (rest : List Char) :
    Spec.stringBody (Folly.escapeChar c ++ rest) = Spec.consChar c (Spec.stringBody rest) := by
  unfold Folly.escapeChar
  by_cases hq : c = '"'
  · subst hq; simp [Spec.stringBody_short, Spec.shortEscape]
  by_cases hb : c = '\\'
  · subst hb; simp [Spec.stringBody_short, Spec.shortEscape]
  by_cases hc : c.toNat < 0x20
  · simp only [hq, hb, hc, ite_false, ite_true]
    by_cases h8 : c = '\x08'
    · subst h8; simp [Spec.stringBody_short, Spec.shortEscape]
    by_cases h12 : c = '\x0C'
    · subst h12; simp [Spec.stringBody_short, Spec.shortEscape]
    by_cases hn : c = '\n'
    · subst hn; simp [Spec.stringBody_short, Spec.shortEscape]
    by_cases hr : c = '\r'
    · subst hr; simp [Spec.stringBody_short, Spec.shortEscape]
    by_cases ht : c = '\t'
    · subst ht; simp [Spec.stringBody_short, Spec.shortEscape]
    simp only [h8, h12, hn, hr, ht, ite_false, List.cons_append, List.nil_append]
    have hu : Spec.isHigh c.toNat = false := by simp [Spec.isHigh]; omega
    have hl : Spec.isLow c.toNat = false := by simp [Spec.isLow]; omega
    rw [Spec.stringBody_bmp _ _ _ _ _ _ (Spec.hex4_control c hc) hu hl, Char.ofNat_toNat]
  · simp only [hq, hb, hc, ite_false, List.cons_append, List.nil_append]
    have hun : Spec.isUnescaped c = true := by simp [Spec.isUnescaped, hq, hb]; omega
    exact Spec.stringBody_unescaped c rest hun

/-- Every string `escapeString` writes (default options) is a §7 string token
that reads back as exactly the input characters. -/
theorem escapeString_roundTrip (s r : List Char) :
    Spec.stringBody ((Folly.escapeString s).tail ++ r) = some (s, r) := by
  simp only [Folly.escapeString, List.tail_cons, List.append_assoc, List.cons_append, List.nil_append]
  induction s with
  | nil => simp [Spec.stringBody_quote]
  | cons c s ih =>
    rw [List.flatMap_cons, List.append_assoc, stringBody_escapeChar, ih]
    rfl

end Rfc8259Json.FollyRelation
