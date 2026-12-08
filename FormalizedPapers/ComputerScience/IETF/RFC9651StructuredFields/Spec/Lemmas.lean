/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Spec.Parse

/-! Facts about the parsing algorithm reused by the implementation relations, and the fact that
every Parameters and Dictionary that parsing yields has unique keys (`parseList_uniqueKeys`,
`parseDict_uniqueKeys`, `parseItemField_uniqueKeys`). -/

namespace StructuredFields.Spec

theorem uint8_forall {p : UInt8 → Prop} (h : ∀ n : Nat, n < 256 → p (UInt8.ofNat n)) :
    ∀ c, p c := by
  intro c
  have := h c.toNat (UInt8.toNat_lt_size c)
  simpa [UInt8.ofNat_toNat] using this


/-- Invariant of Section 4.2.4 step 7: `input_number` only grows, a `.` enters it when the type
becomes decimal, and the length checks keep it at most 16 characters. -/
theorem spec_numberLoop_inv (s acc : Bytes) (dec : Bool) (num rest : Bytes) (dec' : Bool)
    (h : numberLoop s acc dec = some (num, dec', rest)) :
    ∃ t, num = acc ++ t ∧ (dec' = true → dec = true ∨ (0x2e : UInt8) ∈ t) ∧
      (acc.length ≤ 16 → num.length ≤ 16) := by
  induction s generalizing acc dec with
  | nil =>
    simp [numberLoop] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨[], by simp, by simp, by simp⟩
  | cons c r ih =>
    simp only [numberLoop] at h
    split at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · obtain ⟨t, ht, hd, hl⟩ := ih _ _ h
          refine ⟨c :: t, by simp [ht], ?_, ?_⟩
          · intro hd'
            rcases hd hd' with h1 | h1
            · exact Or.inl h1
            · exact Or.inr (List.mem_cons_of_mem _ h1)
          · intro _
            apply hl
            cases dec <;> simp_all <;> omega
    · split at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · obtain ⟨t, ht, _, hl⟩ := ih _ _ h
            refine ⟨c :: t, by simp [ht], ?_, ?_⟩
            · intro _
              right
              simp_all
            · intro _
              apply hl
              simp_all
      · simp at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨[], by simp, fun hd => Or.inl hd, fun h => h⟩

theorem fraction_nonempty (l : Bytes) (hmem : (0x2e : UInt8) ∈ l)
    (hlast : l.getLast? ≠ some 0x2e) : (l.dropWhile (· != 0x2e)).drop 1 ≠ [] := by
  induction l with
  | nil => simp at hmem
  | cons c r ih =>
    by_cases hc : c = 0x2e
    · subst hc
      simp only [List.dropWhile_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        List.drop_succ_cons, List.drop_zero, ne_eq]
      intro hr
      subst hr
      simp at hlast
    · have hmem' : (0x2e : UInt8) ∈ r := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h.symm hc
        · exact h
      have hr : r ≠ [] := by intro h; subst h; simp at hmem'
      have hlast' : r.getLast? ≠ some 0x2e := by
        rw [List.getLast?_cons] at hlast
        cases hr' : r.getLast? with
        | none => simp
        | some x => simp_all
      simp only [List.dropWhile_cons, bne_iff_ne, ne_eq, hc, not_false_eq_true, ↓reduceIte]
      exact ih hmem' hlast'


theorem digit_ne_dot : ∀ c, StructuredFields.isDigit c = true → (c != 0x2e) = true :=
  uint8_forall (by decide +kernel)

theorem takeWhile_length_le (p : UInt8 → Bool) (l : Bytes) : (l.takeWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons c r ih => simp only [List.takeWhile_cons]; split <;> simp <;> omega


theorem spanP_colon (s : Bytes) :
    (spanP (· != 0x3a) s).2 = [] ∨ ∃ r, (spanP (· != 0x3a) s).2 = 0x3a :: r := by
  induction s with
  | nil => simp [spanP]
  | cons c r ih =>
    simp only [spanP]
    by_cases hc : c = 0x3a
    · subst hc; simp
    · have h2 : (c != 0x3a) = true := by simp [hc]
      simp only [h2, ↓reduceIte]
      exact ih


theorem spec_listLoop_rest (cfg : Config) :
    ∀ (n : Nat) (s : Bytes) (acc l : SFList) (r : Bytes), listLoop cfg n s acc = some (l, r) → r = []
  | 0, _, _, _, _, h => by simp [listLoop] at h
  | n + 1, [], _, _, _, h => by simp [listLoop] at h; exact h.2
  | n + 1, c :: s, acc, l, r, h => by
    simp only [listLoop] at h
    split at h
    · simp at h
    · split at h
      · simp at h; exact h.2
      · split at h
        · simp at h
        · split at h
          · simp at h
          · exact spec_listLoop_rest cfg n _ _ l r h

theorem spec_dictLoop_rest (cfg : Config) :
    ∀ (n : Nat) (s : Bytes) (acc d : Dict) (r : Bytes), dictLoop cfg n s acc = some (d, r) → r = []
  | 0, _, _, _, _, h => by simp [dictLoop] at h
  | n + 1, [], _, _, _, h => by simp [dictLoop] at h; exact h.2
  | n + 1, c :: s, acc, d, r, h => by
    simp only [dictLoop] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h; exact h.2
        · split at h
          · simp at h
          · split at h
            · simp at h
            · exact spec_dictLoop_rest cfg n _ _ d r h


/-! ## Parsing yields unique keys (Sections 3.1.2, 3.2) -/

theorem paramsLoop_keysUnique (cfg : Config) :
    ∀ (n : Nat) (s : Bytes) (acc ps : Params) (r : Bytes), KeysUnique acc →
      paramsLoop cfg n s acc = some (ps, r) → KeysUnique ps
  | 0, _, _, _, _, _, h => by simp [paramsLoop] at h
  | n + 1, s, acc, ps, r, hacc, h => by
    simp only [paramsLoop] at h
    split at h
    · simp at h; exact h.1 ▸ hacc
    · split at h
      · simp at h; exact h.1 ▸ hacc
      · split at h
        · simp at h
        · split at h
          · split at h
            · simp at h
            · exact paramsLoop_keysUnique cfg n _ _ ps r (setKey_keysUnique _ _ _ hacc) h
          · exact paramsLoop_keysUnique cfg n _ _ ps r (setKey_keysUnique _ _ _ hacc) h

theorem parseParams_keysUnique (cfg : Config) (s : Bytes) (ps : Params) (r : Bytes)
    (h : parseParams cfg s = some (ps, r)) : KeysUnique ps :=
  paramsLoop_keysUnique cfg _ _ _ ps r KeysUnique.nil h

theorem parseItem_uniqueKeys (cfg : Config) (s : Bytes) (i : Item) (r : Bytes)
    (h : parseItem cfg s = some (i, r)) : i.UniqueKeys := by
  unfold parseItem at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · next hp =>
      simp at h
      rw [← h.1]
      exact parseParams_keysUnique cfg _ _ _ hp

theorem innerLoop_uniqueKeys (cfg : Config) :
    ∀ (n : Nat) (s : Bytes) (acc : List Item) (m : Member) (r : Bytes), (∀ i ∈ acc, i.UniqueKeys) →
      innerLoop cfg n s acc = some (m, r) → m.UniqueKeys
  | 0, _, _, _, _, _, h => by simp [innerLoop] at h
  | n + 1, s, acc, m, r, hacc, h => by
    simp only [innerLoop] at h
    split at h
    · simp at h
    · split at h
      · split at h
        · simp at h
        · next hp =>
          simp at h
          rw [← h.1]
          exact ⟨hacc, parseParams_keysUnique cfg _ _ _ hp⟩
      · split at h
        · simp at h
        · next it r' hit =>
          split at h
          · split at h
            · refine innerLoop_uniqueKeys cfg n _ _ m r ?_ h
              intro i hi
              rcases List.mem_append.mp hi with hi | hi
              · exact hacc i hi
              · simp at hi; rw [hi]; exact parseItem_uniqueKeys cfg _ _ _ hit
            · simp at h
          · simp at h

theorem parseMember_uniqueKeys (cfg : Config) (s : Bytes) (m : Member) (r : Bytes)
    (h : parseMember cfg s = some (m, r)) : m.UniqueKeys := by
  unfold parseMember at h
  split at h
  · unfold parseInnerList at h
    split at h
    · simp at h
    · exact innerLoop_uniqueKeys cfg _ _ _ m r (fun _ hi => absurd hi List.not_mem_nil) h
  · split at h
    · simp at h
    · next hi =>
      simp at h
      rw [← h.1]
      exact parseItem_uniqueKeys cfg _ _ _ hi

theorem listLoop_uniqueKeys (cfg : Config) :
    ∀ (n : Nat) (s : Bytes) (acc l : SFList) (r : Bytes), SFList.UniqueKeys acc →
      listLoop cfg n s acc = some (l, r) → SFList.UniqueKeys l
  | 0, _, _, _, _, _, h => by simp [listLoop] at h
  | n + 1, s, acc, l, r, hacc, h => by
    simp only [listLoop] at h
    split at h
    · simp at h; exact h.1 ▸ hacc
    · split at h
      · simp at h
      · next m r' hm =>
        have hacc' : SFList.UniqueKeys (acc ++ [m]) := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hacc x hx
          · simp at hx; rw [hx]; exact parseMember_uniqueKeys cfg _ _ _ hm
        split at h
        · simp at h; exact h.1 ▸ hacc'
        · split at h
          · simp at h
          · split at h
            · simp at h
            · exact listLoop_uniqueKeys cfg n _ _ l r hacc' h

theorem dictMember_uniqueKeys (cfg : Config) (s : Bytes) (m : Member) (r : Bytes)
    (h : dictMember cfg s = some (m, r)) : m.UniqueKeys := by
  unfold dictMember at h
  split at h
  · exact parseMember_uniqueKeys cfg _ _ _ h
  · split at h
    · simp at h
    · next hp =>
      simp at h
      rw [← h.1]
      exact parseParams_keysUnique cfg _ _ _ hp

theorem dictLoop_uniqueKeys (cfg : Config) :
    ∀ (n : Nat) (s : Bytes) (acc d : Dict) (r : Bytes), Dict.UniqueKeys acc →
      dictLoop cfg n s acc = some (d, r) → Dict.UniqueKeys d
  | 0, _, _, _, _, _, h => by simp [dictLoop] at h
  | n + 1, s, acc, d, r, hacc, h => by
    simp only [dictLoop] at h
    split at h
    · simp at h; exact h.1 ▸ hacc
    · split at h
      · simp at h
      · next k _ _ =>
        split at h
        · simp at h
        · next m _ hm =>
          have hacc' := hacc.setKey (k := k) (dictMember_uniqueKeys cfg _ _ _ hm)
          split at h
          · simp at h; exact h.1 ▸ hacc'
          · split at h
            · simp at h
            · split at h
              · simp at h
              · exact dictLoop_uniqueKeys cfg n _ _ d r hacc' h

/-- `finish` returns a value only from a successful parse. -/
theorem finish_some {α : Type} {x : Option (α × Bytes)} {v : α} (h : finish x = some v) :
    ∃ r, x = some (v, r) := by
  unfold finish at h
  split at h
  · split at h
    · simp at h; exact ⟨_, by rw [h]⟩
    · simp at h
  · simp at h

/-- Every Parameters in a List that Section 4.2 parses has unique keys (Section 3.1.2), because
Section 4.2.3.2 step 2.7 overwrites a repeated key. -/
theorem parseList_uniqueKeys (cfg : Config) (s : Bytes) (l : SFList)
    (h : parseList cfg s = some l) :
    SFList.UniqueKeys l := by
  unfold parseList at h
  split at h
  · simp at h
  · obtain ⟨r, hr⟩ := finish_some h
    exact listLoop_uniqueKeys cfg _ _ _ l r (fun _ hm => absurd hm List.not_mem_nil) hr

/-- A Dictionary that Section 4.2 parses has unique keys (Section 3.2), because Section 4.2.2
step 2.4 overwrites a repeated key, and so does every Parameters in it. -/
theorem parseDict_uniqueKeys (cfg : Config) (s : Bytes) (d : Dict)
    (h : parseDict cfg s = some d) :
    Dict.UniqueKeys d := by
  unfold parseDict at h
  split at h
  · simp at h
  · obtain ⟨r, hr⟩ := finish_some h
    exact dictLoop_uniqueKeys cfg _ _ _ d r ⟨KeysUnique.nil, fun _ hm => absurd hm List.not_mem_nil⟩ hr

/-- The Parameters of an Item that Section 4.2 parses have unique keys (Section 3.1.2). -/
theorem parseItemField_uniqueKeys (cfg : Config) (s : Bytes) (i : Item)
    (h : parseItemField cfg s = some i) :
    i.UniqueKeys := by
  unfold parseItemField at h
  split at h
  · simp at h
  · obtain ⟨r, hr⟩ := finish_some h
    exact parseItem_uniqueKeys cfg _ _ r hr

end StructuredFields.Spec
