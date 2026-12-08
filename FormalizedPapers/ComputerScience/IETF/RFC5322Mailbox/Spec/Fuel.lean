/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5322Mailbox.Spec.Mailbox

/-!
# Fuel adequacy of the mailbox-list parser

For the fueled parsers of `Spec.Mailbox` that consume input: a length lemma (`*_length`: what is left is no longer
than the input, and strictly shorter for the loops that must consume) and a step lemma (`*_step`:
on an input shorter than the fuel, one more unit of fuel changes nothing). `mailboxListTail` only accumulates, so it has a step lemma and no length lemma. They combine into
`mailboxListN_fuel`: any fuel above the input length gives `mailboxList`'s result.
-/

namespace Rfc5322

theorem dropWhile_length_le (p : Char → Bool) (s : List Char) :
    (s.dropWhile p).length ≤ s.length := (List.dropWhile_suffix p).length_le

theorem fws_length_le (s : List Char) : (fws s).length ≤ s.length := by
  unfold fws
  have h1 := dropWhile_length_le isWsp s
  dsimp only
  split
  · rename_i w r heq
    split
    · have := dropWhile_length_le isWsp r
      simp_all; omega
    · exact h1
  · exact h1

theorem fws_cons {s r : List Char} {c : Char} (h : fws s = c :: r) : r.length < s.length := by
  have := fws_length_le s; rw [h] at this; simp at this; omega

theorem commentTail_length : ∀ (n d : Nat) (s r : List Char),
    commentTail n d s = some r → r.length < s.length := by
  intro n
  induction n with
  | zero => intro d s r h; simp [commentTail] at h
  | succ n ih =>
    intro d s r h
    simp only [commentTail] at h
    split at h
    · rename_i r0 hf
      have := fws_cons hf
      split at h
      · cases h; omega
      · have := ih _ _ _ h; omega
    · rename_i r0 hf; have := fws_cons hf; have := ih _ _ _ h; omega
    · rename_i c r0 hf
      have := fws_cons hf
      split at h
      · have := ih _ _ _ h; simp only [List.length_cons] at *; omega
      · cases h
    · rename_i c r0 _ _ _ hf
      have := fws_cons hf
      split at h
      · have := ih _ _ _ h; omega
      · cases h
    · cases h

theorem commentTail_step : ∀ (n d : Nat) (s : List Char),
    s.length < n → commentTail n d s = commentTail (n + 1) d s := by
  intro n
  induction n with
  | zero => intro d s h; omega
  | succ n ih =>
    intro d s hs
    rw [commentTail, commentTail]
    split
    · rename_i r0 hf
      have := fws_cons hf
      split
      · rfl
      · exact ih _ _ (by omega)
    · rename_i r0 hf; have := fws_cons hf; exact ih _ _ (by omega)
    · rename_i c r0 hf
      have := fws_cons hf
      split
      · exact ih _ _ (by simp at this; omega)
      · rfl
    · rename_i c r0 _ _ _ hf
      have := fws_cons hf
      split
      · exact ih _ _ (by omega)
      · rfl
    · rfl


theorem cfws_length : ∀ (n : Nat) (s r : List Char), cfws n s = some r → r.length ≤ s.length := by
  intro n
  induction n with
  | zero => intro s r h; simp [cfws] at h
  | succ n ih =>
    intro s r h
    simp only [cfws] at h
    split at h
    · rename_i r0 hf
      have := fws_cons hf
      split at h
      · rename_i r' hc
        have := commentTail_length _ _ _ _ hc
        have := ih _ _ h; omega
      · cases h
    · rename_i s1 _ ; cases h; exact fws_length_le s

theorem cfws_step : ∀ (n : Nat) (s : List Char), s.length < n → cfws n s = cfws (n + 1) s := by
  intro n
  induction n with
  | zero => intro s h; omega
  | succ n ih =>
    intro s hs
    rw [cfws, cfws]
    split
    · rename_i r0 hf
      have := fws_cons hf
      rw [← commentTail_step n 1 r0 (by omega)]
      split
      · rename_i r' hc
        have := commentTail_length _ _ _ _ hc
        exact ih _ (by omega)
      · rfl
    · rfl

theorem quotedTail_length : ∀ (n : Nat) (s r : List Char),
    quotedTail n s = some r → r.length < s.length := by
  intro n
  induction n with
  | zero => intro s r h; simp [quotedTail] at h
  | succ n ih =>
    intro s r h
    simp only [quotedTail] at h
    split at h
    · rename_i r0 hf; have := fws_cons hf; cases h; omega
    · rename_i c r0 hf
      have := fws_cons hf
      split at h
      · have := ih _ _ h; simp only [List.length_cons] at *; omega
      · cases h
    · rename_i c r0 _ _ hf
      have := fws_cons hf
      split at h
      · have := ih _ _ h; omega
      · cases h
    · cases h

theorem quotedTail_step : ∀ (n : Nat) (s : List Char),
    s.length < n → quotedTail n s = quotedTail (n + 1) s := by
  intro n
  induction n with
  | zero => intro s h; omega
  | succ n ih =>
    intro s hs
    rw [quotedTail, quotedTail]
    split
    · rfl
    · rename_i c r0 hf
      have := fws_cons hf
      split
      · exact ih _ (by simp only [List.length_cons] at *; omega)
      · rfl
    · rename_i c r0 _ _ hf
      have := fws_cons hf
      split
      · exact ih _ (by omega)
      · rfl
    · rfl

theorem literalTail_length : ∀ (n : Nat) (acc s t r : List Char),
    literalTail n acc s = some (t, r) → r.length < s.length := by
  intro n
  induction n with
  | zero => intro acc s t r h; simp [literalTail] at h
  | succ n ih =>
    intro acc s t r h
    simp only [literalTail] at h
    split at h
    · rename_i r0 hf; have := fws_cons hf; cases h; omega
    · rename_i c r0 _ hf
      have := fws_cons hf
      split at h
      · have := ih _ _ _ _ h; omega
      · cases h
    · cases h

theorem literalTail_step : ∀ (n : Nat) (acc s : List Char),
    s.length < n → literalTail n acc s = literalTail (n + 1) acc s := by
  intro n
  induction n with
  | zero => intro acc s h; omega
  | succ n ih =>
    intro acc s hs
    rw [literalTail, literalTail]
    split
    · rfl
    · rename_i c r0 _ hf
      have := fws_cons hf
      split
      · exact ih _ _ (by omega)
      · rfl
    · rfl

theorem dotAtomText_length : ∀ (n : Nat) (acc s t r : List Char),
    dotAtomText n acc s = some (t, r) → r.length ≤ s.length := by
  intro n
  induction n with
  | zero => intro acc s t r h; simp [dotAtomText] at h
  | succ n ih =>
    intro acc s t r h
    simp only [dotAtomText] at h
    split at h
    · rename_i c r0
      split at h
      · have := ih _ _ _ _ h; simp only [List.length_cons]; omega
      · split at h
        · have := ih _ _ _ _ h; simp only [List.length_cons]; omega
        · split at h
          · cases h
          · cases h; exact Nat.le_refl _
    · split at h
      · cases h
      · cases h; exact Nat.le_refl _

theorem dotAtomText_step : ∀ (n : Nat) (acc s : List Char),
    s.length < n → dotAtomText n acc s = dotAtomText (n + 1) acc s := by
  intro n
  induction n with
  | zero => intro acc s h; omega
  | succ n ih =>
    intro acc s hs
    cases s with
    | nil => simp only [dotAtomText]
    | cons c r0 =>
      simp only [List.length_cons] at hs
      simp only [dotAtomText]
      split
      · exact ih _ _ (by omega)
      · split
        · exact ih _ _ (by omega)
        · rfl

theorem dotAtomBody_length (n : Nat) (s t r : List Char) (h : dotAtomBody n s = some (t, r)) :
    r.length ≤ s.length := by
  simp only [dotAtomBody, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨⟨t', s2⟩, h2, s3, h3, he⟩ := h
  cases he
  have := dotAtomText_length _ _ _ _ _ h2
  have := cfws_length _ _ _ h3
  simp only at *; omega

theorem dotAtomBody_step (n : Nat) (s : List Char) (hs : s.length < n) :
    dotAtomBody n s = dotAtomBody (n + 1) s := by
  unfold dotAtomBody
  rw [dotAtomText_step n [] s hs]
  cases h2 : dotAtomText (n + 1) [] s with
  | none => rfl
  | some p =>
    obtain ⟨t, s2⟩ := p
    have l2 := dotAtomText_length _ _ _ _ _ h2
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [cfws_step n s2 (by omega)]

theorem dotAtom_length (n : Nat) (s t r : List Char) (h : dotAtom n s = some (t, r)) :
    r.length ≤ s.length := by
  simp only [dotAtom, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨s1, h1, h⟩ := h
  have := cfws_length _ _ _ h1
  have := dotAtomBody_length _ _ _ _ h
  omega

theorem dotAtom_step (n : Nat) (s : List Char) (hs : s.length < n) :
    dotAtom n s = dotAtom (n + 1) s := by
  unfold dotAtom
  rw [cfws_step n s hs]
  cases h1 : cfws (n + 1) s with
  | none => rfl
  | some s1 =>
    have l1 := cfws_length _ _ _ h1
    simp only [Option.bind_eq_bind, Option.bind_some]
    exact dotAtomBody_step n s1 (by omega)

theorem quotedBody_length (n : Nat) (s r : List Char) (h : quotedBody n s = some r) :
    r.length < s.length := by
  unfold quotedBody at h
  split at h
  · rename_i r0
    obtain ⟨s2, h2, h3⟩ := Option.bind_eq_some_iff.mp h
    have := quotedTail_length _ _ _ h2
    have := cfws_length _ _ _ h3
    simp only [List.length_cons]; omega
  · cases h

theorem quotedBody_step (n : Nat) (s : List Char) (hs : s.length < n) :
    quotedBody n s = quotedBody (n + 1) s := by
  unfold quotedBody
  split
  · rename_i r0
    simp only [List.length_cons] at hs
    rw [quotedTail_step n r0 (by omega)]
    cases h2 : quotedTail (n + 1) r0 with
    | none => rfl
    | some s2 =>
      have := quotedTail_length _ _ _ h2
      simp only [Option.bind_eq_bind, Option.bind_some]
      exact cfws_step n s2 (by omega)
  · rfl

theorem quotedString_length (n : Nat) (s r : List Char) (h : quotedString n s = some r) :
    r.length < s.length := by
  simp only [quotedString, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨s1, h1, h⟩ := h
  have := cfws_length _ _ _ h1
  have := quotedBody_length _ _ _ h
  omega

theorem quotedString_step (n : Nat) (s : List Char) (hs : s.length < n) :
    quotedString n s = quotedString (n + 1) s := by
  unfold quotedString
  rw [cfws_step n s hs]
  cases h1 : cfws (n + 1) s with
  | none => rfl
  | some s1 =>
    have l1 := cfws_length _ _ _ h1
    simp only [Option.bind_eq_bind, Option.bind_some]
    exact quotedBody_step n s1 (by omega)

theorem word_length (n : Nat) (s r : List Char) (h : word n s = some r) :
    r.length < s.length := by
  simp only [word, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨s1, h1, h⟩ := h
  have := cfws_length _ _ _ h1
  split at h
  · have := quotedBody_length _ _ _ h; omega
  · rename_i c r _
    split at h
    · have := cfws_length _ _ _ h
      have := dropWhile_length_le isAtext r
      simp only [List.length_cons] at *; omega
    · cases h
  · cases h

theorem word_step (n : Nat) (s : List Char) (hs : s.length < n) :
    word n s = word (n + 1) s := by
  unfold word
  rw [cfws_step n s hs]
  cases h1 : cfws (n + 1) s with
  | none => rfl
  | some s1 =>
    have l1 := cfws_length _ _ _ h1
    simp only [Option.bind_eq_bind, Option.bind_some]
    split
    · exact quotedBody_step n _ (by omega)
    · rename_i c r _
      have := dropWhile_length_le isAtext r
      simp only [List.length_cons] at l1
      split
      · exact cfws_step n _ (by omega)
      · rfl
    · rfl

theorem phraseTail_length : ∀ (n : Nat) (s : List Char), (phraseTail n s).length ≤ s.length := by
  intro n
  induction n with
  | zero => intro s; exact Nat.le_refl _
  | succ n ih =>
    intro s
    simp only [phraseTail]
    split
    · rename_i r hw
      have := word_length _ _ _ hw
      have := ih r; omega
    · exact Nat.le_refl _

theorem phraseTail_step : ∀ (n : Nat) (s : List Char),
    s.length < n → phraseTail n s = phraseTail (n + 1) s := by
  intro n
  induction n with
  | zero => intro s h; omega
  | succ n ih =>
    intro s hs
    rw [phraseTail, phraseTail, ← word_step (n + 1) s hs]
    split
    · rename_i r hw
      have := word_length _ _ _ hw
      exact ih r (by omega)
    · rfl

theorem phrase_length (n : Nat) (s r : List Char) (h : phrase n s = some r) :
    r.length ≤ s.length := by
  simp only [phrase, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨r0, h0, rfl⟩ := h
  have := word_length _ _ _ h0
  have := phraseTail_length n r0
  omega

theorem phrase_step (n : Nat) (s : List Char) (hs : s.length < n) :
    phrase n s = phrase (n + 1) s := by
  unfold phrase
  rw [word_step n s hs]
  cases h1 : word (n + 1) s with
  | none => rfl
  | some r0 =>
    have := word_length _ _ _ h1
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [phraseTail_step n r0 (by omega)]

theorem domain_length (n : Nat) (s : List Char) (d : Domain) (r : List Char)
    (h : domain n s = some (d, r)) : r.length ≤ s.length := by
  simp only [domain, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨s1, h1, h⟩ := h
  have := cfws_length _ _ _ h1
  split at h
  · rename_i r0
    obtain ⟨⟨t, s2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s3, h3, he⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    have := literalTail_length _ _ _ _ _ h2
    have := cfws_length _ _ _ h3
    simp only [List.length_cons] at *; omega
  · obtain ⟨⟨t, s2⟩, h2, he⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    have := dotAtomBody_length _ _ _ _ h2
    omega

theorem domain_step (n : Nat) (s : List Char) (hs : s.length < n) :
    domain n s = domain (n + 1) s := by
  unfold domain
  rw [cfws_step n s hs]
  cases h1 : cfws (n + 1) s with
  | none => rfl
  | some s1 =>
    have l1 := cfws_length _ _ _ h1
    simp only [Option.bind_eq_bind, Option.bind_some]
    split
    · rename_i r0
      simp only [List.length_cons] at l1
      rw [literalTail_step n [] r0 (by omega)]
      cases h2 : literalTail (n + 1) [] r0 with
      | none => rfl
      | some p =>
        obtain ⟨t, s2⟩ := p
        have := literalTail_length _ _ _ _ _ h2
        simp only [Option.bind_some]
        rw [cfws_step n s2 (by omega)]
    · rw [dotAtomBody_step n s1 (by omega)]

theorem localPart_length (n : Nat) (s r : List Char) (h : localPart n s = some r) :
    r.length ≤ s.length := by
  unfold localPart at h
  split at h
  · rename_i t r0 hd
    cases h
    exact dotAtom_length _ _ _ _ hd
  · exact Nat.le_of_lt (quotedString_length _ _ _ h)

theorem localPart_step (n : Nat) (s : List Char) (hs : s.length < n) :
    localPart n s = localPart (n + 1) s := by
  unfold localPart
  rw [dotAtom_step n s hs, quotedString_step n s hs]

theorem addrSpec_length (n : Nat) (s : List Char) (d : Domain) (r : List Char)
    (h : addrSpec n s = some (d, r)) : r.length ≤ s.length := by
  simp only [addrSpec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨s1, h1, h⟩ := h
  have := localPart_length _ _ _ h1
  split at h
  · rename_i r0
    have := domain_length _ _ _ _ h
    simp only [List.length_cons] at *; omega
  · cases h

theorem addrSpec_step (n : Nat) (s : List Char) (hs : s.length < n) :
    addrSpec n s = addrSpec (n + 1) s := by
  unfold addrSpec
  rw [localPart_step n s hs]
  cases h1 : localPart (n + 1) s with
  | none => rfl
  | some s1 =>
    have l1 := localPart_length _ _ _ h1
    simp only [Option.bind_eq_bind, Option.bind_some]
    split
    · simp only [List.length_cons] at l1
      exact domain_step n _ (by omega)
    · rfl

theorem angleAddr_length (n : Nat) (s : List Char) (d : Domain) (r : List Char)
    (h : angleAddr n s = some (d, r)) : r.length ≤ s.length := by
  simp only [angleAddr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨s1, h1, h⟩ := h
  have := cfws_length _ _ _ h1
  split at h
  · rename_i r0
    obtain ⟨⟨d', s2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i r' heq
      subst heq
      have := addrSpec_length _ _ _ _ h2
      obtain ⟨s3, h3, he⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      have := cfws_length _ _ _ h3
      simp only [List.length_cons] at *; omega
    · cases h
  · cases h

theorem angleAddr_step (n : Nat) (s : List Char) (hs : s.length < n) :
    angleAddr n s = angleAddr (n + 1) s := by
  unfold angleAddr
  rw [cfws_step n s hs]
  cases h1 : cfws (n + 1) s with
  | none => rfl
  | some s1 =>
    have l1 := cfws_length _ _ _ h1
    simp only [Option.bind_eq_bind, Option.bind_some]
    split
    · rename_i r0
      simp only [List.length_cons] at l1
      rw [addrSpec_step n r0 (by omega)]
      cases h2 : addrSpec (n + 1) r0 with
      | none => rfl
      | some p =>
        obtain ⟨d, s2⟩ := p
        have := addrSpec_length _ _ _ _ h2
        simp only [Option.bind_some]
        split
        · rename_i r'
          simp only [List.length_cons] at *
          rw [cfws_step n r' (by omega)]
        · rfl
    · rfl

theorem nameAddr_length (n : Nat) (s : List Char) (d : Domain) (r : List Char)
    (h : nameAddr n s = some (d, r)) : r.length ≤ s.length := by
  unfold nameAddr at h
  split at h
  · rename_i r0 hp
    have := phrase_length _ _ _ hp
    split at h
    · rename_i x hx
      cases h
      have := angleAddr_length _ _ _ _ hx; omega
    · exact angleAddr_length _ _ _ _ h
  · exact angleAddr_length _ _ _ _ h

theorem nameAddr_step (n : Nat) (s : List Char) (hs : s.length < n) :
    nameAddr n s = nameAddr (n + 1) s := by
  unfold nameAddr
  rw [phrase_step n s hs, angleAddr_step n s hs]
  cases h1 : phrase (n + 1) s with
  | none => rfl
  | some r0 =>
    have := phrase_length _ _ _ h1
    simp only
    rw [angleAddr_step n r0 (by omega)]

theorem mailbox_length (n : Nat) (s : List Char) (d : Domain) (r : List Char)
    (h : mailbox n s = some (d, r)) : r.length ≤ s.length := by
  unfold mailbox at h
  split at h
  · rename_i x hx; cases h; exact nameAddr_length _ _ _ _ hx
  · exact addrSpec_length _ _ _ _ h

theorem mailbox_step (n : Nat) (s : List Char) (hs : s.length < n) :
    mailbox n s = mailbox (n + 1) s := by
  unfold mailbox
  rw [nameAddr_step n s hs, addrSpec_step n s hs]

theorem mailboxListTail_step : ∀ (n : Nat) (acc : List Domain) (s : List Char),
    s.length < n → mailboxListTail n acc s = mailboxListTail (n + 1) acc s := by
  intro n
  induction n with
  | zero => intro acc s h; omega
  | succ n ih =>
    intro acc s hs
    cases s with
    | nil => simp only [mailboxListTail]
    | cons c r =>
      simp only [List.length_cons] at hs
      conv => lhs; rw [mailboxListTail.eq_def]
      conv => rhs; rw [mailboxListTail.eq_def]
      dsimp only
      split
      · rename_i r0 heq
        injection heq with _ heq
        subst heq
        rw [mailbox_step n r (by omega)]
        cases h1 : mailbox (n + 1) r with
        | none => rfl
        | some p =>
          obtain ⟨d, r'⟩ := p
          have := mailbox_length _ _ _ _ h1
          exact ih _ _ (by omega)
      · rfl

theorem mailboxListN_step (n : Nat) (s : List Char) (hs : s.length < n) :
    mailboxListN n s = mailboxListN (n + 1) s := by
  unfold mailboxListN
  split
  case isFalse => rfl
  rw [mailbox_step n s hs]
  cases h1 : mailbox (n + 1) s with
  | none => rfl
  | some p =>
    obtain ⟨d, r⟩ := p
    have := mailbox_length _ _ _ _ h1
    simp only
    rw [mailboxListTail_step n [d] r (by omega)]

/-- Fuel adequacy: every fuel above the input length gives the result of `mailboxList`, so the
`none` of `mailboxList` is a rejection by the grammar, never exhausted fuel. -/
theorem mailboxListN_fuel (n : Nat) (s : List Char) (hs : s.length < n) :
    mailboxListN n s = mailboxList s := by
  unfold mailboxList
  obtain ⟨k, rfl⟩ : ∃ k, n = s.length + 1 + k := ⟨n - (s.length + 1), by omega⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, ← mailboxListN_step _ s (by omega), ih (by omega)]

/-- Every value `mailboxList` accepts satisfies the §3.2.2 rule on WSP-only folded lines. -/
theorem noWspOnlyLine_of_mailboxList {s : List Char} {ds : List Domain}
    (h : mailboxList s = some ds) : noWspOnlyLine false s = true := by
  unfold mailboxList mailboxListN at h
  split at h
  · assumption
  · cases h

end Rfc5322
