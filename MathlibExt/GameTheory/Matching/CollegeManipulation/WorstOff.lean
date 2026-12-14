/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.CollegeManipulation.StudentOptimal

/-!
# Colleges are worst off at the student-optimal stable matching

In a college-admissions market with responsive preferences, every college weakly prefers its set
of students in any stable matching to its set in a stable matching that every student weakly
prefers to every stable matching; in particular, the outcome of the student-optimal stable
mechanism is every college's least preferred stable matching (`not_lt_roster_of_isStable`).

## Main results

* `not_lt_roster_of_isStable`: colleges are worst off at the student-optimal stable matching.

## Implementation notes

A student that a college `c` has in the student-optimal stable matching `μ` but not in a stable
matching `ν` prefers `c` to her college in `ν`, so `c` is full in `ν`, of students it prefers to
her (`card_roster_eq_and_lt_of_studentOptimal`). Then `ν(c)` is ranked at least as high as
`μ(c)` by responsiveness: replace the students of `μ(c)` outside `ν(c)` by students of `ν(c)` one
at a time, then add the others (`ResponsiveMarket.eq_or_lt_of_forall_lt`).

## References

* F. Kojima and P. A. Pathak, *Incentives and stability in large two-sided matching markets*,
  American Economic Review 99(3) (2009), 608–627, Appendix B.1.2.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.CollegeAdmissions

open MathlibExt.Order RuralHospitals Finset

variable {S C : Type*}

namespace ResponsiveMarket

variable [DecidableEq S]

-- A set `B` of acceptable students within the quota is ranked at least as high as a set `A`
-- with at most as many students, when the college prefers each student of `B` outside `A` to
-- each student of `A` outside `B`.
theorem eq_or_lt_of_forall_lt (M : ResponsiveMarket S C) (c : C) {A B : Finset S}
    (hB : B.card ≤ M.quota c) (hAB : A.card ≤ B.card)
    (hacc : ∀ b ∈ B, (M.collegePrefs c).lt (some b) none)
    (hrank : ∀ a ∈ A, a ∉ B → ∀ b ∈ B, b ∉ A → (M.collegePrefs c).lt (some b) (some a)) :
    B = A ∨ (M.setPrefs c).lt B A := by
  obtain ⟨n, hn⟩ : ∃ n, (B \ A).card = n := ⟨_, rfl⟩
  induction n generalizing A with
  | zero =>
    have hBA : B ⊆ A := by rwa [card_eq_zero, sdiff_eq_empty_iff_subset] at hn
    exact Or.inl (eq_of_subset_of_card_le hBA hAB)
  | succ n ih =>
    obtain ⟨b, hb⟩ : (B \ A).Nonempty := by
      rw [← card_pos, hn]
      exact Nat.succ_pos n
    rw [mem_sdiff] at hb
    by_cases hAsub : A ⊆ B
    · -- Add `b` to `A`.
      have hAB' : A ⊂ B := ssubset_of_subset_of_ne hAsub fun e => hb.2 (e ▸ hb.1)
      have hstep : (M.setPrefs c).lt (insert b A) A :=
        (M.insert_lt_iff c A b ((card_lt_card hAB').trans_le hB) hb.2).2 (hacc b hb.1)
      have hsd : B \ insert b A = (B \ A).erase b := by
        ext x
        simp only [mem_sdiff, mem_insert, mem_erase, not_or]
        tauto
      have hcard : (insert b A).card ≤ B.card := by
        rw [card_insert_of_notMem hb.2]
        exact card_lt_card hAB'
      have hrank' : ∀ a ∈ insert b A, a ∉ B → ∀ b' ∈ B, b' ∉ insert b A →
          (M.collegePrefs c).lt (some b') (some a) := fun a ha haB => by
        rcases mem_insert.1 ha with rfl | ha
        · exact absurd hb.1 haB
        · exact absurd (hAsub ha) haB
      rcases ih hcard hrank' (by rw [hsd, card_erase_of_mem (mem_sdiff.2 hb), hn]; rfl) with
        h | h
      · exact Or.inr (h ▸ hstep)
      · exact Or.inr ((M.setPrefs c).trans h hstep)
    · -- Replace a student `a` of `A` outside `B` by `b`.
      obtain ⟨a, ha, haB⟩ := not_subset.1 hAsub
      have hb' : b ∉ A.erase a := fun h => hb.2 (mem_of_mem_erase h)
      have hstep : (M.setPrefs c).lt (insert b (A.erase a)) A :=
        (M.replace_lt_iff c A a b (hAB.trans hB) ha hb.2).2 (hrank a ha haB b hb.1 hb.2)
      have hcardA : (insert b (A.erase a)).card = A.card := by
        rw [card_insert_of_notMem hb', card_erase_of_mem ha]
        have := card_pos.2 ⟨a, ha⟩
        omega
      have hsd : B \ insert b (A.erase a) = (B \ A).erase b := by
        ext x
        simp only [mem_sdiff, mem_insert, mem_erase, not_or, not_and]
        constructor
        · rintro ⟨hx, hxb, hxa⟩
          exact ⟨hxb, hx, hxa fun e => haB (e ▸ hx)⟩
        · rintro ⟨hxb, hx, hxA⟩
          exact ⟨hx, hxb, fun _ => hxA⟩
      have hrank' : ∀ a' ∈ insert b (A.erase a), a' ∉ B → ∀ b' ∈ B, b' ∉ insert b (A.erase a) →
          (M.collegePrefs c).lt (some b') (some a') := fun a' ha' ha'B b' hb'B hb'A => by
        rcases mem_insert.1 ha' with rfl | ha'
        · exact absurd hb.1 ha'B
        · refine hrank a' (mem_of_mem_erase ha') ha'B b' hb'B fun hb'A' => hb'A ?_
          refine mem_insert_of_mem (mem_erase.2 ⟨fun e => haB (e ▸ hb'B), hb'A'⟩)
      rcases ih (hcardA ▸ hAB) hrank'
          (by rw [hsd, card_erase_of_mem (mem_sdiff.2 hb), hn]; rfl) with h | h
      · exact Or.inr (h ▸ hstep)
      · exact Or.inr ((M.setPrefs c).trans h hstep)

end ResponsiveMarket

section Core

variable [Fintype S] {q : C → ℕ} {sp : MPrefsSingle S C} {cp : WPrefsSingle S C}

-- A college that has, in the student-optimal stable matching `μ`, a student it does not have in a
-- stable matching `ν` is full in `ν`, of students it prefers to her.
theorem card_roster_eq_and_lt_of_studentOptimal {μ ν : Assignment S C q}
    (hμ : IsStable sp cp μ)
    (hopt : ∀ v : Assignment S C q, IsStable sp cp v → ∀ s, ¬ (sp s).lt (v.assign s) (μ.assign s))
    (hν : IsStable sp cp ν) {c : C} {s : S} (hsμ : s ∈ roster μ.assign c)
    (hsν : s ∉ roster ν.assign c) :
    (roster ν.assign c).card = q c ∧ ∀ t ∈ roster ν.assign c, (cp c).lt (some t) (some s) := by
  have hμs : μ.assign s = some c := mem_roster.1 hsμ
  have hne : ν.assign s ≠ some c := fun h => hsν (mem_roster.2 h)
  have hpref : (sp s).lt (some c) (ν.assign s) := by
    have h := hopt ν hν s
    rw [hμs] at h
    exact ((sp s).total (Ne.symm hne)).resolve_right h
  have hacc : (cp c).lt (some s) none :=
    ((cp c).total (Option.some_ne_none s)).resolve_right (hμ.2.1 s c hμs)
  refine ⟨?_, fun t ht => ?_⟩
  · by_contra hcard
    exact hν.2.2 s c ⟨hpref, Or.inl ⟨lt_of_le_of_ne (ν.capacity c) hcard, hacc⟩⟩
  · have hts : t ≠ s := fun e => hsν (e ▸ ht)
    rcases (cp c).total (fun e => hts (Option.some.inj e)) with h | h
    · exact h
    · exact absurd ⟨hpref, Or.inr ⟨t, mem_roster.1 ht, h⟩⟩ (hν.2.2 s c)

end Core

/-- **Colleges are worst off at the student-optimal stable matching.** Consider a
college-admissions market with lists and quotas `(P, q)` and colleges' preferences `≻_c`
responsive to them. Let `μ*` be a stable matching that every student weakly prefers to every
stable matching. Then every college `c` weakly prefers, under `≻_c`, its set of students `ν(c)` in
any stable matching `ν` to `μ*(c)`. In particular, the outcome of the student-optimal stable
mechanism for `(P, q)` is, for every college, its least preferred stable matching.

Source: F. Kojima and P. A. Pathak, "Incentives and stability in large two-sided matching
markets", American Economic Review 99(3) (2009), 608–627 (read in the published article posted by
MIT Economics, and its online appendix on the American Economic Association site), Appendix
B.1.2, the proof of Lemma 3, which uses this fact and attributes it to Conway in D. E. Knuth,
"Mariages stables et leurs relations avec d'autres problèmes combinatoires", Les Presses de
l'Université de Montréal (1976), not read here; derived here from the definitions. -/
theorem not_lt_roster_of_isStable [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
    (M : ResponsiveMarket S C) :
    (∀ μ : Assignment S C M.quota, IsStable M.studentPrefs M.collegePrefs μ →
      (∀ v : Assignment S C M.quota, IsStable M.studentPrefs M.collegePrefs v →
        ∀ s, ¬ (M.studentPrefs s).lt (v.assign s) (μ.assign s)) →
      ∀ ν : Assignment S C M.quota, IsStable M.studentPrefs M.collegePrefs ν →
        ∀ c, ¬ (M.setPrefs c).lt (roster μ.assign c) (roster ν.assign c)) ∧
    ∀ ν : Assignment S C M.quota, IsStable M.studentPrefs M.collegePrefs ν →
      ∀ c, ¬ (M.setPrefs c).lt
        (roster (studentOptimalMechanism M.quota M.studentPrefs M.collegePrefs).assign c)
        (roster ν.assign c) := by
  have key : ∀ μ : Assignment S C M.quota, IsStable M.studentPrefs M.collegePrefs μ →
      (∀ v : Assignment S C M.quota, IsStable M.studentPrefs M.collegePrefs v →
        ∀ s, ¬ (M.studentPrefs s).lt (v.assign s) (μ.assign s)) →
      ∀ ν : Assignment S C M.quota, IsStable M.studentPrefs M.collegePrefs ν →
        ∀ c, ¬ (M.setPrefs c).lt (roster μ.assign c) (roster ν.assign c) := by
    intro μ hμ hopt ν hν c hlt
    have hcore := fun s => card_roster_eq_and_lt_of_studentOptimal (c := c) (s := s) hμ hopt hν
    have hAB : (roster μ.assign c).card ≤ (roster ν.assign c).card := by
      by_cases hsub : roster μ.assign c ⊆ roster ν.assign c
      · exact card_le_card hsub
      · obtain ⟨s, hs, hsν⟩ := not_subset.1 hsub
        rw [(hcore s hs hsν).1]
        exact μ.capacity c
    have hacc : ∀ b ∈ roster ν.assign c, (M.collegePrefs c).lt (some b) none := fun b hb =>
      ((M.collegePrefs c).total (Option.some_ne_none b)).resolve_right
        (hν.2.1 b c (mem_roster.1 hb))
    rcases M.eq_or_lt_of_forall_lt c (ν.capacity c) hAB hacc
        (fun a ha haν b hb _ => (hcore a ha haν).2 b hb) with h | h
    · rw [h] at hlt
      exact (M.setPrefs c).irrefl _ hlt
    · exact (M.setPrefs c).irrefl _ ((M.setPrefs c).trans hlt h)
  refine ⟨key, fun ν hν c => ?_⟩
  rw [studentOptimalMechanism_eq_residentDA]
  exact key _ (residentDA_stable _ _ _) (fun v hv s => residentDA_optimal _ _ _ v hv s) ν hν c

end MathlibExt.GameTheory.Matching.CollegeAdmissions
