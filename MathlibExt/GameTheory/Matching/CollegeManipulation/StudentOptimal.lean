/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.CollegeManipulation.Basic
public import MathlibExt.GameTheory.Matching.Contracts.Admissions

/-!
# The student-optimal stable mechanism

Student-proposing deferred acceptance, run round by round on a reported profile of lists and
quotas: in each round every student whom no college holds applies to her best acceptable college
among those she has not applied to, and each college holds its best acceptable applicants up to
its quota. The student-optimal stable mechanism (`studentOptimalMechanism`) assigns each student
the college holding her once no student applies any more.

## Main definitions

* `studentOptimalMechanism`: the outcome of the round procedure, for every reported profile.

## Implementation notes

The state of the procedure is the set of applications made so far (`sosmApplications` at the
end). A college holds its responsive choice among all the students who have applied to it
(`heldBy`), which is its choice among the students it held and its new applicants
(`heldBy_applicationRound`), as the procedure describes. Every round that changes the state adds
an application, so the state no longer changes after as many rounds as there are pairs of a
student and a college. The outcome is stable and every student weakly prefers it to every stable
matching, so it is resident-proposing deferred acceptance through quota slots, `residentDA`
(`studentOptimalMechanism_eq_residentDA`).

## References

* F. Kojima and P. A. Pathak, *Incentives and stability in large two-sided matching markets*,
  American Economic Review 99(3) (2009), 608–627, Section I.A and Appendix B.1.2.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.CollegeAdmissions

open MathlibExt.Order RuralHospitals Finset
open MathlibExt.GameTheory.Matching.Contracts.Admissions

variable {S C : Type*} [Fintype S] [Fintype C] [DecidableEq S] [DecidableEq C]

/-! ### The round procedure -/

section Procedure

variable (q : C → ℕ) (sp : MPrefsSingle S C) (cp : WPrefsSingle S C)

-- The students that college `c` holds when the applications made so far are `A`: its best
-- acceptable applicants, up to its quota.
noncomputable def heldBy (A : Finset (S × C)) (c : C) : Finset S :=
  responsiveChoice (cp c) (q c) (applicants A c)

-- Student `s`'s best acceptable college among those she has not applied to in `A`, if any.
noncomputable def nextCollege (A : Finset (S × C)) (s : S) : Option C :=
  (prefList (sp s)).find? fun c => decide ((s, c) ∉ A)

-- One round: every student whom no college holds applies to her next college, if she has one.
noncomputable def applicationRound (A : Finset (S × C)) : Finset (S × C) :=
  A ∪ univ.filter fun x => (∀ c, x.1 ∉ heldBy q cp A c) ∧ nextCollege sp A x.1 = some x.2

-- The applications made while running the procedure: the state after as many rounds as there
-- are pairs of a student and a college, after which no student applies any more.
noncomputable def sosmApplications : Finset (S × C) :=
  (applicationRound q sp cp)^[Fintype.card (S × C)] ∅

-- Each student's assignment: the college holding her once no student applies any more.
noncomputable def sosmAssign (s : S) : Option C :=
  if h : ∃ c, s ∈ heldBy q cp (sosmApplications q sp cp) c then some h.choose else none

omit [Fintype S] [Fintype C] in
-- A college holds at most its quota.
theorem card_heldBy_le (A : Finset (S × C)) (c : C) : (heldBy q cp A c).card ≤ q c := by
  rw [heldBy, card_responsiveChoice]
  exact min_le_left _ _

-- A student's assignment holds her once no student applies any more.
theorem mem_heldBy_of_sosmAssign {s : S} {c : C} (h : sosmAssign q sp cp s = some c) :
    s ∈ heldBy q cp (sosmApplications q sp cp) c := by
  unfold sosmAssign at h
  split_ifs at h with hs
  exact Option.some.inj h ▸ hs.choose_spec

end Procedure

/-- **The student-optimal stable mechanism.** Given reported lists and quotas `(P, q)`, in
student-proposing deferred acceptance every student who is not held by a college and has an
acceptable college she has not yet applied to applies, in each round, to her `P_s`-best such
college. Each college `c` considers the students it holds together with its new applicants, holds
the `P_c`-best acceptable ones up to its quota `q_c`, and rejects the others. The procedure stops
when no student applies, and each student is matched to the college holding her. The
student-optimal stable mechanism maps every reported profile `(P, q)` to this matching, and a
student applies to a college while running it if she does so in some round.

Source: F. Kojima and P. A. Pathak, "Incentives and stability in large two-sided matching
markets", American Economic Review 99(3) (2009), 608–627 (read in the published article posted by
MIT Economics, and its online appendix on the American Economic Association site), Section I.A
and Appendix B.1.2. -/
noncomputable def studentOptimalMechanism : Mechanism S C := fun q sp cp =>
  ⟨sosmAssign q sp cp, fun c => (card_le_card fun _ hs =>
    mem_heldBy_of_sosmAssign q sp cp (mem_roster.1 hs)).trans (card_heldBy_le q cp _ c)⟩

section Properties

variable {q : C → ℕ} {sp : MPrefsSingle S C} {cp : WPrefsSingle S C}

omit [Fintype S] [DecidableEq S] in
-- A student outside a college's responsive choice, acceptable and offered, finds it full of
-- students the college prefers to her.
private theorem responsiveChoice_full {p : StrictTotalOrder (Option S)} {k : ℕ} {T : Finset S}
    {s : S} (hs : s ∈ T) (hacc : p.lt (some s) none) (hn : s ∉ responsiveChoice p k T) :
    (responsiveChoice p k T).card = k ∧ ∀ t ∈ responsiveChoice p k T, p.lt (some t) (some s) := by
  classical
  have hk : k ≤ (T.filter fun a => p.lt (some a) (some s)).card := by
    by_contra h
    exact hn ((mem_responsiveChoice _ _ _ _).2 ⟨hs, hacc, not_le.1 h⟩)
  refine ⟨?_, fun t ht => ?_⟩
  · rw [card_responsiveChoice, min_eq_left]
    refine hk.trans (card_le_card fun a ha => ?_)
    obtain ⟨haT, hlt⟩ := mem_filter.1 ha
    exact mem_filter.2 ⟨haT, p.trans hlt hacc⟩
  · by_contra hts
    have hne : some t ≠ some s := fun e => hn (Option.some.inj e ▸ ht)
    exact hn (responsiveChoice_dominates ht hs ((p.total hne).resolve_left hts))

-- Applications only accumulate.
theorem subset_applicationRound (A : Finset (S × C)) : A ⊆ applicationRound q sp cp A :=
  subset_union_left

-- The applications after a round: the earlier ones and those of the students held by no college.
theorem mem_applicationRound {A : Finset (S × C)} {x : S × C} :
    x ∈ applicationRound q sp cp A ↔
      x ∈ A ∨ (∀ c, x.1 ∉ heldBy q cp A c) ∧ nextCollege sp A x.1 = some x.2 := by
  simp [applicationRound]

omit [Fintype S] in
-- A student's next college is acceptable, not yet applied to, and she has applied to every
-- college she prefers to it.
theorem nextCollege_eq_some_iff {A : Finset (S × C)} {s : S} {c : C} :
    nextCollege sp A s = some c ↔ (s, c) ∉ A ∧ (sp s).lt (some c) none ∧
      ∀ d, (sp s).lt (some d) (some c) → (s, d) ∈ A := by
  rw [nextCollege, (represents_prefList (sp s)).find?_eq_some_iff]
  simp only [decide_eq_true_eq]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun d => ⟨fun h hlt => by_contra fun hd => h hd hlt, fun h hd hlt => hd (h hlt)⟩

omit [Fintype S] in
-- A student has no next college once she has applied to every acceptable college.
theorem nextCollege_eq_none_iff {A : Finset (S × C)} {s : S} :
    nextCollege sp A s = none ↔ ∀ d, (sp s).lt (some d) none → (s, d) ∈ A := by
  rw [nextCollege, (represents_prefList (sp s)).find?_eq_none_iff]
  simp only [decide_eq_true_eq]
  exact forall_congr' fun d => ⟨fun h hacc => by_contra fun hd => h hd hacc,
    fun h hd hacc => hd (h hacc)⟩

omit [Fintype S] [Fintype C] in
-- A college holds only students who have applied to it.
theorem mem_applicants_of_mem_heldBy {A : Finset (S × C)} {s : S} {c : C}
    (h : s ∈ heldBy q cp A c) : (s, c) ∈ A :=
  mem_applicants.1 ((mem_responsiveChoice _ _ _ _).1 h).1

omit [Fintype S] [Fintype C] in
-- A college holds only students it finds acceptable.
theorem acceptable_of_mem_heldBy {A : Finset (S × C)} {s : S} {c : C}
    (h : s ∈ heldBy q cp A c) : (cp c).lt (some s) none :=
  ((mem_responsiveChoice _ _ _ _).1 h).2.1

omit [Fintype S] [Fintype C] in
-- A college that rejected a student keeps rejecting her as more students apply.
theorem not_mem_heldBy_of_subset {A B : Finset (S × C)} (hAB : A ⊆ B) {s : S} {c : C}
    (hs : (s, c) ∈ A) (hn : s ∉ heldBy q cp A c) : s ∉ heldBy q cp B c := fun hB =>
  hn (responsiveChoice_substitutes _ _ (applicants_mono hAB c) (mem_applicants.2 hs) hB)

-- The college's update rule: it holds its responsive choice among the students it held and its
-- new applicants.
theorem heldBy_applicationRound (A : Finset (S × C)) (c : C) :
    heldBy q cp (applicationRound q sp cp A) c =
      responsiveChoice (cp c) (q c)
        (heldBy q cp A c ∪ applicants (applicationRound q sp cp A \ A) c) := by
  classical
  set T := applicants (applicationRound q sp cp A) c
  set U := heldBy q cp A c ∪ applicants (applicationRound q sp cp A \ A) c
  have hUT : U ⊆ T := union_subset
    (fun s hs => applicants_mono (subset_applicationRound A) c
      (mem_applicants.2 (mem_applicants_of_mem_heldBy hs)))
    (applicants_mono sdiff_subset c)
  have hCU : responsiveChoice (cp c) (q c) T ⊆ U := by
    intro s hs
    have hsT := ((mem_responsiveChoice _ _ _ _).1 hs).1
    by_cases hA : (s, c) ∈ A
    · exact mem_union_left _ (responsiveChoice_substitutes _ _
        (applicants_mono (subset_applicationRound A) c) (mem_applicants.2 hA) hs)
    · exact mem_union_right _ (mem_applicants.2 (mem_sdiff.2 ⟨mem_applicants.1 hsT, hA⟩))
  exact (responsiveChoice_irc _ _ hCU hUT).symm

-- The applications after `k` rounds.
private noncomputable abbrev stage (q : C → ℕ) (sp : MPrefsSingle S C) (cp : WPrefsSingle S C)
    (k : ℕ) : Finset (S × C) :=
  (applicationRound q sp cp)^[k] ∅

-- No application is made before the first round.
private theorem stage_zero : stage q sp cp 0 = ∅ := rfl

-- Each round extends the applications of the previous ones.
private theorem stage_succ (k : ℕ) :
    stage q sp cp (k + 1) = applicationRound q sp cp (stage q sp cp k) :=
  Function.iterate_succ_apply' _ _ _

-- Students apply only to acceptable colleges.
private theorem acceptable_of_mem_stage :
    ∀ k, ∀ x ∈ stage q sp cp k, (sp x.1).lt (some x.2) none
  | 0, x, hx => by rw [stage_zero] at hx; exact absurd hx (notMem_empty x)
  | k + 1, x, hx => by
    rw [stage_succ, mem_applicationRound] at hx
    rcases hx with hx | ⟨-, hn⟩
    · exact acceptable_of_mem_stage k x hx
    · exact (nextCollege_eq_some_iff.1 hn).2.1

-- When a student has applied to a college after `k + 1` rounds, after `k` rounds she had applied
-- to every college she prefers to it, and each had rejected her.
private theorem rejected_of_mem_stage :
    ∀ k, ∀ x ∈ stage q sp cp (k + 1), ∀ d, (sp x.1).lt (some d) (some x.2) →
      (x.1, d) ∈ stage q sp cp k ∧ x.1 ∉ heldBy q cp (stage q sp cp k) d := by
  intro k
  induction k with
  | zero =>
    intro x hx d hd
    rw [stage_succ, mem_applicationRound] at hx
    rcases hx with hx | ⟨hheld, hn⟩
    · rw [stage_zero] at hx; exact absurd hx (notMem_empty x)
    · exact ⟨(nextCollege_eq_some_iff.1 hn).2.2 d hd, hheld d⟩
  | succ k ih =>
    intro x hx d hd
    rw [stage_succ, mem_applicationRound] at hx
    rcases hx with hx | ⟨hheld, hn⟩
    · obtain ⟨hmem, hrej⟩ := ih x hx d hd
      have hsub : stage q sp cp k ⊆ stage q sp cp (k + 1) := by
        rw [stage_succ]
        exact subset_applicationRound _
      exact ⟨hsub hmem, not_mem_heldBy_of_subset hsub hmem hrej⟩
    · exact ⟨(nextCollege_eq_some_iff.1 hn).2.2 d hd, hheld d⟩

-- An inflationary map on the finite sets of a finite type is fixed after as many iterations as
-- the type has elements.
private theorem iterate_card_fixed {X : Type*} [Fintype X]
    (f : Finset X → Finset X) (hf : ∀ A, A ⊆ f A) :
    f (f^[Fintype.card X] ∅) = f^[Fintype.card X] ∅ := by
  have key : ∀ k, f (f^[k] ∅) = f^[k] ∅ ∨ k ≤ (f^[k] ∅).card := by
    intro k
    induction k with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      by_cases h : f (f^[k] ∅) = f^[k] ∅
      · exact Or.inl (by rw [h, h])
      · rcases ih with h' | h'
        · exact absurd h' h
        · right
          have := card_lt_card ((hf _).ssubset_of_ne (Ne.symm h))
          omega
  rcases key (Fintype.card X) with h | h
  · exact h
  · have hU : f^[Fintype.card X] ∅ = univ :=
      eq_univ_of_card _ (le_antisymm (card_le_univ _) h)
    rw [hU]
    exact (subset_univ _).antisymm (hf univ)

-- No student applies once the procedure has stopped.
theorem applicationRound_sosmApplications :
    applicationRound q sp cp (sosmApplications q sp cp) = sosmApplications q sp cp :=
  iterate_card_fixed _ subset_applicationRound

-- The final applications are those after the last round.
private theorem sosmApplications_eq_stage :
    sosmApplications q sp cp = stage q sp cp (Fintype.card (S × C)) := rfl

-- Students apply only to acceptable colleges.
theorem acceptable_of_mem_sosmApplications {x : S × C} (hx : x ∈ sosmApplications q sp cp) :
    (sp x.1).lt (some x.2) none :=
  acceptable_of_mem_stage _ x hx

-- When a student has applied to a college, she has applied to every college she prefers to it,
-- and each has rejected her.
theorem rejected_of_mem_sosmApplications {s : S} {c : C} (hx : (s, c) ∈ sosmApplications q sp cp)
    {d : C} (hd : (sp s).lt (some d) (some c)) :
    (s, d) ∈ sosmApplications q sp cp ∧ s ∉ heldBy q cp (sosmApplications q sp cp) d := by
  have hx' : (s, c) ∈ stage q sp cp (Fintype.card (S × C) + 1) := by
    rw [stage_succ, ← sosmApplications_eq_stage, applicationRound_sosmApplications]
    exact hx
  exact rejected_of_mem_stage _ _ hx' d hd

-- At most one college holds a student once the procedure has stopped.
theorem eq_of_mem_heldBy {s : S} {c d : C} (hc : s ∈ heldBy q cp (sosmApplications q sp cp) c)
    (hd : s ∈ heldBy q cp (sosmApplications q sp cp) d) : c = d := by
  by_contra hne
  rcases (sp s).total (fun e => hne (Option.some.inj e)) with h | h
  · exact (rejected_of_mem_sosmApplications (mem_applicants_of_mem_heldBy hd) h).2 hc
  · exact (rejected_of_mem_sosmApplications (mem_applicants_of_mem_heldBy hc) h).2 hd

-- A student's assignment is the college holding her once no student applies any more.
theorem sosmAssign_eq_some_iff {s : S} {c : C} :
    sosmAssign q sp cp s = some c ↔ s ∈ heldBy q cp (sosmApplications q sp cp) c := by
  refine ⟨mem_heldBy_of_sosmAssign q sp cp, fun h => ?_⟩
  have hex : ∃ c, s ∈ heldBy q cp (sosmApplications q sp cp) c := ⟨c, h⟩
  unfold sosmAssign
  rw [dite_eq_left_of_eq_true (eq_true hex), eq_of_mem_heldBy hex.choose_spec h]

-- The mechanism assigns a student to the college holding her at the end.
theorem studentOptimalMechanism_assign_eq_some_iff {s : S} {c : C} :
    (studentOptimalMechanism q sp cp).assign s = some c ↔
      s ∈ heldBy q cp (sosmApplications q sp cp) c :=
  sosmAssign_eq_some_iff

-- A college's students under the mechanism are the students it holds at the end.
theorem roster_studentOptimalMechanism (c : C) :
    roster (studentOptimalMechanism q sp cp).assign c = heldBy q cp (sosmApplications q sp cp) c :=
  by ext s; rw [mem_roster, studentOptimalMechanism_assign_eq_some_iff]

-- A student whom no college holds once the procedure has stopped has applied to every college
-- she finds acceptable.
theorem mem_sosmApplications_of_assign_eq_none {s : S}
    (h : (studentOptimalMechanism q sp cp).assign s = none) {d : C}
    (hd : (sp s).lt (some d) none) : (s, d) ∈ sosmApplications q sp cp := by
  refine nextCollege_eq_none_iff.1 ?_ d hd
  by_contra hne
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hne
  have hheld : ∀ c, s ∉ heldBy q cp (sosmApplications q sp cp) c := fun c hc' => by
    rw [← studentOptimalMechanism_assign_eq_some_iff] at hc'
    rw [h] at hc'
    exact absurd hc'.symm (Option.some_ne_none c)
  have hmem : (s, c) ∈ applicationRound q sp cp (sosmApplications q sp cp) :=
    mem_applicationRound.2 (Or.inr ⟨hheld, hc⟩)
  rw [applicationRound_sosmApplications] at hmem
  exact (nextCollege_eq_some_iff.1 hc).1 hmem

-- The outcome of the round procedure is stable for the reported profile.
theorem isStable_studentOptimalMechanism :
    IsStable sp cp (studentOptimalMechanism q sp cp) := by
  set a := studentOptimalMechanism q sp cp
  set A := sosmApplications q sp cp
  have hIR : ∀ s, ¬ (sp s).lt none (a.assign s) := by
    intro s hlt
    cases ha : a.assign s with
    | none => rw [ha] at hlt; exact (sp s).irrefl _ hlt
    | some c =>
      rw [ha] at hlt
      have hacc := acceptable_of_mem_sosmApplications (mem_applicants_of_mem_heldBy
        (studentOptimalMechanism_assign_eq_some_iff.1 ha))
      exact (sp s).irrefl _ ((sp s).trans hlt hacc)
  refine ⟨hIR, fun s c h hlt => ?_, fun s c hb => ?_⟩
  · have hacc := acceptable_of_mem_heldBy (studentOptimalMechanism_assign_eq_some_iff.1 h)
    exact (cp c).irrefl _ ((cp c).trans hlt hacc)
  · obtain ⟨hpref, hcol⟩ := hb
    rw [roster_studentOptimalMechanism] at hcol
    -- `c` is acceptable to `s`.
    have hcacc : (sp s).lt (some c) none := by
      cases ha : a.assign s with
      | none => rw [ha] at hpref; exact hpref
      | some d =>
        rw [ha] at hpref
        exact (sp s).trans hpref (acceptable_of_mem_sosmApplications (mem_applicants_of_mem_heldBy
          (studentOptimalMechanism_assign_eq_some_iff.1 ha)))
    by_cases hA : (s, c) ∈ A
    · have hnheld : s ∉ heldBy q cp A c := fun hh => by
        rw [← studentOptimalMechanism_assign_eq_some_iff] at hh
        change (sp s).lt (some c) (a.assign s) at hpref
        rw [hh] at hpref
        exact (sp s).irrefl _ hpref
      by_cases hsacc : (cp c).lt (some s) none
      · obtain ⟨hcard, hbetter⟩ := responsiveChoice_full (mem_applicants.2 hA) hsacc hnheld
        rcases hcol with ⟨hlt, -⟩ | ⟨t, ht, hst⟩
        · exact (lt_irrefl _) (hcard ▸ hlt)
        · have ht' := studentOptimalMechanism_assign_eq_some_iff.1 ht
          exact (cp c).irrefl _ ((cp c).trans hst (hbetter t ht'))
      · rcases hcol with ⟨-, hacc⟩ | ⟨t, ht, hst⟩
        · exact hsacc hacc
        · exact hsacc ((cp c).trans hst (acceptable_of_mem_heldBy
            (studentOptimalMechanism_assign_eq_some_iff.1 ht)))
    · cases ha : a.assign s with
      | none => exact hA (mem_sosmApplications_of_assign_eq_none ha hcacc)
      | some d =>
        change (sp s).lt (some c) (a.assign s) at hpref
        rw [ha] at hpref
        exact hA (rejected_of_mem_sosmApplications (mem_applicants_of_mem_heldBy
          (studentOptimalMechanism_assign_eq_some_iff.1 ha)) hpref).1

-- No student is ever rejected by her college in a stable matching (Gale and Shapley).
private theorem mem_heldBy_stage_of_isStable {v : Assignment S C q} (hv : IsStable sp cp v) :
    ∀ k, ∀ s c, v.assign s = some c → (s, c) ∈ stage q sp cp k →
      s ∈ heldBy q cp (stage q sp cp k) c
  | 0, s, c, _, hx => by rw [stage_zero] at hx; exact absurd hx (notMem_empty _)
  | k + 1, s, c, hvs, hx => by
    by_contra hn
    have hsacc : (cp c).lt (some s) none :=
      ((cp c).total (Option.some_ne_none s)).resolve_right (hv.2.1 s c hvs)
    obtain ⟨hcard, hbetter⟩ :=
      responsiveChoice_full (mem_applicants.2 hx) hsacc hn
    -- Some student held by `c` is not at `c` in `v`.
    obtain ⟨t, ht, hvt⟩ : ∃ t ∈ heldBy q cp (stage q sp cp (k + 1)) c, v.assign t ≠ some c := by
      by_contra hall
      push Not at hall
      have hsub : insert s (heldBy q cp (stage q sp cp (k + 1)) c) ⊆ roster v.assign c :=
        insert_subset (mem_roster.2 hvs) fun t ht => mem_roster.2 (hall t ht)
      have := (card_le_card hsub).trans (v.capacity c)
      rw [card_insert_of_notMem hn, heldBy, hcard] at this
      omega
    have htc := mem_applicants_of_mem_heldBy ht
    have htacc := acceptable_of_mem_stage (k + 1) _ htc
    -- `t` prefers `c` to her college in `v`.
    have hpref : (sp t).lt (some c) (v.assign t) := by
      refine ((sp t).total (Ne.symm hvt)).resolve_right fun hlt => ?_
      cases hva : v.assign t with
      | none =>
        rw [hva] at hlt
        exact (sp t).irrefl _ ((sp t).trans hlt htacc)
      | some d =>
        rw [hva] at hlt
        obtain ⟨hmem, hrej⟩ := rejected_of_mem_stage k _ htc d hlt
        exact hrej (mem_heldBy_stage_of_isStable hv k t d hva hmem)
    exact hv.2.2 t c ⟨hpref, Or.inr ⟨s, hvs, hbetter t ht⟩⟩

-- Every student weakly prefers the outcome of the round procedure to every stable matching.
theorem studentOptimalMechanism_optimal {v : Assignment S C q} (hv : IsStable sp cp v) (s : S) :
    ¬ (sp s).lt (v.assign s) ((studentOptimalMechanism q sp cp).assign s) := by
  intro hlt
  have hI := mem_heldBy_stage_of_isStable hv (Fintype.card (S × C))
  rw [← sosmApplications_eq_stage] at hI
  cases hvs : v.assign s with
  | none =>
    rw [hvs] at hlt
    cases ha : (studentOptimalMechanism q sp cp).assign s with
    | none => rw [ha] at hlt; exact (sp s).irrefl _ hlt
    | some c =>
      rw [ha] at hlt
      exact (sp s).irrefl _ ((sp s).trans hlt (acceptable_of_mem_sosmApplications
        (mem_applicants_of_mem_heldBy (studentOptimalMechanism_assign_eq_some_iff.1 ha))))
  | some d =>
    rw [hvs] at hlt
    cases ha : (studentOptimalMechanism q sp cp).assign s with
    | none =>
      rw [ha] at hlt
      have hmem := mem_sosmApplications_of_assign_eq_none ha hlt
      have hheld := hI s d hvs hmem
      rw [← studentOptimalMechanism_assign_eq_some_iff, ha] at hheld
      exact absurd hheld.symm (Option.some_ne_none d)
    | some c =>
      rw [ha] at hlt
      obtain ⟨hmem, hrej⟩ := rejected_of_mem_sosmApplications (mem_applicants_of_mem_heldBy
        (studentOptimalMechanism_assign_eq_some_iff.1 ha)) hlt
      exact hrej (hI s d hvs hmem)

-- The round procedure gives `residentDA`.
theorem studentOptimalMechanism_eq_residentDA :
    studentOptimalMechanism q sp cp = residentDA q sp cp := by
  refine Assignment.ext (funext fun s => ?_)
  by_contra hne
  rcases (sp s).total hne with h | h
  · exact residentDA_optimal q sp cp _ isStable_studentOptimalMechanism s h
  · exact studentOptimalMechanism_optimal (residentDA_stable q sp cp) s h

-- The student-optimal stable mechanism is a stable mechanism.
theorem isStableMechanism_studentOptimalMechanism :
    IsStableMechanism (studentOptimalMechanism : Mechanism S C) :=
  fun _ _ _ => isStable_studentOptimalMechanism

end Properties

end MathlibExt.GameTheory.Matching.CollegeAdmissions
