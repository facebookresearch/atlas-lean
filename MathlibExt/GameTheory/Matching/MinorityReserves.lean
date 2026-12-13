/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.Contracts.Admissions
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

@[expose] public section

/-! # School choice with majority quotas and minority reserves

The affirmative action policies of Hafalir, Yenmez and Yildirim in school choice: majority quotas
cap the number of majority students a school admits, while minority reserves give minority
applicants precedence up to a reserved number of seats. Every matching that is stable under
majority quotas is either stable under the corresponding minority reserves or Pareto dominated by
a matching that is, and a matching stable without affirmative action stays stable under reserves
that its schools already fill with minority students.

## Main definitions

* `Problem S C`: a school choice problem with students `S`, schools `C`, strict preferences over
  schools and the outside option, strict priorities under which every student is acceptable,
  capacities with enough seats for all students, and a set of minority students. A matching is a
  quota-feasible `CollegeAdmissions.Assignment`; stability without affirmative action is
  `CollegeAdmissions.IsStable` for the students' preferences and the schools' priorities.
* `Problem.IsIndividuallyRational`, `Problem.ParetoDominates`,
  `Problem.ParetoDominatesForMinorities`.
* `Problem.IsFeasibleQuotas`, `Problem.IsStableQuotas`: feasibility and stability under majority
  quotas.
* `Problem.IsStableReserves`: stability under minority reserves.
* `Problem.daReserves`: the student-proposing deferred acceptance algorithm with minority reserves.
* `Problem.Mechanism`, `Problem.daReservesMechanism`: matching mechanisms, and deferred acceptance
  with minority reserves as one.
* `Problem.IsStrategyProof`, `Problem.IsWeaklyGroupStrategyProof`,
  `Problem.IsStronglyGroupStrategyProof`: incentive properties of matching mechanisms.

## Main statements

* `Problem.isStableReserves_or_exists_paretoDominates` (Theorem 1 with the reserve-stability
  condition used here).
* `Problem.isStableReserves_of_isStable` (Proposition 3, whose reserve-count premise implies the
  additional condition).

## Implementation notes

In the following description each school's reserve is at most its capacity. Corresponding majority
quotas and minority reserves sum to capacity at each school.

A school `c` with reserve `r_c` chooses from a set of applicants the `r_c` minority applicants of
highest priority (all of them if there are fewer), then the applicants of highest priority among
the rest up to its capacity `q_c` (`reserveChoice`). This choice satisfies substitutes and the law
of aggregate demand, so it defines a market with contracts (`Problem.reservesMarket`) in the
sense of Hatfield and Milgrom, with one contract per student and school. The matching produced by
the deferred acceptance algorithm with minority reserves is read off the student-optimal stable set
of that market (`Contracts.Market.doctorOptimal`), the outcome of the cumulative-offer process in
which each school chooses from all the students who have applied to it so far.

A matching is stable under minority reserves exactly when it is individually rational and no
student who prefers a school to her own is chosen by that school from its students and her
(`Problem.isStableReserves_iff_not_mem_reserveChoice`), and the student-optimal stable set of the
market gives a matching stable under minority reserves (`Problem.isStableReserves_daReserves`).

The schools' priorities rank an empty seat as well, below every student: every student is
acceptable to every school, as in the source, whose priorities order the students only.

Stability under minority reserves adds to the source's printed condition (i) the clause that the
school has at least `r_c` minority students or only minority students. Without the clause, a
minority student would not block a school with one seat, reserved for minorities, that holds a
majority student of higher priority than her, although deferred acceptance with minority reserves
gives her that seat; the source's Proposition 1 would then fail. Deferred acceptance with
minority reserves is defined by the cumulative-offer process; in the source each school chooses
from its new applicants together with the students it holds. For this choice rule the two
processes give the same matching, which is not proved here. Weak group strategy-proofness
quantifies over nonempty groups: for the empty group the source's condition holds vacuously, so no
mechanism would satisfy it.

For Theorem 1 the proof is not the source's improvement algorithm. Let `μ` be stable under
majority quotas `q^M` and let `r = q - q^M`. Each school `c` chooses all of its students at `μ`
from them together with the students who prefer `c` to their own school
(`subset_reserveChoice`). Consider the pair of menus in which each student may apply to every
school she does not prefer to her school at `μ`, and each school's menu holds its students at `μ`
and the students who prefer it. This pair lies below its image under the menu update of matching
with contracts, which is monotone, so it lies below the menus that the student-offering algorithm
reaches from the largest pair. A student's contract in the student-optimal stable set is her best
one on that larger menu, so she weakly prefers it to her school at `μ`
(`Problem.not_lt_daReserves_of_isStableQuotas`).

## References

* I. E. Hafalir, M. B. Yenmez and M. A. Yildirim, "Effective affirmative action in school
  choice", *Theoretical Economics* 8 (2013), 325–363 (open access): Section 2 (the model, the
  three policies, matching mechanisms and their incentive properties), Section 3 (the deferred
  acceptance algorithm with minority reserves, Theorem 1 and Proposition 3) and Appendix A
  (Claim 1 and the proofs).
* J. W. Hatfield and P. R. Milgrom, "Matching with contracts", *American Economic Review* 95
  (2005), 913–935 (the framework of `MathlibExt.GameTheory.Matching.Contracts`).
-/

namespace MathlibExt.GameTheory.Matching.MinorityReserves

open Finset MathlibExt.Order MathlibExt.GameTheory.Matching.RuralHospitals
  MathlibExt.GameTheory.Matching.CollegeAdmissions MathlibExt.GameTheory.Matching.Contracts
  MathlibExt.GameTheory.Matching.Contracts.Admissions

/-! ### The reserve choice -/

section Choice

variable {S : Type*} [DecidableEq S]

-- The reserve stage chooses up to the reserve number of acceptable minority applicants in priority
-- order.
noncomputable def reserveStage (p : StrictTotalOrder (Option S)) (r : ℕ) (M t : Finset S) :
    Finset S :=
  responsiveChoice p r (t ∩ M)

-- Keep the reserve stage and fill any remaining capacity from the other acceptable applicants in
-- priority order. An oversized reserve is not clipped to capacity.
noncomputable def reserveChoice (p : StrictTotalOrder (Option S)) (q r : ℕ) (M t : Finset S) :
    Finset S :=
  reserveStage p r M t ∪
    responsiveChoice p (q - (reserveStage p r M t).card) (t \ reserveStage p r M t)

variable {p : StrictTotalOrder (Option S)} {q r : ℕ} {M : Finset S}

open Classical in
theorem mem_reserveStage {t : Finset S} {s : S} :
    s ∈ reserveStage p r M t ↔ s ∈ t ∧ s ∈ M ∧ p.lt (some s) none ∧
      ((t ∩ M).filter fun a => p.lt (some a) (some s)).card < r := by
  rw [reserveStage, mem_responsiveChoice, mem_inter, and_assoc]

theorem reserveStage_subset (t : Finset S) : reserveStage p r M t ⊆ t := fun _ hs =>
  (mem_reserveStage.1 hs).1

theorem reserveStage_subset_minority (t : Finset S) : reserveStage p r M t ⊆ M := fun _ hs =>
  (mem_reserveStage.1 hs).2.1

theorem reserveChoice_subset (t : Finset S) : reserveChoice p q r M t ⊆ t := by
  intro s hs
  rcases mem_union.1 hs with h | h
  · exact reserveStage_subset t h
  · exact (mem_sdiff.1 ((mem_responsiveChoice _ _ _ _).1 h).1).1

open Classical in
-- A minority student of higher priority than a student of the reserve stage is in it.
theorem mem_reserveStage_of_lt {t : Finset S} {x y : S} (hx : x ∈ reserveStage p r M t)
    (hy : y ∈ t) (hyM : y ∈ M) (hyx : p.lt (some y) (some x)) : y ∈ reserveStage p r M t := by
  obtain ⟨-, -, hacc, hcnt⟩ := mem_reserveStage.1 hx
  refine mem_reserveStage.2 ⟨hy, hyM, p.trans hyx hacc, lt_of_le_of_lt ?_ hcnt⟩
  refine card_le_card fun a ha => ?_
  obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
  exact mem_filter.2 ⟨ha1, p.trans ha2 hyx⟩

open Classical in
theorem card_reserveStage (hacc : ∀ a : S, p.lt (some a) none) (t : Finset S) :
    (reserveStage p r M t).card = min r (t ∩ M).card := by
  rw [reserveStage, card_responsiveChoice, filter_true_of_mem fun a _ => hacc a]

-- The students of `t` of higher priority than `s`.
private noncomputable def above (p : StrictTotalOrder (Option S)) (t : Finset S) (s : S) :
    Finset S :=
  open Classical in t.filter fun a => p.lt (some a) (some s)

omit [DecidableEq S] in
private theorem mem_above {t : Finset S} {s a : S} :
    a ∈ above p t s ↔ a ∈ t ∧ p.lt (some a) (some s) := by
  classical
  simp [above]

open Classical in
-- A student is chosen exactly when she is in the reserve stage, or she is offered and fewer than
-- `q` students are in the reserve stage or of higher priority.
private theorem mem_reserveChoice (hacc : ∀ a : S, p.lt (some a) none) {t : Finset S} {s : S} :
    s ∈ reserveChoice p q r M t ↔ s ∈ reserveStage p r M t ∨
      (s ∈ t ∧ (reserveStage p r M t ∪ above p t s).card < q) := by
  set R := reserveStage p r M t with hR
  have hsplit : (R ∪ above p t s).card =
      R.card + ((t \ R).filter fun a => p.lt (some a) (some s)).card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext a
      simp only [mem_union, mem_above, mem_filter, mem_sdiff]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl h
        · by_cases haR : a ∈ R
          · exact Or.inl haR
          · exact Or.inr ⟨⟨h1, haR⟩, h2⟩
      · rintro (h | ⟨⟨h1, -⟩, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2⟩
    · exact disjoint_left.2 fun a ha hb => (mem_sdiff.1 (mem_filter.1 hb).1).2 ha
  rw [reserveChoice, ← hR, mem_union, mem_responsiveChoice, hsplit]
  constructor
  · rintro (h | ⟨h1, -, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(mem_sdiff.1 h1).1, by omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · by_cases hsR : s ∈ R
      · exact Or.inl hsR
      · exact Or.inr ⟨mem_sdiff.2 ⟨h1, hsR⟩, hacc s, by omega⟩

open Classical in
theorem card_reserveChoice (hacc : ∀ a : S, p.lt (some a) none) (t : Finset S) :
    (reserveChoice p q r M t).card =
      max (reserveStage p r M t).card (min q t.card) := by
  set R := reserveStage p r M t with hR
  have hRt : R ⊆ t := reserveStage_subset t
  have hdisj : Disjoint R (responsiveChoice p (q - R.card) (t \ R)) :=
    disjoint_left.2 fun a ha hb => (mem_sdiff.1 ((mem_responsiveChoice _ _ _ _).1 hb).1).2 ha
  rw [reserveChoice, ← hR, card_union_of_disjoint hdisj, card_responsiveChoice,
    filter_true_of_mem fun a _ => hacc a, card_sdiff_of_subset hRt]
  have := card_le_card hRt
  omega

theorem reserveChoice_lad (hacc : ∀ a : S, p.lt (some a) none) {u t : Finset S} (h : u ⊆ t) :
    (reserveChoice p q r M u).card ≤ (reserveChoice p q r M t).card := by
  classical
  rw [card_reserveChoice hacc, card_reserveChoice hacc, card_reserveStage hacc,
    card_reserveStage hacc]
  have h1 := card_le_card (inter_subset_inter_right h : u ∩ M ⊆ t ∩ M)
  have h2 := card_le_card h
  omega

-- The reserve stage and the minority students of higher priority than `s` are nested.
private theorem reserveStage_chain {t : Finset S} (s : S) :
    reserveStage p r M t ⊆ above p t s ∩ M ∨ above p t s ∩ M ⊆ reserveStage p r M t := by
  by_contra h
  rw [not_or, not_subset, not_subset] at h
  obtain ⟨⟨y, hyR, hy⟩, ⟨x, hx, hxR⟩⟩ := h
  obtain ⟨hxa, hxM⟩ := mem_inter.1 hx
  obtain ⟨hxt, hxs⟩ := mem_above.1 hxa
  have hyt := reserveStage_subset t hyR
  have hyM := reserveStage_subset_minority t hyR
  have hys : ¬ p.lt (some y) (some s) := fun h' => hy (mem_inter.2 ⟨mem_above.2 ⟨hyt, h'⟩, hyM⟩)
  have hxy : p.lt (some x) (some y) := by
    by_cases e : y = s
    · rw [e]; exact hxs
    · exact p.trans hxs (lt_of_not_lt' p (fun h' => e (Option.some.inj h').symm) hys)
  exact hxR (mem_reserveStage_of_lt hyR hxt hxM hxy)

private theorem card_union_above (t : Finset S) (s : S) :
    (reserveStage p r M t ∪ above p t s).card =
      (above p t s \ M).card + max (reserveStage p r M t).card (above p t s ∩ M).card := by
  have hsplit : reserveStage p r M t ∪ above p t s =
      (above p t s \ M) ∪ (reserveStage p r M t ∪ above p t s ∩ M) := by
    ext a
    simp only [mem_union, mem_sdiff, mem_inter]
    have := @reserveStage_subset_minority S _ p r M t a
    tauto
  have hdisj : Disjoint (above p t s \ M) (reserveStage p r M t ∪ above p t s ∩ M) := by
    refine disjoint_left.2 fun a ha hb => (mem_sdiff.1 ha).2 ?_
    rcases mem_union.1 hb with h | h
    · exact reserveStage_subset_minority t h
    · exact (mem_inter.1 h).2
  rw [hsplit, card_union_of_disjoint hdisj]
  congr 1
  rcases reserveStage_chain (p := p) (r := r) (M := M) (t := t) s with h | h
  · rw [union_eq_right.2 h, max_eq_right (card_le_card h)]
  · rw [union_eq_left.2 h, max_eq_left (card_le_card h)]

theorem reserveChoice_substitutes (hacc : ∀ a : S, p.lt (some a) none) {u t : Finset S}
    (h : u ⊆ t) {s : S} (hu : s ∈ u) (hs : s ∈ reserveChoice p q r M t) :
    s ∈ reserveChoice p q r M u := by
  classical
  rw [mem_reserveChoice hacc] at hs ⊢
  rcases hs with hR | ⟨-, hcnt⟩
  · obtain ⟨-, hsM, hsacc, hc⟩ := mem_reserveStage.1 hR
    refine Or.inl (mem_reserveStage.2 ⟨hu, hsM, hsacc, lt_of_le_of_lt ?_ hc⟩)
    exact card_le_card (filter_subset_filter _ (inter_subset_inter_right h))
  · refine Or.inr ⟨hu, lt_of_le_of_lt ?_ hcnt⟩
    rw [card_union_above, card_union_above, card_reserveStage hacc,
      card_reserveStage hacc]
    have habove : above p u s ⊆ above p t s := fun a ha =>
      mem_above.2 ⟨h (mem_above.1 ha).1, (mem_above.1 ha).2⟩
    have h1 := card_le_card (sdiff_subset_sdiff habove (subset_refl M))
    have h2 := card_le_card (inter_subset_inter_right habove : above p u s ∩ M ⊆ _)
    have h3 := card_le_card (inter_subset_inter_right h : u ∩ M ⊆ t ∩ M)
    omega

theorem reserveChoice_irc (hacc : ∀ a : S, p.lt (some a) none) {u t : Finset S}
    (h₁ : reserveChoice p q r M t ⊆ u) (h₂ : u ⊆ t) :
    reserveChoice p q r M u = reserveChoice p q r M t :=
  (eq_of_subset_of_card_le (fun _ hx => reserveChoice_substitutes hacc h₂ (h₁ hx) hx)
    (reserveChoice_lad hacc h₂)).symm

open Classical in
-- Rejection from the augmented roster is equivalent to the strengthened reserve-stability test used
-- here.
theorem not_mem_reserveChoice_iff (hacc : ∀ a : S, p.lt (some a) none) (hrq : r ≤ q)
    {Ro : Finset S} {s : S} (hcap : Ro.card ≤ q) :
    s ∉ reserveChoice p q r M (insert s Ro) ↔ Ro.card = q ∧
      ((s ∈ M ∧ (∀ t ∈ Ro, p.lt (some t) (some s)) ∧ (r ≤ (Ro ∩ M).card ∨ Ro ⊆ M)) ∨
        (s ∉ M ∧ r < (Ro ∩ M).card ∧ ∀ t ∈ Ro, p.lt (some t) (some s)) ∨
        (s ∉ M ∧ (Ro ∩ M).card ≤ r ∧ ∀ t ∈ Ro \ M, p.lt (some t) (some s))) := by
  set T := insert s Ro with hT
  set R := reserveStage p r M T with hR
  rw [mem_reserveChoice hacc, not_or]
  have hsT : s ∈ T := mem_insert_self _ _
  have hRT : R ⊆ T := reserveStage_subset T
  have hRM : R ⊆ M := reserveStage_subset_minority T
  constructor
  · rintro ⟨hsR, hnc⟩
    have hge : q ≤ (R ∪ above p T s).card := not_lt.1 fun h => hnc ⟨hsT, h⟩
    have hsub : R ∪ above p T s ⊆ Ro := by
      intro a ha
      rcases mem_union.1 ha with haR | haA
      · rcases mem_insert.1 (hRT haR) with e | h
        · exact absurd (e ▸ haR) hsR
        · exact h
      · obtain ⟨haT, has⟩ := mem_above.1 haA
        rcases mem_insert.1 haT with e | h
        · exact absurd (e ▸ has) (p.irrefl _)
        · exact h
    have hcardRo : Ro.card = q := le_antisymm hcap (hge.trans (card_le_card hsub))
    have heq : R ∪ above p T s = Ro := eq_of_subset_of_card_le hsub (by omega)
    have hmem : ∀ t ∈ Ro, t ∈ R ∨ p.lt (some t) (some s) := by
      intro t ht
      rw [← heq] at ht
      rcases mem_union.1 ht with h | h
      · exact Or.inl h
      · exact Or.inr (mem_above.1 h).2
    refine ⟨hcardRo, ?_⟩
    by_cases hsM : s ∈ M
    · have hRs : ∀ t ∈ R, p.lt (some t) (some s) := by
        intro t htR
        have hts : t ≠ s := fun e => hsR (e ▸ htR)
        exact lt_of_not_lt' p (fun e => hts (Option.some.inj e))
          fun h => hsR (mem_reserveStage_of_lt htR hsT hsM h)
      refine Or.inl ⟨hsM, fun t ht => (hmem t ht).elim (hRs t) id, Or.inl ?_⟩
      have hcnt : r ≤ ((T ∩ M).filter fun a => p.lt (some a) (some s)).card :=
        not_lt.1 fun h => hsR (mem_reserveStage.2 ⟨hsT, hsM, hacc s, h⟩)
      refine hcnt.trans (card_le_card fun a ha => ?_)
      obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
      obtain ⟨haT, haM⟩ := mem_inter.1 ha1
      rcases mem_insert.1 haT with e | h
      · exact absurd (e ▸ ha2) (p.irrefl _)
      · exact mem_inter.2 ⟨h, haM⟩
    · by_cases hlt : r < (Ro ∩ M).card
      · refine Or.inr (Or.inl ⟨hsM, hlt, fun t ht => ?_⟩)
        rcases hmem t ht with htR | h
        · have hcardR : R.card ≤ r := by rw [card_reserveStage hacc]; exact min_le_left _ _
          have hns : ¬ (Ro ∩ M ⊆ R) := fun h' => by have := card_le_card h'; omega
          obtain ⟨w, hw, hwR⟩ := not_subset.1 hns
          obtain ⟨hwRo, hwM⟩ := mem_inter.1 hw
          have hws : p.lt (some w) (some s) := (hmem w hwRo).resolve_left hwR
          have htw : t ≠ w := fun e => hwR (e ▸ htR)
          have htw' : p.lt (some t) (some w) := lt_of_not_lt' p (fun e => htw (Option.some.inj e))
            fun h' => hwR (mem_reserveStage_of_lt htR (mem_insert_of_mem hwRo) hwM h')
          exact p.trans htw' hws
        · exact h
      · exact Or.inr (Or.inr ⟨hsM, not_lt.1 hlt, fun t ht =>
          (hmem t (mem_sdiff.1 ht).1).resolve_left fun h => (mem_sdiff.1 ht).2 (hRM h)⟩)
  · rintro ⟨hcardRo, hcase⟩
    have habove : (∀ t ∈ Ro, p.lt (some t) (some s)) → q ≤ (R ∪ above p T s).card := by
      intro hall
      rw [← hcardRo]
      exact card_le_card fun t ht =>
        mem_union_right _ (mem_above.2 ⟨mem_insert_of_mem ht, hall t ht⟩)
    rcases hcase with ⟨hsM, hall, hcnt⟩ | ⟨hsM, -, hall⟩ | ⟨hsM, hcnt, hall⟩
    · refine ⟨fun hsR => ?_, fun h => absurd h.2 (not_lt.2 (habove hall))⟩
      have hlt := (mem_reserveStage.1 hsR).2.2.2
      have hsub : Ro ∩ M ⊆ (T ∩ M).filter fun a => p.lt (some a) (some s) := fun a ha =>
        mem_filter.2 ⟨mem_inter.2 ⟨mem_insert_of_mem (mem_inter.1 ha).1, (mem_inter.1 ha).2⟩,
          hall a (mem_inter.1 ha).1⟩
      have h1 := card_le_card hsub
      rcases hcnt with h | h
      · omega
      · rw [inter_eq_left.2 h] at h1
        omega
    · exact ⟨fun hsR => hsM (hRM hsR), fun h => absurd h.2 (not_lt.2 (habove hall))⟩
    · refine ⟨fun hsR => hsM (hRM hsR), fun h => absurd h.2 (not_lt.2 ?_)⟩
      have hTM : T ∩ M = Ro ∩ M := by
        rw [hT, insert_inter_of_notMem hsM]
      rw [← hcardRo]
      refine card_le_card fun t ht => ?_
      by_cases htM : t ∈ M
      · refine mem_union_left _ (mem_reserveStage.2 ⟨mem_insert_of_mem ht, htM, hacc t, ?_⟩)
        refine lt_of_lt_of_le (card_lt_card (filter_ssubset.2 ⟨t, ?_, p.irrefl _⟩)) ?_
        · rw [hTM]; exact mem_inter.2 ⟨ht, htM⟩
        · rw [hTM]; exact hcnt
      · exact mem_union_right _ (mem_above.2 ⟨mem_insert_of_mem ht,
          hall t (mem_sdiff.2 ⟨ht, htM⟩)⟩)

-- With `r + qM = q`, a school whose students `Ro` satisfy the stability conditions under the
-- majority quota `qM` against the students `Pc` chooses all of `Ro` from `Ro ∪ Pc`.
theorem subset_reserveChoice (hacc : ∀ a : S, p.lt (some a) none) {qM : ℕ} (hrq : r + qM = q)
    {Ro Pc : Finset S} (hcap : Ro.card ≤ q) (hfeas : (Ro \ M).card ≤ qM)
    (hP : ∀ x ∈ Pc, (Ro.card = q ∧ ∀ t ∈ Ro, p.lt (some t) (some x)) ∨
      (x ∉ M ∧ (∀ t ∈ Ro \ M, p.lt (some t) (some x)) ∧ (Ro \ M).card = qM)) :
    Ro ⊆ reserveChoice p q r M (Ro ∪ Pc) := by
  classical
  have hdisj : Disjoint Ro Pc := disjoint_left.2 fun x hxRo hxPc => by
    rcases hP x hxPc with ⟨-, hall⟩ | ⟨hxM, hall, -⟩
    · exact p.irrefl _ (hall x hxRo)
    · exact p.irrefl _ (hall x (mem_sdiff.2 ⟨hxRo, hxM⟩))
  intro u hu
  rw [mem_reserveChoice hacc]
  set T := Ro ∪ Pc with hT
  set R := reserveStage p r M T with hR
  have hPM : ∀ x ∈ Pc, x ∈ M → Ro.card = q ∧ ∀ t ∈ Ro, p.lt (some t) (some x) :=
    fun x hx hxM => (hP x hx).resolve_right fun h => h.1 hxM
  have hPmaj : ∀ x ∈ Pc, ∀ t ∈ Ro \ M, p.lt (some t) (some x) := fun x hx t ht =>
    (hP x hx).elim (fun h => h.2 t (mem_sdiff.1 ht).1) (fun h => h.2.1 t ht)
  have hsplit : (Ro ∩ M).card + (Ro \ M).card = Ro.card := card_inter_add_card_sdiff Ro M
  have hpos : 0 < Ro.card := card_pos.2 ⟨u, hu⟩
  have hcardR : R.card ≤ r := by rw [card_reserveStage hacc]; exact min_le_left _ _
  by_cases huM : u ∈ M
  · by_cases huR : u ∈ R
    · exact Or.inl huR
    right
    refine ⟨mem_union_left _ hu, ?_⟩
    have hRab : R ⊆ above p T u := by
      intro x hx
      refine mem_above.2 ⟨reserveStage_subset T hx, ?_⟩
      have hxu : x ≠ u := fun e => huR (e ▸ hx)
      exact lt_of_not_lt' p (fun e => hxu (Option.some.inj e))
        fun h => huR (mem_reserveStage_of_lt hx (mem_union_left _ hu) huM h)
    have hcnt : r ≤ ((T ∩ M).filter fun a => p.lt (some a) (some u)).card :=
      not_lt.1 fun h => huR (mem_reserveStage.2 ⟨mem_union_left _ hu, huM, hacc u, h⟩)
    have hsub : ((T ∩ M).filter fun a => p.lt (some a) (some u)) ⊆ (Ro ∩ M).erase u := by
      intro a ha
      obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
      obtain ⟨haT, haM⟩ := mem_inter.1 ha1
      rcases mem_union.1 haT with haR | haP
      · exact mem_erase.2 ⟨fun e => p.irrefl _ (e ▸ ha2), mem_inter.2 ⟨haR, haM⟩⟩
      · exact absurd ((hPM a haP haM).2 u hu) (lt_asymm' p ha2)
    have h1 := card_le_card hsub
    rw [card_erase_of_mem (mem_inter.2 ⟨hu, huM⟩)] at h1
    have hposM : 0 < (Ro ∩ M).card := card_pos.2 ⟨u, mem_inter.2 ⟨hu, huM⟩⟩
    have hnoP : ∀ x ∈ Pc, ¬ p.lt (some x) (some u) := by
      intro x hx hxu
      rcases hP x hx with ⟨-, hall⟩ | ⟨-, -, hmaj⟩
      · exact lt_asymm' p (hall u hu) hxu
      · omega
    have habove : above p T u ⊆ Ro.erase u := by
      intro a ha
      obtain ⟨haT, hau⟩ := mem_above.1 ha
      rcases mem_union.1 haT with haR | haP
      · exact mem_erase.2 ⟨fun e => p.irrefl _ (e ▸ hau), haR⟩
      · exact absurd hau (hnoP a haP)
    rw [union_eq_right.2 hRab]
    have h2 := card_le_card habove
    rw [card_erase_of_mem hu] at h2
    omega
  · right
    refine ⟨mem_union_left _ hu, ?_⟩
    have hnoP : ∀ x ∈ Pc, ¬ p.lt (some x) (some u) := fun x hx hxu =>
      lt_asymm' p (hPmaj x hx u (mem_sdiff.2 ⟨hu, huM⟩)) hxu
    have hRP : ∀ x ∈ R, x ∉ Pc := by
      intro x hxR hxP
      have hxM := reserveStage_subset_minority T hxR
      obtain ⟨hfull, hall⟩ := hPM x hxP hxM
      have hsub : Ro ∩ M ⊆ R.erase x := by
        intro w hw
        obtain ⟨hwRo, hwM⟩ := mem_inter.1 hw
        exact mem_erase.2 ⟨fun e => disjoint_left.1 hdisj hwRo (e ▸ hxP),
          mem_reserveStage_of_lt hxR (mem_union_left _ hwRo) hwM (hall w hwRo)⟩
      have h1 := card_le_card hsub
      rw [card_erase_of_mem hxR] at h1
      have hposR : 0 < R.card := card_pos.2 ⟨x, hxR⟩
      omega
    have hsub : R ∪ above p T u ⊆ Ro.erase u := by
      intro a ha
      rcases mem_union.1 ha with haR | haA
      · rcases mem_union.1 (reserveStage_subset T haR) with haRo | haP
        · exact mem_erase.2 ⟨fun e => huM (e ▸ reserveStage_subset_minority T haR), haRo⟩
        · exact absurd haP (hRP a haR)
      · obtain ⟨haT, hau⟩ := mem_above.1 haA
        rcases mem_union.1 haT with haRo | haP
        · exact mem_erase.2 ⟨fun e => p.irrefl _ (e ▸ hau), haRo⟩
        · exact absurd hau (hnoP a haP)
    have h2 := card_le_card hsub
    rw [card_erase_of_mem hu] at h2
    omega

theorem card_reserveChoice_le (hacc : ∀ a : S, p.lt (some a) none) (hrq : r ≤ q)
    (t : Finset S) : (reserveChoice p q r M t).card ≤ q := by
  classical
  rw [card_reserveChoice hacc, card_reserveStage hacc]
  omega

end Choice

/-! ### School choice problems -/

/-- **School choice problem with minority and majority students.** Finitely many students `S` and
schools `C`. Each student has a strict preference over the schools and her outside option `none`.
Each school has a strict priority order over the students and an empty seat `none`, under which
every student is acceptable, and a capacity; there are at least as many seats as students. The
students are partitioned into the minority students `minority` and the majority students, the
others.

Source: I. E. Hafalir, M. B. Yenmez and M. A. Yildirim, *Effective affirmative action in school
choice*, Theoretical Economics 8 (2013), Section 2. -/
structure Problem (S C : Type*) [Fintype S] [Fintype C] where
  /-- Student `s`'s strict preference over the schools and her outside option `none`. -/
  pref : MPrefsSingle S C
  /-- School `c`'s strict priority order over the students and an empty seat `none`. -/
  prio : WPrefsSingle S C
  /-- Every student is acceptable to every school. -/
  prio_acceptable : ∀ c s, (prio c).lt (some s) none
  /-- School `c`'s capacity. -/
  cap : C → ℕ
  /-- There are at least as many seats as students. -/
  card_le_sum_cap : Fintype.card S ≤ ∑ c, cap c
  /-- The minority students; the others are the majority students. -/
  minority : Finset S

namespace Problem

variable {S C : Type*} [Fintype S] [Fintype C] [DecidableEq S] (P : Problem S C)

/-- **Individually rational matching.** In a school choice problem, a matching is individually
rational if no student prefers her outside option to her school.

Source: I. E. Hafalir, M. B. Yenmez and M. A. Yildirim, *Effective affirmative action in school
choice*, Theoretical Economics 8 (2013), Section 2. -/
def IsIndividuallyRational (μ : Assignment S C P.cap) : Prop :=
  ∀ s, ¬ (P.pref s).lt none (μ.assign s)

/-- **Pareto domination.** In a school choice problem, a matching `ν` Pareto dominates a matching
`μ` if every student weakly prefers her school at `ν` to her school at `μ` and some student
strictly prefers it.

Source: I. E. Hafalir, M. B. Yenmez and M. A. Yildirim, *Effective affirmative action in school
choice*, Theoretical Economics 8 (2013), Section 2. -/
def ParetoDominates (ν μ : Assignment S C P.cap) : Prop :=
  (∀ s, ¬ (P.pref s).lt (μ.assign s) (ν.assign s)) ∧ ∃ s, (P.pref s).lt (ν.assign s) (μ.assign s)

/-- **Pareto domination for the minority students.** In a school choice problem, a matching `ν`
Pareto dominates a matching `μ` for the minority students if every minority student weakly prefers
her school at `ν` to her school at `μ` and some minority student strictly prefers it.

Source: I. E. Hafalir, M. B. Yenmez and M. A. Yildirim, *Effective affirmative action in school
choice*, Theoretical Economics 8 (2013), Section 2. -/
def ParetoDominatesForMinorities (ν μ : Assignment S C P.cap) : Prop :=
  (∀ s ∈ P.minority, ¬ (P.pref s).lt (μ.assign s) (ν.assign s)) ∧
    ∃ s ∈ P.minority, (P.pref s).lt (ν.assign s) (μ.assign s)

/-- **Feasibility under majority quotas.** In a school choice problem, a matching is feasible under
the majority quotas `qM` if the number of majority students at every school is at most its majority
quota.

Source: I. E. Hafalir, M. B. Yenmez and M. A. Yildirim, *Effective affirmative action in school
choice*, Theoretical Economics 8 (2013), Section 2. -/
def IsFeasibleQuotas (qM : C → ℕ) (μ : Assignment S C P.cap) : Prop :=
  ∀ c, (roster μ.assign c \ P.minority).card ≤ qM c

/-- **Stability under majority quotas.** In a school choice problem, a matching `μ` is stable under
the majority quotas `qM` if it is feasible under them and individually rational, and whenever a
student `s` prefers a school `c` to her school at `μ`, either (i) `c` is full and every student of
`c` has higher priority at `c` than `s`, or (ii) `s` is a majority student, every majority student
of `c` has higher priority at `c` than `s`, and the number of majority students at the school equals
its majority quota.

Source: I. E. Hafalir, M. B. Yenmez and M. A. Yildirim, *Effective affirmative action in school
choice*, Theoretical Economics 8 (2013), Section 2. -/
def IsStableQuotas (qM : C → ℕ) (μ : Assignment S C P.cap) : Prop :=
  P.IsFeasibleQuotas qM μ ∧ P.IsIndividuallyRational μ ∧
    ∀ s c, (P.pref s).lt (some c) (μ.assign s) →
      ((roster μ.assign c).card = P.cap c ∧
          ∀ t ∈ roster μ.assign c, (P.prio c).lt (some t) (some s)) ∨
        (s ∉ P.minority ∧
          (∀ t ∈ roster μ.assign c \ P.minority, (P.prio c).lt (some t) (some s)) ∧
          (roster μ.assign c \ P.minority).card = qM c)

/-- **Stability under minority reserves.** In a school choice problem, a matching `μ` is stable
under the minority reserves `rm` if it is individually rational and whenever a student `s` prefers a
school `c` to her school at `μ`, the school `c` is full and either (i) `s` is a minority student,
every student of `c` has higher priority at `c` than `s`, and the number of minority students at the
school reaches its reserve or all its students are minority; or (ii) `s` is a majority student, the
number of minority students at the school exceeds its reserve and every student of `c` has higher
priority at `c` than `s`; or (iii) `s` is a majority student, the number of minority students at the
school is at most its reserve and every majority student of `c` has higher priority at `c` than `s`.

Source: introduced here, for the stability under minority reserves of I. E. Hafalir,
M. B. Yenmez and M. A. Yildirim, *Effective affirmative action in school choice*, Theoretical
Economics 8 (2013), Section 2, whose condition (i) is printed there without the clause on the
minority students of `c`. -/
def IsStableReserves (rm : C → ℕ) (μ : Assignment S C P.cap) : Prop :=
  P.IsIndividuallyRational μ ∧
    ∀ s c, (P.pref s).lt (some c) (μ.assign s) →
      (roster μ.assign c).card = P.cap c ∧
        ((s ∈ P.minority ∧ (∀ t ∈ roster μ.assign c, (P.prio c).lt (some t) (some s)) ∧
            (rm c ≤ (roster μ.assign c ∩ P.minority).card ∨ roster μ.assign c ⊆ P.minority)) ∨
          (s ∉ P.minority ∧ rm c < (roster μ.assign c ∩ P.minority).card ∧
            ∀ t ∈ roster μ.assign c, (P.prio c).lt (some t) (some s)) ∨
          (s ∉ P.minority ∧ (roster μ.assign c ∩ P.minority).card ≤ rm c ∧
            ∀ t ∈ roster μ.assign c \ P.minority, (P.prio c).lt (some t) (some s)))

-- When each school's reserve is at most its capacity, a matching is stable under minority reserves
-- exactly when it is individually rational and no student who prefers a school to her assignment is
-- chosen from that school's roster together with her.
theorem isStableReserves_iff_not_mem_reserveChoice (rm : C → ℕ) (hrm : ∀ c, rm c ≤ P.cap c)
    (μ : Assignment S C P.cap) :
    P.IsStableReserves rm μ ↔ P.IsIndividuallyRational μ ∧
      ∀ s c, (P.pref s).lt (some c) (μ.assign s) →
        s ∉ reserveChoice (P.prio c) (P.cap c) (rm c) P.minority (insert s (roster μ.assign c)) :=
  and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun c => imp_congr_right fun _ =>
    (not_mem_reserveChoice_iff (P.prio_acceptable c) (hrm c) (μ.capacity c)).symm

/-! ### The market with contracts -/

variable [DecidableEq C]

-- School `c` chooses the contracts of the students it chooses among those offering it one.
noncomputable def reservesChoice (rm : C → ℕ) (c : C) (T : Finset (S × C)) : Finset (S × C) :=
  (reserveChoice (P.prio c) (P.cap c) (rm c) P.minority (applicants T c)).image fun s => (s, c)

variable {P} in
theorem mem_reservesChoice {rm : C → ℕ} {c : C} {T : Finset (S × C)} {x : S × C} :
    x ∈ P.reservesChoice rm c T ↔
      x.2 = c ∧ x.1 ∈ reserveChoice (P.prio c) (P.cap c) (rm c) P.minority (applicants T c) := by
  obtain ⟨s, d⟩ := x
  simp only [reservesChoice, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, rfl, rfl⟩; exact ⟨rfl, ha⟩
  · rintro ⟨rfl, h⟩; exact ⟨s, h, rfl, rfl⟩

-- The market with contracts of the problem with minority reserves `rm`: one contract `(s, c)` per
-- student and school, students choosing by their preferences and schools by `reserveChoice`.
noncomputable def reservesMarket (rm : C → ℕ) : Market S C (S × C) where
  doctor := Prod.fst
  hospital := Prod.snd
  dpref s := (prefList (P.pref s)).map fun c => (s, c)
  dpref_doctor _ x hx := by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    rfl
  choose := P.reservesChoice rm
  choose_subset c T x hx := by
    obtain ⟨h1, h2⟩ := mem_reservesChoice.1 hx
    have := mem_applicants.1 (reserveChoice_subset _ h2)
    rw [← h1] at this
    exact this
  hospital_of_mem_choose c T x hx := (mem_reservesChoice.1 hx).1
  doctor_injOn_choose c T x hx y hy h :=
    Prod.ext h ((mem_reservesChoice.1 hx).1.trans (mem_reservesChoice.1 hy).1.symm)
  choose_irc c T₁ T₂ h₁ h₂ := by
    unfold reservesChoice
    rw [reserveChoice_irc (P.prio_acceptable c) (u := applicants T₁ c) (t := applicants T₂ c) ?_
      (applicants_mono h₂ c)]
    intro s hs
    exact mem_applicants.2 (h₁ (mem_reservesChoice.2 ⟨rfl, hs⟩))

theorem substitutes_reservesMarket (rm : C → ℕ) : (P.reservesMarket rm).Substitutes := by
  intro c T₁ T₂ h x hx
  obtain ⟨hx₂, hx₁⟩ := mem_inter.1 hx
  obtain ⟨hc, hs⟩ := mem_reservesChoice.1 hx₂
  refine mem_reservesChoice.2 ⟨hc, reserveChoice_substitutes (P.prio_acceptable c)
    (applicants_mono h c) ?_ hs⟩
  rw [mem_applicants, ← hc]
  exact hx₁

theorem doctorChoice_reservesMarket (rm : C → ℕ) :
    (P.reservesMarket rm).doctorChoice = (admissionsMarket P.cap P.pref P.prio).doctorChoice :=
  rfl

theorem chooseD_reservesMarket (rm : C → ℕ) :
    (P.reservesMarket rm).chooseD = (admissionsMarket P.cap P.pref P.prio).chooseD :=
  rfl

private theorem mem_chooseD_reservesMarket {rm : C → ℕ} {T : Finset (S × C)} {x : S × C} :
    x ∈ (P.reservesMarket rm).chooseD T ↔ x ∈ T ∧ (P.pref x.1).lt (some x.2) none ∧
      ∀ d, (x.1, d) ∈ T → ¬ (P.pref x.1).lt (some d) (some x.2) := by
  rw [chooseD_reservesMarket]
  exact mem_chooseD_admissions

private theorem doctorChoice_reservesMarket_eq_some_iff {rm : C → ℕ} {s : S} {T : Finset (S × C)}
    {x : S × C} :
    (P.reservesMarket rm).doctorChoice s T = some x ↔ x.1 = s ∧ x ∈ T ∧
      (P.pref s).lt (some x.2) none ∧ ∀ d, (s, d) ∈ T → ¬ (P.pref s).lt (some d) (some x.2) := by
  rw [doctorChoice_reservesMarket]
  exact doctorChoice_admissions_eq_some_iff

private theorem doctorChoice_reservesMarket_eq_none_iff {rm : C → ℕ} {s : S} {T : Finset (S × C)} :
    (P.reservesMarket rm).doctorChoice s T = none ↔
      ∀ d, (s, d) ∈ T → ¬ (P.pref s).lt (some d) none := by
  rw [doctorChoice_reservesMarket]
  exact doctorChoice_admissions_eq_none_iff

/-! ### Deferred acceptance with minority reserves -/

-- The school of student `s` in a set of contracts.
noncomputable def schoolOf (Y : Finset (S × C)) (s : S) : Option C :=
  open Classical in if h : ∃ c, (s, c) ∈ Y then some h.choose else none

omit [Fintype S] in
theorem schoolOf_eq_some_iff {Y : Finset (S × C)} (hY : ∀ x ∈ Y, ∀ y ∈ Y, x.1 = y.1 → x = y)
    {s : S} {c : C} : schoolOf Y s = some c ↔ (s, c) ∈ Y := by
  classical
  by_cases h : ∃ c, (s, c) ∈ Y
  · simp only [schoolOf, h, ↓reduceDIte, Option.some.injEq]
    constructor
    · rintro rfl; exact h.choose_spec
    · intro hc; exact (Prod.mk.inj (hY _ h.choose_spec _ hc rfl)).2
  · simp only [schoolOf, h, ↓reduceDIte, reduceCtorEq, false_iff]
    exact fun hc => h ⟨c, hc⟩

-- The matching whose contracts form a stable set of the market with minority reserves.
noncomputable def ofStable (rm : C → ℕ) (hrm : ∀ c, rm c ≤ P.cap c) (Y : Finset (S × C))
    (hY : (P.reservesMarket rm).IsStable Y) : Assignment S C P.cap where
  assign := schoolOf Y
  capacity c := by
    have hsub : roster (schoolOf Y) c ⊆
        reserveChoice (P.prio c) (P.cap c) (rm c) P.minority (applicants Y c) := by
      intro s hs
      have hY' : (s, c) ∈ Y := (schoolOf_eq_some_iff hY.isAllocation).1 (mem_roster.1 hs)
      have hm : (s, c) ∈ (P.reservesMarket rm).chooseH Y := by rw [hY.2.1]; exact hY'
      exact (mem_reservesChoice.1 (Market.mem_chooseH.1 hm)).2
    exact (card_le_card hsub).trans (card_reserveChoice_le (P.prio_acceptable c) (hrm c) _)

theorem graph_ofStable (rm : C → ℕ) (hrm : ∀ c, rm c ≤ P.cap c) (Y : Finset (S × C))
    (hY : (P.reservesMarket rm).IsStable Y) : graph (P.ofStable rm hrm Y hY).assign = Y := by
  ext x
  rw [mem_graph]
  exact schoolOf_eq_some_iff hY.isAllocation

/-- **Deferred acceptance with minority reserves.** Assume each school's minority reserve is at most
its capacity. In a school choice problem, the matching produced by the student-proposing deferred
acceptance algorithm with minority reserves `rm`. A school first chooses the highest-priority
minority applicants, up to its reserve (all of them if there are fewer), then the highest-priority
applicants among the rest, up to its capacity. Each student's school is that of her contract in the
student-optimal stable set of the market with one contract per student and school in which schools
choose this way: the outcome of the student-offering algorithm of matching with contracts, in which
each school chooses from all the contracts offered to it so far (`Contracts.Market.doctorOptimal`).

Source: introduced here, for the deferred acceptance algorithm with minority reserves of
I. E. Hafalir, M. B. Yenmez and M. A. Yildirim, *Effective affirmative action in school choice*,
Theoretical Economics 8 (2013), Section 3, which is stated there with each school choosing from
its new applicants together with the students it holds. -/
noncomputable def daReserves (rm : C → ℕ) (hrm : ∀ c, rm c ≤ P.cap c) : Assignment S C P.cap :=
  P.ofStable rm hrm _ (Market.isStable_doctorOptimal (P.substitutes_reservesMarket rm))

theorem graph_daReserves (rm : C → ℕ) (hrm : ∀ c, rm c ≤ P.cap c) :
    graph (P.daReserves rm hrm).assign = (P.reservesMarket rm).doctorOptimal :=
  P.graph_ofStable rm hrm _ _

/-! ### Stability of deferred acceptance with minority reserves -/

-- The matching of a stable set of contracts of the market with minority reserves is stable under
-- the minority reserves.
theorem isStableReserves_of_isStable_graph (rm : C → ℕ) (hrm : ∀ c, rm c ≤ P.cap c)
    (ν : Assignment S C P.cap) (hY : (P.reservesMarket rm).IsStable (graph ν.assign)) :
    P.IsStableReserves rm ν := by
  classical
  obtain ⟨hD, -, hnb⟩ := hY
  have hacc : ∀ s c, ν.assign s = some c → (P.pref s).lt (some c) none := by
    intro s c hs
    have hm : (s, c) ∈ (P.reservesMarket rm).chooseD (graph ν.assign) := by
      rw [hD]; exact mem_graph.2 hs
    exact (P.mem_chooseD_reservesMarket.1 hm).2.1
  have hir : P.IsIndividuallyRational ν := by
    intro s h
    cases hs : ν.assign s with
    | none => rw [hs] at h; exact (P.pref s).irrefl _ h
    | some c => rw [hs] at h; exact lt_asymm' _ (hacc s c hs) h
  refine ⟨hir, fun s c hpref => ?_⟩
  have hnot : ν.assign s ≠ some c := fun h => by
    rw [h] at hpref; exact (P.pref s).irrefl _ hpref
  refine (not_mem_reserveChoice_iff (P.prio_acceptable c) (hrm c) (ν.capacity c)).1
    fun hch => ?_
  set m := P.reservesMarket rm with hm
  have hcacc : (P.pref s).lt (some c) none := by
    cases h : ν.assign s with
    | none => rw [h] at hpref; exact hpref
    | some d => rw [h] at hpref; exact (P.pref s).trans hpref (hacc s d h)
  obtain ⟨Z, hZdef⟩ : ∃ Z, Z = m.choose c (insert (s, c) (graph ν.assign)) := ⟨_, rfl⟩
  have hZsub : Z ⊆ insert (s, c) (graph ν.assign) := by
    rw [hZdef]; exact m.choose_subset _ _
  have hZc : ∀ z ∈ Z, z.2 = c := by
    intro z hz; rw [hZdef] at hz; exact m.hospital_of_mem_choose _ _ z hz
  have h1 : Z = m.choose c (graph ν.assign ∪ Z) := by
    rw [m.choose_irc c _ _ (by rw [← hZdef]; exact subset_union_right)
      (union_subset (subset_insert _ _) hZsub), hZdef]
  have h2 : Z ⊆ m.chooseD (graph ν.assign ∪ Z) := by
    intro z hz
    obtain ⟨t, e⟩ := z
    have hec : e = c := hZc _ hz
    rw [hec] at hz ⊢
    have hmem := hZsub hz
    refine P.mem_chooseD_reservesMarket.2 ⟨mem_union_right _ hz, ?_, fun d hd => ?_⟩
    · rcases mem_insert.1 hmem with h | h
      · cases h; exact hcacc
      · exact hacc _ _ (mem_graph.1 h)
    · rcases mem_insert.1 hmem with h | h
      · cases h
        rcases mem_union.1 hd with hdY | hdZ
        · have had : ν.assign s = some d := mem_graph.1 hdY
          rw [had] at hpref
          exact lt_asymm' _ hpref
        · have hdc : d = c := hZc _ hdZ
          rw [hdc]; exact (P.pref _).irrefl _
      · have hat : ν.assign t = some c := mem_graph.1 h
        rcases mem_union.1 hd with hdY | hdZ
        · have hdt : ν.assign t = some d := mem_graph.1 hdY
          rw [Option.some.inj (hdt.symm.trans hat)]; exact (P.pref _).irrefl _
        · have hdc : d = c := hZc _ hdZ
          rw [hdc]; exact (P.pref _).irrefl _
  have h3 := hnb c Z h1 h2
  have happ : applicants (insert (s, c) (graph ν.assign)) c = insert s (roster ν.assign c) := by
    ext u; simp [mem_roster]
  have hxZ : (s, c) ∈ Z := by
    rw [hZdef]
    refine mem_reservesChoice.2 ⟨rfl, ?_⟩
    rw [happ]; exact hch
  rw [h3] at hxZ
  exact hnot (mem_graph.1 (m.choose_subset _ _ hxZ))

-- Deferred acceptance with minority reserves gives a matching stable under the reserves.
theorem isStableReserves_daReserves (rm : C → ℕ) (hrm : ∀ c, rm c ≤ P.cap c) :
    P.IsStableReserves rm (P.daReserves rm hrm) := by
  refine P.isStableReserves_of_isStable_graph rm hrm _ ?_
  rw [graph_daReserves]
  exact Market.isStable_doctorOptimal (P.substitutes_reservesMarket rm)

-- When each school's minority reserve and majority quota sum to its capacity, every student weakly
-- prefers her school under deferred acceptance with minority reserves to her school at any matching
-- stable under the majority quotas.
open OrderDual in
theorem not_lt_daReserves_of_isStableQuotas {qM rm : C → ℕ} (hrm : ∀ c, rm c + qM c = P.cap c)
    {μ : Assignment S C P.cap} (hμ : P.IsStableQuotas qM μ) (s : S) :
    ¬ (P.pref s).lt (μ.assign s) ((P.daReserves rm fun c => Nat.le.intro (hrm c)).assign s) := by
  classical
  obtain ⟨hfeas, -, hq⟩ := hμ
  set m := P.reservesMarket rm with hm
  have hs : m.Substitutes := P.substitutes_reservesMarket rm
  set A : Finset (S × C) :=
    univ.filter fun x => ¬ (P.pref x.1).lt (some x.2) (μ.assign x.1) with hA
  set B : Finset (S × C) := univ.filter fun x =>
    (P.pref x.1).lt (some x.2) (μ.assign x.1) ∨ μ.assign x.1 = some x.2 with hB
  have hstep : ((A, toDual B) : Market.Offers (S × C)) ≤ m.step (A, toDual B) := by
    refine Prod.le_def.2 ⟨?_, ?_⟩
    · change A ⊆ univ \ m.rejectH B
      intro x hx
      refine mem_sdiff.2 ⟨mem_univ _, fun hrej => ?_⟩
      obtain ⟨hxB, hxn⟩ := Market.mem_rejectH.1 hrej
      have hxA : ¬ (P.pref x.1).lt (some x.2) (μ.assign x.1) := (mem_filter.1 hx).2
      have hxμ : μ.assign x.1 = some x.2 := (mem_filter.1 hxB).2.resolve_left hxA
      apply hxn
      change x ∈ P.reservesChoice rm x.2 B
      refine mem_reservesChoice.2 ⟨rfl, ?_⟩
      have happ : applicants B x.2 = roster μ.assign x.2 ∪
          univ.filter fun t => (P.pref t).lt (some x.2) (μ.assign t) := by
        ext t; simp [hB, mem_roster, or_comm]
      rw [happ]
      exact subset_reserveChoice (P.prio_acceptable x.2) (hrm x.2) (μ.capacity x.2)
        (hfeas x.2) (fun t ht => hq t x.2 (mem_filter.1 ht).2) (mem_roster.2 hxμ)
    · change toDual B ≤ toDual (univ \ m.rejectD A)
      refine toDual_le_toDual.2 fun x hx => ?_
      obtain ⟨-, hxr⟩ := mem_sdiff.1 hx
      by_cases hxA : x ∈ A
      · have hxc : x ∈ m.chooseD A := by
          by_contra hc
          exact hxr (mem_sdiff.2 ⟨hxA, hc⟩)
        obtain ⟨-, hxacc, hbest⟩ := P.mem_chooseD_reservesMarket.1 hxc
        have hxA' : ¬ (P.pref x.1).lt (some x.2) (μ.assign x.1) := (mem_filter.1 hxA).2
        refine mem_filter.2 ⟨mem_univ _, Or.inr ?_⟩
        cases hμx : μ.assign x.1 with
        | none => rw [hμx] at hxA'; exact absurd hxacc hxA'
        | some d =>
          rw [hμx] at hxA'
          have hdA : (x.1, d) ∈ A := mem_filter.2 ⟨mem_univ _, by
            change ¬ (P.pref x.1).lt (some d) (μ.assign x.1)
            rw [hμx]; exact (P.pref _).irrefl _⟩
          by_contra hne
          rcases (P.pref x.1).total (show some x.2 ≠ some d from fun e => hne e.symm) with h | h
          · exact hxA' h
          · exact hbest d hdA h
      · refine mem_filter.2 ⟨mem_univ _, Or.inl ?_⟩
        by_contra h
        exact hxA (mem_filter.2 ⟨mem_univ _, h⟩)
  have hmono : Monotone m.step := fun a b hab => (m.stepHom hs).monotone hab
  have hle : ((A, toDual B) : Market.Offers (S × C)) ≤ m.doctorOffers := by
    have h1 : ∀ n, ((A, toDual B) : Market.Offers (S × C)) ≤ m.step^[n] (A, toDual B) := by
      intro n
      induction n with
      | zero => exact le_rfl
      | succ n ih => rw [Function.iterate_succ_apply]; exact ih.trans (hmono.iterate n hstep)
    exact (h1 _).trans (hmono.iterate _ le_top)
  have hA' : A ⊆ m.doctorOffers.1 := (Prod.le_def.1 hle).1
  have hfix := Market.step_eq_self_iff.1 (Market.doctorOffers_isGreatest hs).1
  have hCD : m.chooseD m.doctorOffers.1 = m.doctorOptimal := (Market.fixed_spec hfix.1 hfix.2).1
  have hνY : ∀ c, (P.daReserves rm fun c => Nat.le.intro (hrm c)).assign s = some c ↔
      (s, c) ∈ m.doctorOptimal := fun c => by
    rw [← P.graph_daReserves rm fun c => Nat.le.intro (hrm c), mem_graph]
  have hdA : ∀ d, μ.assign s = some d → (s, d) ∈ A := fun d h => mem_filter.2 ⟨mem_univ _, by
    change ¬ (P.pref s).lt (some d) (μ.assign s)
    rw [h]; exact (P.pref s).irrefl _⟩
  intro hlt
  cases hνs : (P.daReserves rm fun c => Nat.le.intro (hrm c)).assign s with
  | some c =>
    rw [hνs] at hlt
    have hmem : (s, c) ∈ m.chooseD m.doctorOffers.1 := by rw [hCD]; exact (hνY c).1 hνs
    obtain ⟨-, hcacc, hbest⟩ := P.mem_chooseD_reservesMarket.1 hmem
    cases hμs : μ.assign s with
    | none => rw [hμs] at hlt; exact lt_asymm' _ hcacc hlt
    | some d => rw [hμs] at hlt; exact hbest d (hA' (hdA d hμs)) hlt
  | none =>
    rw [hνs] at hlt
    cases hμs : μ.assign s with
    | none => rw [hμs] at hlt; exact (P.pref s).irrefl _ hlt
    | some d =>
      rw [hμs] at hlt
      have hnone : m.doctorChoice s m.doctorOffers.1 = none := by
        cases hx : m.doctorChoice s m.doctorOffers.1 with
        | none => rfl
        | some x =>
          obtain ⟨hxs, hxT, hxacc, hxbest⟩ := P.doctorChoice_reservesMarket_eq_some_iff.1 hx
          obtain ⟨t, e⟩ := x
          dsimp only at hxs hxacc hxbest
          subst hxs
          have hxm : (t, e) ∈ m.chooseD m.doctorOffers.1 :=
            P.mem_chooseD_reservesMarket.2 ⟨hxT, hxacc, hxbest⟩
          rw [hCD] at hxm
          have := (hνY e).2 hxm
          rw [hνs] at this
          exact absurd this (by simp)
      exact P.doctorChoice_reservesMarket_eq_none_iff.1 hnone d (hA' (hdA d hμs)) hlt

/-! ### The results -/

omit [DecidableEq C] in
/-- **Minority reserves improve on majority quotas.** In a school choice problem, suppose that at
each school, its minority reserve and majority quota sum to its capacity. Every matching stable
under the majority quotas is either stable under the minority reserves or Pareto dominated by a
matching stable under the minority reserves.

Source: Hafalir, Yenmez and Yildirim, *Effective affirmative action in school choice*, Theoretical
Economics 8 (2013), Theorem 1. The version with the additional minority-count condition in reserve
stability is derived here. -/
theorem isStableReserves_or_exists_paretoDominates (qM rm : C → ℕ)
    (hrm : ∀ c, rm c + qM c = P.cap c) {μ : Assignment S C P.cap} (hμ : P.IsStableQuotas qM μ) :
    P.IsStableReserves rm μ ∨ ∃ ν, P.IsStableReserves rm ν ∧ P.ParetoDominates ν μ := by
  classical
  have hrm' : ∀ c, rm c ≤ P.cap c := fun c => Nat.le.intro (hrm c)
  have hν := P.isStableReserves_daReserves rm hrm'
  have hdom := P.not_lt_daReserves_of_isStableQuotas hrm hμ
  by_cases h : ∀ s, (P.daReserves rm hrm').assign s = μ.assign s
  · left
    have he : P.daReserves rm hrm' = μ := Assignment.ext (funext h)
    rw [← he]
    exact hν
  · right
    obtain ⟨s, hs⟩ := not_forall.1 h
    exact ⟨_, hν, hdom, s, lt_of_not_lt' (P.pref s) hs (hdom s)⟩

omit [DecidableEq C] in
/-- **Reserves at most the minority counts keep a stable matching stable.** Suppose a matching is
stable without affirmative action and each school's reserve is at most the number of minority
students assigned to it. Then the same matching is stable under those reserves.

Source: Hafalir, Yenmez and Yildirim, *Effective affirmative action in school choice*, Theoretical
Economics 8 (2013), Proposition 3. The printed stability test omits the extra condition for a
minority applicant; here the reserve-count hypothesis already implies it at every school. -/
theorem isStableReserves_of_isStable (rm : C → ℕ) {μ : Assignment S C P.cap}
    (hμ : IsStable P.pref P.prio μ) (hrm : ∀ c, rm c ≤ (roster μ.assign c ∩ P.minority).card) :
    P.IsStableReserves rm μ := by
  obtain ⟨hirS, -, hnb⟩ := hμ
  refine ⟨hirS, fun s c hpref => ?_⟩
  have hnot : μ.assign s ≠ some c := fun h => by
    rw [h] at hpref; exact (P.pref s).irrefl _ hpref
  have hfull : (roster μ.assign c).card = P.cap c := by
    by_contra hne
    exact hnb s c ⟨hpref, Or.inl ⟨lt_of_le_of_ne (μ.capacity c) hne, P.prio_acceptable c s⟩⟩
  have habove : ∀ t ∈ roster μ.assign c, (P.prio c).lt (some t) (some s) := by
    intro t ht
    have hts : t ≠ s := fun e => hnot (e ▸ mem_roster.1 ht)
    exact lt_of_not_lt' _ (fun e => hts (Option.some.inj e))
      fun h => hnb s c ⟨hpref, Or.inr ⟨t, mem_roster.1 ht, h⟩⟩
  refine ⟨hfull, ?_⟩
  by_cases hsM : s ∈ P.minority
  · exact Or.inl ⟨hsM, habove, Or.inl (hrm c)⟩
  · by_cases hlt : rm c < (roster μ.assign c ∩ P.minority).card
    · exact Or.inr (Or.inl ⟨hsM, hlt, habove⟩)
    · exact Or.inr (Or.inr ⟨hsM, not_lt.1 hlt, fun t ht => habove t (mem_sdiff.1 ht).1⟩)

/-! ### Matching mechanisms -/

/-- **Matching mechanism.** In a school choice problem, a matching mechanism maps each profile of
student preferences to a matching for the capacities of the problem.

Source: I. E. Hafalir, M. B. Yenmez and M. A. Yildirim, *Effective affirmative action in school
choice*, Theoretical Economics 8 (2013), Section 2. -/
abbrev Mechanism := MPrefsSingle S C → Assignment S C P.cap

/-- **Deferred acceptance mechanism with minority reserves.** Assume each school's minority reserve
is at most its capacity. For each reported student preference profile, use the cumulative-offer
matching defined by `daReserves`, keeping the schools' priorities and capacities and the minority
set fixed.

Source: introduced here as the cumulative-offer counterpart of the algorithm of Hafalir, Yenmez
and Yildirim, *Effective affirmative action in school choice*, Theoretical Economics 8 (2013),
Section 3. Equality with that procedure is not proved here. -/
noncomputable def daReservesMechanism (rm : C → ℕ) (hrm : ∀ c, rm c ≤ P.cap c) : P.Mechanism :=
  fun sp => { P with pref := sp }.daReserves rm hrm

/-- **Strategy-proof mechanism.** A matching mechanism `φ` is strategy-proof if no student `s`, by
reporting a preference `T` instead of her preference in a profile `sp` while the others report
theirs, gets an assignment she strictly prefers under her true preference to her assignment under
truthful reporting.

Source: I. E. Hafalir, M. B. Yenmez and M. A. Yildirim, *Effective affirmative action in school
choice*, Theoretical Economics 8 (2013), Section 2. -/
def IsStrategyProof (φ : P.Mechanism) : Prop :=
  ∀ (sp : MPrefsSingle S C) (s : S) (T : StrictTotalOrder (Option C)),
    ¬ (sp s).lt ((φ (Function.update sp s T)).assign s) ((φ sp).assign s)

/-- **Weakly group strategy-proof mechanism.** A matching mechanism `φ` is weakly group
strategy-proof if no nonempty group `G` of students, by reporting the preferences of a profile
`sp'` instead of their preferences in a profile `sp` while the others report theirs, makes every
member of `G` strictly better off under her preference in `sp`.

Source: introduced here, for the weak group strategy-proofness of I. E. Hafalir, M. B. Yenmez
and M. A. Yildirim, *Effective affirmative action in school choice*, Theoretical Economics 8
(2013), Section 2, which is stated there for every group, the empty one included. -/
def IsWeaklyGroupStrategyProof (φ : P.Mechanism) : Prop :=
  ∀ (sp sp' : MPrefsSingle S C) (G : Finset S), G.Nonempty →
    ¬ ∀ s ∈ G, (sp s).lt ((φ fun t => if t ∈ G then sp' t else sp t).assign s) ((φ sp).assign s)

/-- **Strongly group strategy-proof mechanism.** A matching mechanism `φ` is strongly group
strategy-proof if no group `G` of students, by reporting the preferences of a profile `sp'`
instead of their preferences in a profile `sp` while the others report theirs, makes every member
of `G` weakly better off and some member strictly better off under their preferences in `sp`.

Source: I. E. Hafalir, M. B. Yenmez and M. A. Yildirim, *Effective affirmative action in school
choice*, Theoretical Economics 8 (2013), Section 2. -/
def IsStronglyGroupStrategyProof (φ : P.Mechanism) : Prop :=
  ∀ (sp sp' : MPrefsSingle S C) (G : Finset S),
    ¬ ((∀ s ∈ G, ¬ (sp s).lt ((φ sp).assign s)
        ((φ fun t => if t ∈ G then sp' t else sp t).assign s)) ∧
      ∃ s ∈ G, (sp s).lt ((φ fun t => if t ∈ G then sp' t else sp t).assign s)
        ((φ sp).assign s))

end Problem

end MathlibExt.GameTheory.Matching.MinorityReserves
