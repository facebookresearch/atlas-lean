/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.MinorityReserves
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Deferred acceptance with minority reserves, step by step

The student-proposing deferred acceptance algorithm with minority reserves of Hafalir, Yenmez and
Yildirim, run as in their Section 3: in each step every student rejected in the previous step
applies to her next acceptable school, and each school chooses by its reserve rule from its new
applicants together with the students it holds. The algorithm stops at the first step with no
rejection.

## Main definitions

* `Problem.daReservesSteps`: the matching produced by the algorithm.

## Main results

* `Problem.stopStep_le`: there is a step with no rejection after at most `|S| * |C|` steps with
  rejections, as no student applies twice to the same school.
* `Problem.daReservesSteps_eq_daReserves`: the matching is the one `Problem.daReserves` reads off
  the student-optimal stable set of contracts of the market with minority reserves. In particular it
  is stable under the minority reserves (`Problem.isStableReserves_daReservesSteps`).

## Implementation notes

* **State.** The state after a number of steps records, for each student `s`, the set of schools
  that have rejected her. Student `s` applies to her most preferred acceptable school among the
  others (`Problem.applyTo`), and a school keeps, by `reserveChoice`, some of the students who apply
  to it (`Problem.keptBy`). A student who applies to a school and is not kept adds it to the schools
  that have rejected her (`Problem.daStep`).
* **Held plus new.** A student kept by a school in one step applies to it again in the next, and a
  rejected student applies to her next acceptable school. The students applying to a school in a
  step are then those it holds together with its new applicants, as in the source.
* **Stopping.** Each step with a rejection adds a school to some student's rejections, and no
  student is rejected twice by the same school: some step has no rejection
  (`Problem.exists_daStep_eq`). The matching gives each student the school she applies to at the
  first such step, where every applicant is kept.
* **The cumulative-offer form.** `Problem.daReserves` reads the matching off the student-optimal
  stable set of the market with contracts `Problem.reservesMarket`. The reserve choice satisfies
  substitutes and the irrelevance of rejected contracts, and what a school keeps in a step is its
  choice from all the students who have applied to it so far
  (`Problem.keptBy_eq_reserveChoice_offersTo`). The matching of the steps is then a stable set of
  contracts (`Problem.isStable_graph_daReservesSteps`), and no student is rejected by a school she
  holds in a stable set (`Problem.notMem_of_mem_rejectionsAfter`). Together with the
  student-optimality of `Contracts.Market.doctorOptimal`, this gives the equality.

## References

* I. E. Hafalir, M. B. Yenmez and M. A. Yildirim, *Effective affirmative action in school choice*,
  Theoretical Economics 8 (2013), 325–363 (the published version, open access, the version read):
  Section 3 (p. 333).
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.MinorityReserves

open Finset MathlibExt.Order MathlibExt.GameTheory.Matching.CollegeAdmissions
  MathlibExt.GameTheory.Matching.Contracts MathlibExt.GameTheory.Matching.Contracts.Admissions

namespace Problem

variable {S C : Type*} [Fintype S] [Fintype C] [DecidableEq S] [DecidableEq C] (P : Problem S C)

/-! ### One step of the algorithm -/

-- The school student `s` applies to when the schools of `R s` have rejected her: her most
-- preferred acceptable school among the others, if there is one.
@[nolint docBlame]
noncomputable def applyTo (R : S → Finset C) (s : S) : Option C :=
  (prefList (P.pref s)).find? fun c => decide (c ∉ R s)

-- The students applying to school `c` when the schools of `R s` have rejected each student `s`.
@[nolint docBlame]
noncomputable def applicantsOf (R : S → Finset C) (c : C) : Finset S :=
  univ.filter fun s => P.applyTo R s = some c

-- The students school `c` keeps from its applicants, by its reserve choice with reserve `rm c`.
@[nolint docBlame]
noncomputable def keptBy (rm : C → ℕ) (R : S → Finset C) (c : C) : Finset S :=
  reserveChoice (P.prio c) (P.cap c) (rm c) P.minority (P.applicantsOf R c)

-- One step: each student who applies to a school that does not keep her adds that school to the
-- schools that have rejected her.
@[nolint docBlame]
noncomputable def daStep (rm : C → ℕ) (R : S → Finset C) (s : S) : Finset C :=
  match P.applyTo R s with
  | none => R s
  | some c => if s ∈ P.keptBy rm R c then R s else insert c (R s)

-- The rejections after `k` steps, starting from none.
@[nolint docBlame]
noncomputable def rejectionsAfter (rm : C → ℕ) (k : ℕ) : S → Finset C :=
  (P.daStep rm)^[k] fun _ => ∅

variable {P}

omit [DecidableEq S] in
-- A student applies to an acceptable school that has not rejected her, and prefers it to every
-- other such school.
theorem applyTo_eq_some_iff {R : S → Finset C} {s : S} {c : C} :
    P.applyTo R s = some c ↔ c ∉ R s ∧ (P.pref s).lt (some c) none ∧
      ∀ d, d ∉ R s → ¬ (P.pref s).lt (some d) (some c) := by
  rw [applyTo, (represents_prefList (P.pref s)).find?_eq_some_iff]
  simp only [decide_eq_true_eq]

omit [DecidableEq S] in
theorem mem_applicantsOf {R : S → Finset C} {c : C} {s : S} :
    s ∈ P.applicantsOf R c ↔ P.applyTo R s = some c := by
  simp [applicantsOf]

theorem keptBy_subset (rm : C → ℕ) (R : S → Finset C) (c : C) :
    P.keptBy rm R c ⊆ P.applicantsOf R c :=
  reserveChoice_subset _

-- A step only adds rejections.
theorem subset_daStep (rm : C → ℕ) (R : S → Finset C) (s : S) : R s ⊆ P.daStep rm R s := by
  unfold daStep
  split
  · exact subset_rfl
  · split
    · exact subset_rfl
    · exact subset_insert _ _

-- A step with a rejection rejects some student by a school that had not rejected her.
theorem exists_card_lt_of_daStep_ne {rm : C → ℕ} {R : S → Finset C} (h : P.daStep rm R ≠ R) :
    ∃ s, (R s).card < (P.daStep rm R s).card := by
  obtain ⟨s, hs⟩ := Function.ne_iff.1 h
  refine ⟨s, ?_⟩
  cases hc : P.applyTo R s with
  | none => simp [daStep, hc] at hs
  | some c =>
    by_cases hk : s ∈ P.keptBy rm R c
    · simp [daStep, hc, hk] at hs
    · simp only [daStep, hc, hk, ↓reduceIte]
      rw [card_insert_of_notMem (applyTo_eq_some_iff.1 hc).1]
      omega

/-! ### Stopping -/

-- The total number of rejections.
private def total (R : S → Finset C) : ℕ :=
  ∑ s, (R s).card

omit [DecidableEq S] [DecidableEq C] in
private theorem total_le (R : S → Finset C) : total R ≤ Fintype.card S * Fintype.card C := by
  calc total R ≤ ∑ _s : S, Fintype.card C :=
        sum_le_sum fun s _ => card_le_univ (R s)
    _ = Fintype.card S * Fintype.card C := by
        simp [sum_const, card_univ]

private theorem total_lt_of_daStep_ne {rm : C → ℕ} {R : S → Finset C} (h : P.daStep rm R ≠ R) :
    total R < total (P.daStep rm R) := by
  obtain ⟨s, hs⟩ := exists_card_lt_of_daStep_ne h
  exact sum_lt_sum (fun t _ => card_le_card (subset_daStep rm R t)) ⟨s, mem_univ s, hs⟩

theorem rejectionsAfter_succ (rm : C → ℕ) (k : ℕ) :
    P.rejectionsAfter rm (k + 1) = P.daStep rm (P.rejectionsAfter rm k) :=
  Function.iterate_succ_apply' _ _ _

-- After `n` steps that all have a rejection, there are at least `n` rejections.
private theorem le_total_of_forall_lt {rm : C → ℕ} :
    ∀ n, (∀ m < n, P.daStep rm (P.rejectionsAfter rm m) ≠ P.rejectionsAfter rm m) →
      n ≤ total (P.rejectionsAfter rm n)
  | 0, _ => Nat.zero_le _
  | n + 1, h => by
    have ih := le_total_of_forall_lt n fun m hm => h m (by omega)
    rw [rejectionsAfter_succ]
    exact (Nat.succ_le_succ ih).trans (total_lt_of_daStep_ne (h n (by omega)))

variable (P)

-- Some step, after at most `|S| * |C|` steps with rejections, has no rejection.
theorem exists_daStep_eq (rm : C → ℕ) :
    ∃ k ≤ Fintype.card S * Fintype.card C,
      P.daStep rm (P.rejectionsAfter rm k) = P.rejectionsAfter rm k := by
  by_contra! h
  have := le_total_of_forall_lt (P := P) (rm := rm) (Fintype.card S * Fintype.card C + 1)
    fun m hm => h m (by omega)
  have := total_le (P.rejectionsAfter rm (Fintype.card S * Fintype.card C + 1))
  omega

-- The number of steps with a rejection before the first step with none.
@[nolint docBlame]
noncomputable def stopStep (rm : C → ℕ) : ℕ :=
  Nat.find (p := fun k => P.daStep rm (P.rejectionsAfter rm k) = P.rejectionsAfter rm k)
    ⟨_, (P.exists_daStep_eq rm).choose_spec.2⟩

theorem daStep_stopStep (rm : C → ℕ) :
    P.daStep rm (P.rejectionsAfter rm (P.stopStep rm)) = P.rejectionsAfter rm (P.stopStep rm) :=
  Nat.find_spec (p := fun k => P.daStep rm (P.rejectionsAfter rm k) = P.rejectionsAfter rm k) _

-- The algorithm stops after at most `|S| * |C|` steps with rejections.
theorem stopStep_le (rm : C → ℕ) : P.stopStep rm ≤ Fintype.card S * Fintype.card C := by
  obtain ⟨k, hk, hfix⟩ := P.exists_daStep_eq rm
  exact (Nat.find_min' _ hfix).trans hk

variable {P}

-- From a step with no rejection on, the rejections stay the same.
theorem rejectionsAfter_add_of_daStep_eq {rm : C → ℕ} {k : ℕ}
    (h : P.daStep rm (P.rejectionsAfter rm k) = P.rejectionsAfter rm k) :
    ∀ j, P.rejectionsAfter rm (k + j) = P.rejectionsAfter rm k
  | 0 => rfl
  | j + 1 => by
    rw [← Nat.add_assoc, rejectionsAfter_succ, rejectionsAfter_add_of_daStep_eq h j, h]

-- The rejections at the stop are those at any step with no rejection.
theorem rejectionsAfter_stopStep_eq {rm : C → ℕ} {k : ℕ}
    (h : P.daStep rm (P.rejectionsAfter rm k) = P.rejectionsAfter rm k) :
    P.rejectionsAfter rm (P.stopStep rm) = P.rejectionsAfter rm k := by
  have hle : P.stopStep rm ≤ k :=
    Nat.find_min' (p := fun k => P.daStep rm (P.rejectionsAfter rm k) = P.rejectionsAfter rm k) _ h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact (rejectionsAfter_add_of_daStep_eq (P.daStep_stopStep rm) j).symm

-- At a step with no rejection, every applicant is kept.
theorem applicantsOf_subset_keptBy {rm : C → ℕ} {R : S → Finset C} (h : P.daStep rm R = R)
    (c : C) : P.applicantsOf R c ⊆ P.keptBy rm R c := by
  intro s hs
  have hc := mem_applicantsOf.1 hs
  have hfix := congrFun h s
  by_contra hk
  unfold daStep at hfix
  rw [hc] at hfix
  simp only [hk, ↓reduceIte] at hfix
  exact (applyTo_eq_some_iff.1 hc).1 (hfix ▸ mem_insert_self c (R s))

variable (P)

/-! ### The matching -/

/-- **Deferred acceptance with minority reserves.** Let $S$ be a finite set of students, with a set
$S^m \subseteq S$ of minority students, and $C$ a finite set of schools. Each student $s$ has a
strict preference $\succ_s$ over the schools and her outside option, and calls a school acceptable
if she prefers it to her outside option. Each school $c$ has a strict priority order $\succ_c$ over
the students, a capacity $q_c$ and a minority reserve $r^m_c \le q_c$, with
$\sum_{c \in C} q_c \ge |S|$. From a set $A$ of applicants, school $c$ first accepts up to $r^m_c$
minority students of $A$ of highest priority (all of them if there are fewer), then fills its
remaining seats, up to $q_c$ in all, with the students of highest priority among the rest of $A$,
and rejects the others.

In step $1$ every student applies to her most preferred acceptable school, if she has one, and each
school applies this rule to its applicants. In step $k \ge 2$, every student rejected in step
$k - 1$ applies to her most preferred acceptable school among those that have not rejected her, if
there is one, and each school applies the rule to its new applicants together with the students it
held after step $k - 1$. The algorithm stops at the first step with no rejection, and the matching
produced gives each student the school that holds her at that step, if any.

Source: I. E. Hafalir, M. B. Yenmez and M. A. Yildirim, *Effective affirmative action in school
choice*, Theoretical Economics 8 (2013), 325–363, Section 3 (p. 333; the published version, open
access, the version read). -/
noncomputable def daReservesSteps (rm : C → ℕ) (hrm : ∀ c, rm c ≤ P.cap c) :
    Assignment S C P.cap where
  assign := P.applyTo (P.rejectionsAfter rm (P.stopStep rm))
  capacity c := by
    have hroster : roster (P.applyTo (P.rejectionsAfter rm (P.stopStep rm))) c =
        P.applicantsOf (P.rejectionsAfter rm (P.stopStep rm)) c := by
      ext s
      rw [mem_roster, mem_applicantsOf]
    rw [hroster]
    exact (card_le_card (applicantsOf_subset_keptBy (P.daStep_stopStep rm) c)).trans
      (card_reserveChoice_le (P.prio_acceptable c) (hrm c) _)

variable {P} in
-- The matching gives each student the school she applies to at any step with no rejection.
theorem daReservesSteps_assign {rm : C → ℕ} (hrm : ∀ c, rm c ≤ P.cap c) {k : ℕ}
    (h : P.daStep rm (P.rejectionsAfter rm k) = P.rejectionsAfter rm k) :
    (P.daReservesSteps rm hrm).assign = P.applyTo (P.rejectionsAfter rm k) := by
  change P.applyTo (P.rejectionsAfter rm (P.stopStep rm)) = _
  rw [rejectionsAfter_stopStep_eq h]


/-! ### The cumulative-offer matching -/

variable {P}

omit [DecidableEq S] in
-- A student applies to no school exactly when every acceptable school has rejected her.
theorem applyTo_eq_none_iff {R : S → Finset C} {s : S} :
    P.applyTo R s = none ↔ ∀ d, d ∉ R s → ¬ (P.pref s).lt (some d) none := by
  rw [applyTo, (represents_prefList (P.pref s)).find?_eq_none_iff]
  simp only [decide_eq_true_eq]

-- A student kept by a school applies to it again in the next step.
theorem applyTo_succ_of_mem_keptBy {rm : C → ℕ} {k : ℕ} {s : S} {c : C}
    (h : s ∈ P.keptBy rm (P.rejectionsAfter rm k) c) :
    P.applyTo (P.rejectionsAfter rm (k + 1)) s = some c := by
  have hc : P.applyTo (P.rejectionsAfter rm k) s = some c :=
    mem_applicantsOf.1 (keptBy_subset rm _ c h)
  have hR : P.rejectionsAfter rm (k + 1) s = P.rejectionsAfter rm k s := by
    rw [rejectionsAfter_succ]
    simp [daStep, hc, h]
  unfold applyTo at hc ⊢
  rw [hR]
  exact hc

variable (P) in
-- The students who have applied to school `c` in the first `k + 1` steps.
@[nolint docBlame]
noncomputable def offersTo (rm : C → ℕ) (k : ℕ) (c : C) : Finset S :=
  (range (k + 1)).biUnion fun j => P.applicantsOf (P.rejectionsAfter rm j) c

theorem mem_offersTo {rm : C → ℕ} {k : ℕ} {c : C} {s : S} :
    s ∈ P.offersTo rm k c ↔ ∃ j ≤ k, s ∈ P.applicantsOf (P.rejectionsAfter rm j) c := by
  simp only [offersTo, mem_biUnion, mem_range, Nat.lt_succ_iff]

theorem applicantsOf_subset_offersTo {rm : C → ℕ} {k : ℕ} {c : C} :
    P.applicantsOf (P.rejectionsAfter rm k) c ⊆ P.offersTo rm k c :=
  fun _ hs => mem_offersTo.2 ⟨k, le_rfl, hs⟩

theorem offersTo_mono {rm : C → ℕ} {j k : ℕ} (hjk : j ≤ k) {c : C} :
    P.offersTo rm j c ⊆ P.offersTo rm k c := by
  intro s hs
  obtain ⟨i, hi, h⟩ := mem_offersTo.1 hs
  exact mem_offersTo.2 ⟨i, hi.trans hjk, h⟩

theorem offersTo_succ {rm : C → ℕ} {k : ℕ} {c : C} :
    P.offersTo rm (k + 1) c =
      P.offersTo rm k c ∪ P.applicantsOf (P.rejectionsAfter rm (k + 1)) c := by
  ext s
  simp only [mem_union, mem_offersTo]
  constructor
  · rintro ⟨j, hj, h⟩
    rcases Nat.lt_or_ge j (k + 1) with hlt | hge
    · exact Or.inl ⟨j, by omega, h⟩
    · exact Or.inr (by rwa [show j = k + 1 by omega] at h)
  · rintro (⟨j, hj, h⟩ | h)
    · exact ⟨j, by omega, h⟩
    · exact ⟨k + 1, le_rfl, h⟩

-- What a school keeps in a step is its choice from all the students who have applied to it so far.
theorem keptBy_eq_reserveChoice_offersTo (rm : C → ℕ) (c : C) :
    ∀ k, P.keptBy rm (P.rejectionsAfter rm k) c =
      reserveChoice (P.prio c) (P.cap c) (rm c) P.minority (P.offersTo rm k c)
  | 0 => by
    have : P.offersTo rm 0 c = P.applicantsOf (P.rejectionsAfter rm 0) c := by
      ext s
      simp only [mem_offersTo, Nat.le_zero, exists_eq_left]
    rw [keptBy, this]
  | k + 1 => by
    have ih := keptBy_eq_reserveChoice_offersTo rm c k
    rw [keptBy]
    refine reserveChoice_irc (P.prio_acceptable c) (fun t ht => ?_)
      (offersTo_succ (P := P) ▸ subset_union_right)
    have htO : t ∈ P.offersTo rm (k + 1) c := reserveChoice_subset _ ht
    rw [offersTo_succ] at htO
    rcases mem_union.1 htO with h | h
    · have hk : t ∈ P.keptBy rm (P.rejectionsAfter rm k) c := by
        rw [ih]
        exact reserveChoice_substitutes (P.prio_acceptable c) (offersTo_mono (Nat.le_succ k)) h ht
      exact mem_applicantsOf.2 (applyTo_succ_of_mem_keptBy hk)
    · exact h

-- A school that has rejected a student does not choose her from all the students who have applied
-- to it.
theorem mem_offersTo_and_notMem_of_mem_rejectionsAfter (rm : C → ℕ) :
    ∀ k s c, c ∈ P.rejectionsAfter rm k s → s ∈ P.offersTo rm k c ∧
      s ∉ reserveChoice (P.prio c) (P.cap c) (rm c) P.minority (P.offersTo rm k c)
  | 0, s, c, h => by simp [rejectionsAfter] at h
  | k + 1, s, c, h => by
    -- the property passes from step `k` to step `k + 1`
    have lift : s ∈ P.offersTo rm k c ∧
        s ∉ reserveChoice (P.prio c) (P.cap c) (rm c) P.minority (P.offersTo rm k c) →
        s ∈ P.offersTo rm (k + 1) c ∧
          s ∉ reserveChoice (P.prio c) (P.cap c) (rm c) P.minority (P.offersTo rm (k + 1) c) :=
      fun ⟨h1, h2⟩ => ⟨offersTo_mono (Nat.le_succ k) h1, fun h3 =>
        h2 (reserveChoice_substitutes (P.prio_acceptable c) (offersTo_mono (Nat.le_succ k)) h1 h3)⟩
    rw [rejectionsAfter_succ] at h
    cases ha : P.applyTo (P.rejectionsAfter rm k) s with
    | none =>
      simp only [daStep, ha] at h
      exact lift (mem_offersTo_and_notMem_of_mem_rejectionsAfter rm k s c h)
    | some d =>
      by_cases hk : s ∈ P.keptBy rm (P.rejectionsAfter rm k) d
      · simp only [daStep, ha, hk, ↓reduceIte] at h
        exact lift (mem_offersTo_and_notMem_of_mem_rejectionsAfter rm k s c h)
      · simp only [daStep, ha, hk, ↓reduceIte, mem_insert] at h
        rcases h with rfl | h
        · refine lift ⟨applicantsOf_subset_offersTo (mem_applicantsOf.2 ha), ?_⟩
          rw [← keptBy_eq_reserveChoice_offersTo]
          exact hk
        · exact lift (mem_offersTo_and_notMem_of_mem_rejectionsAfter rm k s c h)

variable (P) in
-- At the stop, every applicant of a school is kept.
theorem keptBy_stopStep (rm : C → ℕ) (c : C) :
    P.keptBy rm (P.rejectionsAfter rm (P.stopStep rm)) c =
      P.applicantsOf (P.rejectionsAfter rm (P.stopStep rm)) c :=
  (keptBy_subset rm _ c).antisymm (applicantsOf_subset_keptBy (P.daStep_stopStep rm) c)

theorem mem_graph_daReservesSteps {rm : C → ℕ} {hrm : ∀ c, rm c ≤ P.cap c} {x : S × C} :
    x ∈ graph (P.daReservesSteps rm hrm).assign ↔
      P.applyTo (P.rejectionsAfter rm (P.stopStep rm)) x.1 = some x.2 :=
  mem_graph

theorem applicants_graph_daReservesSteps {rm : C → ℕ} {hrm : ∀ c, rm c ≤ P.cap c} {c : C} :
    applicants (graph (P.daReservesSteps rm hrm).assign) c =
      P.applicantsOf (P.rejectionsAfter rm (P.stopStep rm)) c := by
  ext s
  rw [mem_applicants, mem_graph_daReservesSteps, mem_applicantsOf]

variable (P) in
-- The matching of the steps is a stable set of contracts of the market with minority reserves.
theorem isStable_graph_daReservesSteps (rm : C → ℕ) (hrm : ∀ c, rm c ≤ P.cap c) :
    (P.reservesMarket rm).IsStable (graph (P.daReservesSteps rm hrm).assign) := by
  set R := P.rejectionsAfter rm (P.stopStep rm) with hR
  set Y := graph (P.daReservesSteps rm hrm).assign with hY
  -- the choice from a school's applicants at the stop is all of them
  have hch : ∀ c, reserveChoice (P.prio c) (P.cap c) (rm c) P.minority (P.applicantsOf R c) =
      P.applicantsOf R c := fun c => P.keptBy_stopStep rm c
  refine ⟨?_, ?_, ?_⟩
  · ext x
    rw [chooseD_reservesMarket, mem_chooseD_admissions]
    refine ⟨fun h => h.1, fun hx => ⟨hx, ?_, fun d hd => ?_⟩⟩
    · exact (applyTo_eq_some_iff.1 (mem_graph_daReservesSteps.1 hx)).2.1
    · have h1 := mem_graph_daReservesSteps.1 hx
      have h2 : P.applyTo R x.1 = some d := mem_graph_daReservesSteps.1 hd
      rw [h1] at h2
      cases Option.some.inj h2
      exact (P.pref x.1).irrefl _
  · ext x
    rw [Market.mem_chooseH]
    change x ∈ P.reservesChoice rm x.2 Y ↔ x ∈ Y
    rw [mem_reservesChoice, applicants_graph_daReservesSteps, hch, mem_applicantsOf,
      mem_graph_daReservesSteps]
    exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  · intro h Z hZ hZD
    suffices hsub : Z ⊆ Y by
      rw [union_eq_left.2 hsub] at hZ
      exact hZ
    intro x hxZ
    obtain ⟨s, c⟩ := x
    by_contra hxY
    have hxC : (s, c) ∈ (P.reservesMarket rm).choose h (Y ∪ Z) := by
      rw [← hZ]
      exact hxZ
    change (s, c) ∈ P.reservesChoice rm h (Y ∪ Z) at hxC
    obtain ⟨rfl, hsC⟩ := mem_reservesChoice.1 hxC
    have hxD := hZD hxZ
    rw [chooseD_reservesMarket, mem_chooseD_admissions] at hxD
    obtain ⟨-, hacc, hbest⟩ := hxD
    -- the school has rejected the student
    have hrej : c ∈ R s := by
      by_contra hcR
      cases ha : P.applyTo R s with
      | none => exact applyTo_eq_none_iff.1 ha c hcR hacc
      | some c' =>
        have hY' : (s, c') ∈ Y := mem_graph_daReservesSteps.2 ha
        have hne : c' ≠ c := fun e => hxY (e ▸ hY')
        have h1 := hbest c' (mem_union_left _ hY')
        have h2 := (applyTo_eq_some_iff.1 ha).2.2 c hcR
        exact h1 (lt_of_not_lt' (P.pref s) (fun e => hne (Option.some.inj e)) h2)
    obtain ⟨hsO, hsnot⟩ := mem_offersTo_and_notMem_of_mem_rejectionsAfter rm _ s c hrej
    have hkept := keptBy_eq_reserveChoice_offersTo (P := P) rm c (P.stopStep rm)
    rw [P.keptBy_stopStep rm c] at hkept
    -- the school does not choose her from its students at the stop and her
    have hirc : reserveChoice (P.prio c) (P.cap c) (rm c) P.minority
        (insert s (P.applicantsOf R c)) =
          reserveChoice (P.prio c) (P.cap c) (rm c) P.minority (P.offersTo rm (P.stopStep rm) c) :=
      reserveChoice_irc (P.prio_acceptable c) (by rw [← hkept]; exact subset_insert _ _)
        (insert_subset hsO applicantsOf_subset_offersTo)
    have hsub : insert s (P.applicantsOf R c) ⊆ applicants (Y ∪ Z) c := by
      refine insert_subset (mem_applicants.2 (mem_union_right _ hxZ)) ?_
      intro t ht
      rw [mem_applicants]
      exact mem_union_left _ (mem_graph_daReservesSteps.2 (mem_applicantsOf.1 ht))
    have := reserveChoice_substitutes (P.prio_acceptable c) hsub (mem_insert_self s _) hsC
    rw [hirc] at this
    exact hsnot this

-- No student is rejected by a school that she holds in a stable set of contracts.
theorem notMem_of_mem_rejectionsAfter {rm : C → ℕ} {Z : Finset (S × C)}
    (hZ : (P.reservesMarket rm).IsStable Z) :
    ∀ k s c, c ∈ P.rejectionsAfter rm k s → (s, c) ∉ Z
  | 0, s, c, h => by simp [rejectionsAfter] at h
  | k + 1, s, c, h => by
    have ih := notMem_of_mem_rejectionsAfter hZ k
    rw [rejectionsAfter_succ] at h
    cases ha : P.applyTo (P.rejectionsAfter rm k) s with
    | none =>
      simp only [daStep, ha] at h
      exact ih s c h
    | some d =>
      by_cases hk : s ∈ P.keptBy rm (P.rejectionsAfter rm k) d
      · simp only [daStep, ha, hk, ↓reduceIte] at h
        exact ih s c h
      · simp only [daStep, ha, hk, ↓reduceIte, mem_insert] at h
        rcases h with rfl | h
        · intro hsZ
          set A := P.applicantsOf (P.rejectionsAfter rm k) c with hA
          set Zs := applicants Z c with hZs
          set W := Zs ∪ A with hW
          set ch := reserveChoice (P.prio c) (P.cap c) (rm c) P.minority with hch
          set Zb := (ch W).image fun t => (t, c) with hZb
          have hchW : ch W ⊆ W := reserveChoice_subset _
          -- the students the school chooses from its students in `Z` and its applicants block `Z`
          -- unless they all are its students in `Z`
          have happ : applicants (Z ∪ Zb) c = Zs ∪ ch W := by
            ext t
            rw [mem_applicants, mem_union, mem_union, hZs, mem_applicants, hZb, mem_image]
            constructor
            · rintro (h | ⟨u, hu, hut⟩)
              · exact Or.inl h
              · cases (Prod.mk.inj hut).1
                exact Or.inr hu
            · rintro (h | h)
              · exact Or.inl h
              · exact Or.inr ⟨t, h, rfl⟩
          have hirc : ch (Zs ∪ ch W) = ch W :=
            reserveChoice_irc (P.prio_acceptable c) subset_union_right
              (union_subset subset_union_left hchW)
          have hZb1 : Zb = (P.reservesMarket rm).choose c (Z ∪ Zb) := by
            change Zb = P.reservesChoice rm c (Z ∪ Zb)
            rw [reservesChoice, happ, ← hch, hirc]
          have hZb2 : Zb ⊆ (P.reservesMarket rm).chooseD (Z ∪ Zb) := by
            intro x hx
            obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
            rw [chooseD_reservesMarket, mem_chooseD_admissions]
            refine ⟨mem_union_right _ hx, ?_, fun e he => ?_⟩
            · rcases mem_union.1 (hchW ht) with htZ | htA
              · have := hZ.doctorChoice_eq (mem_applicants.1 htZ)
                rw [doctorChoice_reservesMarket, doctorChoice_admissions_eq_some_iff] at this
                exact this.2.2.1
              · exact (applyTo_eq_some_iff.1 (mem_applicantsOf.1 htA)).2.1
            · have hc : ∀ e, (t, e) ∈ Zb → e = c := by
                intro e he
                obtain ⟨u, -, hu⟩ := mem_image.1 he
                exact (Prod.mk.inj hu).2.symm
              rcases mem_union.1 he with heZ | heb
              · rcases mem_union.1 (hchW ht) with htZ | htA
                · have := hZ.isAllocation _ heZ _ (mem_applicants.1 htZ) rfl
                  cases (Prod.mk.inj this).2
                  exact (P.pref t).irrefl _
                · intro hlt
                  obtain ⟨hcR, hcacc, hcbest⟩ := applyTo_eq_some_iff.1 (mem_applicantsOf.1 htA)
                  by_cases heR : e ∈ P.rejectionsAfter rm k t
                  · exact ih t e heR heZ
                  · exact hcbest e heR hlt
              · cases hc e heb
                exact (P.pref t).irrefl _
          have hst := hZ.2.2 c Zb hZb1 hZb2
          -- so the school chooses from its students in `Z` and its applicants only the first
          have hchZ : (P.reservesMarket rm).choose c Z = (ch Zs).image fun t => (t, c) := rfl
          rw [hchZ] at hst
          have heq : ch W = ch Zs := image_injective (fun a b h => (Prod.mk.inj h).1) hst
          -- the school keeps all its students in `Z` from them
          have hsZs : s ∈ ch Zs := by
            have := hZ.2.1.symm ▸ hsZ
            rw [Market.mem_chooseH] at this
            exact (mem_reservesChoice.1 this).2
          rw [← heq] at hsZs
          exact hk (reserveChoice_substitutes (P.prio_acceptable c) subset_union_right
            (mem_applicantsOf.2 ha) hsZs)
        · exact ih s c h

variable (P) in
-- The matching of the steps is the one `daReserves` reads off the student-optimal stable set of
-- contracts of the market with minority reserves.
theorem daReservesSteps_eq_daReserves (rm : C → ℕ) (hrm : ∀ c, rm c ≤ P.cap c) :
    P.daReservesSteps rm hrm = P.daReserves rm hrm := by
  set R := P.rejectionsAfter rm (P.stopStep rm) with hR
  have hs := P.substitutes_reservesMarket rm
  have hY := P.isStable_graph_daReservesSteps rm hrm
  have hD : (P.reservesMarket rm).IsStable (P.reservesMarket rm).doctorOptimal :=
    Market.isStable_doctorOptimal hs
  have hspec := (Market.doctorOptimal_spec hs hY).1
  have hgD := P.graph_daReserves rm hrm
  ext1
  funext s
  have hDs : ∀ c, (P.daReserves rm hrm).assign s = some c ↔
      (s, c) ∈ (P.reservesMarket rm).doctorOptimal := by
    intro c
    rw [← hgD, mem_graph]
  have hYs : ∀ c, (P.daReservesSteps rm hrm).assign s = some c ↔
      (s, c) ∈ graph (P.daReservesSteps rm hrm).assign := by
    intro c
    rw [mem_graph]
  change P.applyTo R s = (P.daReserves rm hrm).assign s
  cases hb : (P.daReserves rm hrm).assign s with
  | none =>
    cases ha : P.applyTo R s with
    | none => rfl
    | some a =>
      exfalso
      have h1 :
          (P.reservesMarket rm).doctorChoice s (P.reservesMarket rm).doctorOptimal = none := by
        rw [doctorChoice_reservesMarket, doctorChoice_admissions_eq_none_iff]
        intro d hd
        rw [← hDs] at hd
        rw [hb] at hd
        exact absurd hd (by simp)
      have h2 := hspec s
      rw [h1, doctorChoice_reservesMarket, doctorChoice_admissions_eq_none_iff] at h2
      exact h2 a (mem_union_right _ ((hYs a).1 ha)) (applyTo_eq_some_iff.1 ha).2.1
  | some b =>
    have hbD : (s, b) ∈ (P.reservesMarket rm).doctorOptimal := (hDs b).1 hb
    have hbR : b ∉ R s := fun h => notMem_of_mem_rejectionsAfter hD _ s b h hbD
    have hbacc : (P.pref s).lt (some b) none := by
      have := hD.doctorChoice_eq hbD
      rw [doctorChoice_reservesMarket, doctorChoice_admissions_eq_some_iff] at this
      exact this.2.2.1
    cases ha : P.applyTo R s with
    | none => exact absurd hbacc (applyTo_eq_none_iff.1 ha b hbR)
    | some a =>
      congr 1
      by_contra hne
      have h1 : ¬ (P.pref s).lt (some b) (some a) := (applyTo_eq_some_iff.1 ha).2.2 b hbR
      have h2 : (P.reservesMarket rm).doctorChoice s
          ((P.reservesMarket rm).doctorOptimal ∪ graph (P.daReservesSteps rm hrm).assign) =
            some (s, b) := by
        rw [hspec s]
        exact hD.doctorChoice_eq hbD
      rw [doctorChoice_reservesMarket, doctorChoice_admissions_eq_some_iff] at h2
      have h3 := h2.2.2.2 a (mem_union_right _ ((hYs a).1 ha))
      exact h3 (lt_of_not_lt' (P.pref s) (fun e => hne (Option.some.inj e)) h1)


variable (P) in
-- The matching of the steps is stable under the minority reserves.
theorem isStableReserves_daReservesSteps (rm : C → ℕ) (hrm : ∀ c, rm c ≤ P.cap c) :
    P.IsStableReserves rm (P.daReservesSteps rm hrm) := by
  rw [daReservesSteps_eq_daReserves]
  exact P.isStableReserves_daReserves rm hrm

end Problem

end MathlibExt.GameTheory.Matching.MinorityReserves
