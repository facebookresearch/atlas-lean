/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.CollegeAdmissions

/-!
# College admissions with responsive preferences and dropping strategies

A college-admissions market (`ResponsiveMarket`) adds to students' and colleges' preference lists
and colleges' quotas a strict order of each college on the sets of students that is responsive to
its list and quota. A mechanism maps every reported profile of lists and quotas to a matching for
those quotas (an `Assignment`), and it is stable (`IsStableMechanism`) when these matchings are
stable (`IsStable`). A college gains from a report (`ResponsiveMarket.GainsFrom`) when it prefers
the students it receives under the report to those it receives under the true profile, and a
report is a dropping strategy (`ResponsiveMarket.IsDroppingStrategy`) when it keeps the true quota
and only declares some acceptable students unacceptable.

## Main definitions

* `ResponsiveMarket`: students' and colleges' lists, quotas and responsive orders on sets.
* `IsStableMechanism`: a mechanism whose outcome is stable for every reported profile.
* `ResponsiveMarket.GainsFrom`: a college prefers the outcome of a report to the true outcome.
* `ResponsiveMarket.IsDroppingStrategy`: a report that only drops acceptable students.

## Implementation notes

Students' lists are strict orders on `Option C` and colleges' lists strict orders on `Option S`,
`none` being remaining unmatched or an empty seat, as in the college-admissions model this file
builds on. A matching for the quotas `q` is an `Assignment S C q`, and reports may have any quota,
zero included.

## References

* F. Kojima and P. A. Pathak, *Incentives and stability in large two-sided matching markets*,
  American Economic Review 99(3) (2009), 608–627, Section I and Appendix B.1.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.CollegeAdmissions

open MathlibExt.Order RuralHospitals

variable {S C : Type*}

/-- **College-admissions market with responsive preferences.** Each student ranks the colleges and
remaining unmatched (`none`) by a strict order, and each college `c` ranks the students and an
empty seat (`none`) by a strict order, a student being acceptable to `c` when ranked above `none`.
Each college `c` also has a quota `q_c ≥ 1` and a strict linear order `≻_c` on the sets of
students that is responsive to its list and quota:
* every set with more than `q_c` students is ranked below the empty set;
* for a set `A` with fewer than `q_c` students and a student `s ∉ A`, `A ∪ {s} ≻_c A` exactly
  when `s` is acceptable to `c`;
* for a set `A` with at most `q_c` students, `t ∈ A` and `s ∉ A`, `(A \ {t}) ∪ {s} ≻_c A` exactly
  when `c` prefers `s` to `t`.

Source: introduced here, for the markets of F. Kojima and P. A. Pathak, "Incentives and stability
in large two-sided matching markets", American Economic Review 99(3) (2009), 608–627 (read in the
published article posted by MIT Economics), Section I.A, whose sets of students and colleges are
implicitly finite. The source states responsiveness informally, as the ranking of a student being
independent of her colleagues and every set exceeding the quota being unacceptable, and cites
A. E. Roth, "The college admissions problem is not equivalent to the marriage problem", Journal of
Economic Theory 36 (1985), 277–288 (not read here), for a formal definition; the three conditions
above spell it out. -/
structure ResponsiveMarket (S C : Type*) [DecidableEq S] where
  /-- Each student's strict preference list over the colleges and remaining unmatched. -/
  studentPrefs : MPrefsSingle S C
  /-- Each college's strict preference list over the students and an empty seat. -/
  collegePrefs : WPrefsSingle S C
  /-- Each college's quota. -/
  quota : C → ℕ
  /-- Every quota is at least one. -/
  quota_pos : ∀ c, 1 ≤ quota c
  /-- Each college's strict linear order on the sets of students. -/
  setPrefs : C → StrictTotalOrder (Finset S)
  /-- A set of more students than the quota is ranked below the empty set. -/
  lt_of_quota_lt : ∀ c (A : Finset S), quota c < A.card → (setPrefs c).lt ∅ A
  /-- Adding a student to a set below the quota is an improvement exactly when the student is
  acceptable. -/
  insert_lt_iff : ∀ c (A : Finset S) (s : S), A.card < quota c → s ∉ A →
    ((setPrefs c).lt (insert s A) A ↔ (collegePrefs c).lt (some s) none)
  /-- Replacing a student of a set within the quota by another is an improvement exactly when the
  college prefers the newcomer. -/
  replace_lt_iff : ∀ c (A : Finset S) (t s : S), A.card ≤ quota c → t ∈ A → s ∉ A →
    ((setPrefs c).lt (insert s (A.erase t)) A ↔ (collegePrefs c).lt (some s) (some t))

-- A mechanism maps every reported profile of students' lists, colleges' lists and quotas to a
-- matching for those quotas.
abbrev Mechanism (S C : Type*) [Fintype S] :=
  (q : C → ℕ) → MPrefsSingle S C → WPrefsSingle S C → Assignment S C q

/-- **Stable mechanism.** A mechanism maps every reported profile `(P, q)` of students' lists,
colleges' lists and quotas, any natural numbers, to a matching for `(P, q)`, which assigns each
student at most one college and each college `c` at most `q_c` students. It is stable when every
such matching is stable for `(P, q)`: every student finds her college acceptable, every college
finds each of its students acceptable, and no student `s` and college `c` are such that `s`
prefers `c` to her assignment while `c` either has fewer than `q_c` students and finds `s`
acceptable, or prefers `s` to one of its students.

Source: introduced here, for the stable mechanisms of F. Kojima and P. A. Pathak, "Incentives and
stability in large two-sided matching markets", American Economic Review 99(3) (2009), 608–627
(read in the published article posted by MIT Economics), Section I.A, which give a stable matching
for every reported market: here every quota of a report may be any natural number, zero
included. -/
def IsStableMechanism [Fintype S] (φ : Mechanism S C) : Prop :=
  ∀ q sp cp, IsStable sp cp (φ q sp cp)

namespace ResponsiveMarket

variable [Fintype S] [DecidableEq S] [DecidableEq C]

/-- **A college gains from a report.** Given a mechanism and a college-admissions market with
responsive preferences, college `c` gains from reporting the list `P̃` and the quota `q̃` in place
of its own, all the others reporting truthfully, if `c` prefers, under its order on sets of
students, the set of students the mechanism assigns it under the report to the set it assigns it
under the true profile.

Source: F. Kojima and P. A. Pathak, "Incentives and stability in large two-sided matching
markets", American Economic Review 99(3) (2009), 608–627 (read in the published article posted by
MIT Economics), Section I.B, Definition 1, for the student-optimal stable mechanism and reported
quotas from 1 to `q_c`; here for any mechanism and any reported quota. -/
def GainsFrom (M : ResponsiveMarket S C) (φ : Mechanism S C) (c : C)
    (P : StrictTotalOrder (Option S)) (k : ℕ) : Prop :=
  (M.setPrefs c).lt
    (roster (φ (Function.update M.quota c k) M.studentPrefs
      (Function.update M.collegePrefs c P)).assign c)
    (roster (φ M.quota M.studentPrefs M.collegePrefs).assign c)

/-- **Dropping strategy.** In a college-admissions market with responsive preferences, a report of
college `c` that keeps its true quota is a dropping strategy when its list `P'` only declares some
acceptable students unacceptable: every student acceptable under `P'` is acceptable under `c`'s
true list, and any two students acceptable under `P'` are ranked by `P'` as by the true list.

Source: F. Kojima and P. A. Pathak, "Incentives and stability in large two-sided matching
markets", American Economic Review 99(3) (2009), 608–627 (read in the published article posted by
MIT Economics, and its online appendix on the American Economic Association site), Section I.C,
footnote 17, and Appendix B.1. -/
def IsDroppingStrategy (M : ResponsiveMarket S C) (c : C) (P : StrictTotalOrder (Option S)) :
    Prop :=
  (∀ s, P.lt (some s) none → (M.collegePrefs c).lt (some s) none) ∧
    ∀ s t, P.lt (some s) none → P.lt (some t) none →
      (P.lt (some s) (some t) ↔ (M.collegePrefs c).lt (some s) (some t))

end ResponsiveMarket

end MathlibExt.GameTheory.Matching.CollegeAdmissions
