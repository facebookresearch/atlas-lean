/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.CollegeManipulation.Dropping
import MathlibExt.GameTheory.Matching.CollegeManipulation.RejectionChains
import MathlibExt.GameTheory.Matching.CollegeManipulation.StudentOptimal
import MathlibExt.GameTheory.Matching.CollegeManipulation.WorstOff

/-!
# Tests for college admissions with responsive preferences and dropping strategies

* The list keeping only the students of a set ranks exactly them above an empty seat, in the
  order of the true list.
* The student-optimal stable mechanism is a stable mechanism, and it is resident-proposing deferred
  acceptance through quota slots.
* Whatever a college gains from some report under the student-optimal stable mechanism, it gains
  from a dropping strategy.
* Every stable matching gives a college a set it ranks at least as high as its set under the
  student-optimal stable mechanism.
* With no student to reject, the rejection-chains algorithm does not return.
* A college whose rejection chains never return gains from no report at all under the
  student-optimal stable mechanism, combining the last two lemmas.
-/

namespace MathlibExtTest.GameTheory.Matching.CollegeManipulation

open MathlibExt.Order MathlibExt.GameTheory.Matching.CollegeAdmissions
open MathlibExt.GameTheory.Matching.RuralHospitals

example {S : Type*} [DecidableEq S] (P : StrictTotalOrder (Option S)) (A : Finset S) (s : S) :
    (keepOnly P A).lt (some s) none ↔ s ∈ A :=
  keepOnly_lt_none_iff

example {S : Type*} [DecidableEq S] (P : StrictTotalOrder (Option S)) (A : Finset S) {s t : S}
    (hs : s ∈ A) (ht : t ∈ A) : (keepOnly P A).lt (some s) (some t) ↔ P.lt (some s) (some t) :=
  keepOnly_lt_iff_of_mem hs ht

variable {S C : Type*} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]

example : IsStableMechanism (studentOptimalMechanism : Mechanism S C) :=
  isStableMechanism_studentOptimalMechanism

example (q : C → ℕ) (sp : MPrefsSingle S C) (cp : WPrefsSingle S C) :
    studentOptimalMechanism q sp cp = residentDA q sp cp :=
  studentOptimalMechanism_eq_residentDA

-- Whatever a college gains from some report, it gains from a dropping strategy.
example (M : ResponsiveMarket S C) (c : C) (P : StrictTotalOrder (Option S)) (k : ℕ)
    (h : M.GainsFrom studentOptimalMechanism c P k) :
    ∃ P', M.IsDroppingStrategy c P' ∧ M.GainsFrom studentOptimalMechanism c P' (M.quota c) :=
  let h' := exists_droppingStrategy_ge M isStableMechanism_studentOptimalMechanism c P k
  ⟨_, h'.1, h'.2.2 h⟩

-- Colleges are worst off at the student-optimal stable matching.
example (M : ResponsiveMarket S C) (ν : Assignment S C M.quota)
    (hν : IsStable M.studentPrefs M.collegePrefs ν) (c : C) :
    ¬ (M.setPrefs c).lt
      (roster (studentOptimalMechanism M.quota M.studentPrefs M.collegePrefs).assign c)
      (roster ν.assign c) :=
  (not_lt_roster_of_isStable M).2 ν hν c

-- With no student to reject, the rejection-chains algorithm does not return.
example (q : C → ℕ) (sp : MPrefsSingle S C) (cp : WPrefsSingle S C) (c : C) :
    (rejectionChains q sp cp c ∅).returned = false :=
  rejectionChains_empty

-- A college whose rejection chains never return gains from no report at all.
example (M : ResponsiveMarket S C) (c : C)
    (hnr : ∀ B ⊆ roster (studentOptimalMechanism M.quota M.studentPrefs M.collegePrefs).assign c,
      B.Nonempty → (rejectionChains M.quota M.studentPrefs M.collegePrefs c B).returned = false)
    (P : StrictTotalOrder (Option S)) (k : ℕ) :
    ¬ M.GainsFrom studentOptimalMechanism c P k := by
  intro h
  obtain ⟨hdrop, -, hgain⟩ :=
    exists_droppingStrategy_ge M isStableMechanism_studentOptimalMechanism c P k
  have h' := hgain h
  unfold ResponsiveMarket.GainsFrom at h'
  rw [Function.update_eq_self] at h'
  exact (not_lt_of_rejectionChains_returned_eq_false M c hnr _ hdrop).1 h'

end MathlibExtTest.GameTheory.Matching.CollegeManipulation
