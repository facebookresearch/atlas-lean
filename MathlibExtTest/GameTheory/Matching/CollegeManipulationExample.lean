/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.CollegeManipulation.StudentOptimal
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Option

/-!
# Kojima and Pathak's Example 1

Two colleges `c₁ = 0` and `c₂ = 1`, with quotas 3 and 1, and five students `s₁, …, s₅`, numbered
`0, …, 4` (Kojima and Pathak, American Economic Review 99(3) (2009), Example 1, pp. 612–613).
College `c₁` lists `s₁, s₂, s₃, s₄, s₅` and `c₂` lists `s₃, s₂, s₁, s₄, s₅`, every student above an
empty seat; student `s₁` lists `c₂, c₁` and the others `c₁, c₂`, above remaining unmatched. Each
college ranks the sets of at most its quota of students by the binary number their students form
along its list, above the larger sets, which is responsive.

* The market is a college-admissions market with responsive preferences.
* The student-optimal stable mechanism matches `c₁` to `{s₂, s₃, s₄}` and `c₂` to `{s₁}`, and
  leaves `s₅` unmatched, as the source says.
-/

namespace MathlibExtTest.GameTheory.Matching.CollegeManipulationExample

open MathlibExt.Order MathlibExt.GameTheory.Matching.CollegeAdmissions
open MathlibExt.GameTheory.Matching.RuralHospitals Finset

-- The strict total order ranking `a` above `b` when `r a < r b`.
abbrev ofRank {α : Type*} (r : α → ℕ) (hr : Function.Injective r) : StrictTotalOrder α where
  lt a b := r a < r b
  irrefl _ := lt_irrefl _
  trans := lt_trans
  total hne := lt_or_gt_of_ne fun e => hne (hr e)

-- The students' ranks of the colleges and of remaining unmatched.
def studentRank (s : Fin 5) : Option (Fin 2) → ℕ :=
  fun o => o.elim 2 fun c => if s = 0 then (if c = 1 then 0 else 1) else (if c = 0 then 0 else 1)

-- The positions of the students in the colleges' lists.
def listPos : Fin 2 → Fin 5 → ℕ :=
  ![fun s => s.val, ![2, 1, 0, 3, 4]]

-- The colleges' ranks of the students and of an empty seat.
def collegeRank (c : Fin 2) : Option (Fin 5) → ℕ :=
  fun o => o.elim 5 (listPos c)

-- The quotas.
def quotaEx : Fin 2 → ℕ := ![3, 1]

-- The colleges' ranks of the sets of students: the sets of at most the quota of students by the
-- binary number their students form along the list, best first, then the larger sets.
def setKey (c : Fin 2) (A : Finset (Fin 5)) : ℕ :=
  if A.card ≤ quotaEx c then 31 - ∑ s ∈ A, 2 ^ (4 - listPos c s)
  else 32 + ∑ s ∈ A, 2 ^ (4 - listPos c s)

theorem studentRank_injective : ∀ s, Function.Injective (studentRank s) := by decide

theorem collegeRank_injective : ∀ c, Function.Injective (collegeRank c) := by decide

theorem setKey_injective : ∀ c, Function.Injective (setKey c) := by decide

-- Example 1, with responsive preferences.
abbrev M : ResponsiveMarket (Fin 5) (Fin 2) where
  studentPrefs s := ofRank (studentRank s) (studentRank_injective s)
  collegePrefs c := ofRank (collegeRank c) (collegeRank_injective c)
  quota := quotaEx
  quota_pos := by decide
  setPrefs c := ofRank (setKey c) (setKey_injective c)
  lt_of_quota_lt := by decide
  insert_lt_iff := by decide
  replace_lt_iff := by decide

-- The matching the source gives: `s₁` at `c₂`, `s₂, s₃, s₄` at `c₁`, `s₅` unmatched.
def ν : Fin 5 → Option (Fin 2) := ![some 1, some 0, some 0, some 0, none]

theorem roster_eq (a : Fin 5 → Option (Fin 2)) (c : Fin 2) :
    roster a c = univ.filter fun s => a s = some c := by
  ext s
  simp [mem_roster]

-- The matching as an assignment for the quotas.
def νA : Assignment (Fin 5) (Fin 2) M.quota :=
  ⟨ν, fun c => by rw [roster_eq]; revert c; decide⟩

theorem isStable_ν :
    MathlibExt.GameTheory.Matching.CollegeAdmissions.IsStable M.studentPrefs M.collegePrefs νA := by
  unfold MathlibExt.GameTheory.Matching.CollegeAdmissions.IsStable Blocks
  simp only [roster_eq]
  decide

-- The student-optimal stable mechanism gives the source's matching.
example : (studentOptimalMechanism M.quota M.studentPrefs M.collegePrefs).assign = ν := by
  set σ := studentOptimalMechanism M.quota M.studentPrefs M.collegePrefs
  have hopt : ∀ s, ¬ (M.studentPrefs s).lt (ν s) (σ.assign s) := fun s =>
    studentOptimalMechanism_optimal isStable_ν s
  -- Every student but `s₅` has her favorite college under `ν`.
  have htop : ∀ s, s ≠ 4 → ∀ o, ¬ (M.studentPrefs s).lt o (ν s) := by decide
  have key : ∀ s, s ≠ 4 → σ.assign s = ν s := fun s hs => by
    by_contra hne
    rcases (M.studentPrefs s).total hne with h | h
    · exact htop s hs _ h
    · exact hopt s h
  -- If `s₅` had a college, it would exceed its quota.
  have hfull : ∀ c : Fin 2,
      ¬ (univ.filter fun t => Function.update ν 4 (some c) t = some c).card ≤ quotaEx c := by
    decide
  funext s
  by_cases hs : s = 4
  · subst hs
    cases h4 : σ.assign 4 with
    | none => rfl
    | some c =>
      exfalso
      have hσ : σ.assign = Function.update ν 4 (some c) := funext fun t => by
        by_cases ht : t = 4
        · rw [ht, h4, Function.update_self]
        · rw [Function.update_of_ne ht, key t ht]
      have hcap := σ.capacity c
      rw [hσ, roster_eq] at hcap
      exact hfull c hcap
  · exact key s hs

end MathlibExtTest.GameTheory.Matching.CollegeManipulationExample
