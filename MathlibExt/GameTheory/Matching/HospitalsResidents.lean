/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.StableMatchingSequences
public import MathlibExt.GameTheory.Matching.CollegeAdmissions

@[expose] public section

namespace MetaMathlibExt.GraphTheory.HospitalsResidents

open MathlibExt.Order
open MetaMathlibExt.StableMatchingSequences
open MathlibExt.GameTheory.Matching.CollegeAdmissions (roster mem_roster Assignment Blocks IsStable)

/-- Each hospital has a positive integer quota. Each resident strictly ranks hospitals and the
outside option; each hospital strictly ranks residents and the outside option. A partner is
acceptable when ranked above the outside option. -/
structure Market (R H : Type*) where
  quota : H → ℕ
  quota_pos : ∀ h, 1 ≤ quota h
  residentPrefs : R → StrictTotalOrder (Option H)
  hospitalPrefs : H → StrictTotalOrder (Option R)

/-- A feasible matching respects mutual acceptability and hospital quotas. -/
def IsMatching {R H : Type*} [Fintype R] (M : Market R H) (μ : R → Option H) : Prop :=
  (∀ r h, μ r = some h →
    (M.residentPrefs r).lt (some h) none ∧ (M.hospitalPrefs h).lt (some r) none) ∧
  ∀ h, (roster μ h).card ≤ M.quota h

/-- A mutually acceptable pair blocks when the resident wants the hospital and the hospital
has a vacancy or prefers the resident to an assignee. -/
def IsBlockingPair {R H : Type*} [Fintype R] (M : Market R H)
    (μ : R → Option H) (r : R) (h : H) : Prop :=
  (M.residentPrefs r).lt (some h) none ∧
  (M.hospitalPrefs h).lt (some r) none ∧
  (M.residentPrefs r).lt (some h) (μ r) ∧
  ((roster μ h).card < M.quota h ∨
    ∃ r' ∈ roster μ h, (M.hospitalPrefs h).lt (some r) (some r'))

/-- **Many-to-one Hospitals–Residents stability.** For finite sets of residents and hospitals,
positive hospital quotas and strict, possibly incomplete preference lists, construct the
predicate of stable matchings: every resident has at most one mutually acceptable hospital,
each hospital respects its quota, and there is no mutually acceptable blocking pair. An
unmatched resident prefers every acceptable hospital to being unmatched. A hospital accepts a
blocking resident if it has a free seat or prefers that resident to an assigned resident.

The finite-market convention is that of the sources. Incomplete lists are encoded by strict
orders with an outside option: partners below it are unacceptable. The complete, quota-one
specialization agrees with `StableMatchingSequences.IsStableMatching`, as verified below.

Sources: D. Gale and L. S. Shapley, "College Admissions and the Stability of Marriage",
The American Mathematical Monthly 69(1) (1962), 9–15; A. E. Roth, "On the Allocation of
Residents to Rural Hospitals: A General Property of Two-Sided Matching Markets",
Econometrica 54(2) (1986), 425–427; A. E. Roth and M. A. O. Sotomayor, Two-Sided Matching:
A Study in Game-Theoretic Modeling and Analysis, Cambridge University Press (1990). -/
def hospitalsResidentsStableMatching (R H : Type*) [Fintype R] [Fintype H]
    (M : Market R H) :
    { stable : (R → Option H) → Prop // ∀ μ,
      stable μ ↔ IsMatching M μ ∧ ∀ r h, ¬ IsBlockingPair M μ r h } :=
  ⟨fun μ => ∃ a : Assignment R H M.quota, a.assign = μ ∧
      IsStable M.residentPrefs M.hospitalPrefs a, fun μ => by
    constructor
    · rintro ⟨a, rfl, hr, hh, hb⟩
      refine ⟨⟨fun r h hrh => ⟨?_, ?_⟩, a.capacity⟩, fun r h ⟨_, hha, hlt, hv⟩ => hb r h ⟨hlt, ?_⟩⟩
      · rcases (M.residentPrefs r).total (Option.some_ne_none h) with k | k
        · exact k
        · exact absurd (show (M.residentPrefs r).lt none (a.assign r) by rw [hrh]; exact k) (hr r)
      · rcases (M.hospitalPrefs h).total (Option.some_ne_none r) with k | k
        · exact k
        · exact absurd k (hh r h hrh)
      · rcases hv with hv | ⟨r', hr', hlt'⟩
        · exact Or.inl ⟨hv, hha⟩
        · exact Or.inr ⟨r', mem_roster.mp hr', hlt'⟩
    · rintro ⟨⟨hacc, hcap⟩, hnb⟩
      refine ⟨⟨μ, hcap⟩, rfl, fun r k => ?_, fun r h hrh k => ?_, fun r h hbl => ?_⟩
      · change (M.residentPrefs r).lt none (μ r) at k
        cases e : μ r with
        | none => rw [e] at k; exact (M.residentPrefs r).irrefl none k
        | some h =>
          rw [e] at k
          exact (M.residentPrefs r).irrefl none ((M.residentPrefs r).trans k (hacc r h e).1)
      · exact (M.hospitalPrefs h).irrefl none ((M.hospitalPrefs h).trans k (hacc r h hrh).2)
      · obtain ⟨hlt, hv⟩ := hbl
        change (M.residentPrefs r).lt (some h) (μ r) at hlt
        have hra : (M.residentPrefs r).lt (some h) none := by
          cases e : μ r with
          | none => rw [e] at hlt; exact hlt
          | some h' => rw [e] at hlt; exact (M.residentPrefs r).trans hlt (hacc r h' e).1
        rcases hv with ⟨hv, hha⟩ | ⟨t, ht, hlt'⟩
        · exact hnb r h ⟨hra, hha, hlt, Or.inl hv⟩
        · exact hnb r h ⟨hra, (M.hospitalPrefs h).trans hlt' (hacc t h ht).2, hlt,
            Or.inr ⟨t, mem_roster.mpr ht, hlt'⟩⟩⟩

/-- In the complete, quota-one case, feasibility and absence of blocking agree with the
existing stable perfect-matching predicate. -/
theorem isMatching_and_noBlockingPair_iff_isStableMatching
    (n : ℕ) (P : PreferenceProfile n) (M : Market (Fin n) (Fin n))
    (hQuota : ∀ h, M.quota h = 1)
    (hResidentAccepts : ∀ r h, (M.residentPrefs r).lt (some h) none)
    (hHospitalAccepts : ∀ h r, (M.hospitalPrefs h).lt (some r) none)
    (hResidentRanks : ∀ r h h', (M.residentPrefs r).lt (some h) (some h') ↔
      manRank P r h < manRank P r h')
    (hHospitalRanks : ∀ h r r', (M.hospitalPrefs h).lt (some r) (some r') ↔
      womanRank P h r < womanRank P h r')
    (μ : Equiv.Perm (Fin n)) :
    (IsMatching M (fun r => some (μ r)) ∧
      ∀ r h, ¬ IsBlockingPair M (fun r => some (μ r)) r h) ↔ IsStableMatching P μ := by
  classical
  have assigned (h : Fin n) : roster (fun r => some (μ r)) h = {μ.symm h} := by
    ext r
    simp [← μ.eq_symm_apply]
  have feasible : IsMatching M (fun r => some (μ r)) := by
    constructor
    · intro r h _
      exact ⟨hResidentAccepts r h, hHospitalAccepts h r⟩
    · intro h
      simp [assigned, hQuota]
  rw [isStableMatching_iff]
  simp only [feasible, true_and]
  simp [IsBlockingPair, assigned, hQuota, hResidentAccepts, hHospitalAccepts,
    hResidentRanks, hHospitalRanks]

end MetaMathlibExt.GraphTheory.HospitalsResidents
