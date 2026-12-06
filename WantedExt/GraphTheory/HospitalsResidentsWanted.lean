/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.StableMatchingSequences

@[expose] public section

namespace MetaMathlibExt.GraphTheory.HospitalsResidents

open MathlibExt.Order
open MetaMathlibExt.StableMatchingSequences

/-- Hospital quotas and strict preferences. `none` is the outside option; a partner is
acceptable exactly when preferred to `none`. Ordering unacceptable partners does not affect
matchings or blocking pairs. -/
structure Market (R H : Type*) where
  quota : H → ℕ
  quota_pos : ∀ h, 1 ≤ quota h
  residentPrefs : R → StrictTotalOrder (Option H)
  hospitalPrefs : H → StrictTotalOrder (Option R)

/-- The residents assigned to a hospital; `none` means that a resident is unmatched. -/
noncomputable def assignedResidents {R H : Type*} [Fintype R]
    (μ : R → Option H) (h : H) : Finset R := by
  classical
  exact Finset.univ.filter fun r => μ r = some h

/-- A feasible matching respects mutual acceptability and hospital quotas. -/
def IsMatching {R H : Type*} [Fintype R] (M : Market R H) (μ : R → Option H) : Prop :=
  (∀ r h, μ r = some h →
    (M.residentPrefs r).lt (some h) none ∧ (M.hospitalPrefs h).lt (some r) none) ∧
  ∀ h, (assignedResidents μ h).card ≤ M.quota h

/-- A mutually acceptable pair blocks when the resident wants the hospital and the hospital
has a vacancy or prefers the resident to an assignee. -/
def IsBlockingPair {R H : Type*} [Fintype R] (M : Market R H)
    (μ : R → Option H) (r : R) (h : H) : Prop :=
  (M.residentPrefs r).lt (some h) none ∧
  (M.hospitalPrefs h).lt (some r) none ∧
  (M.residentPrefs r).lt (some h) (μ r) ∧
  ((assignedResidents μ h).card < M.quota h ∨
    ∃ r' ∈ assignedResidents μ h, (M.hospitalPrefs h).lt (some r) (some r'))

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
def_wanted hospitalsResidentsStableMatching (R H : Type*) [Fintype R] [Fintype H]
    (M : Market R H) :
    { stable : (R → Option H) → Prop // ∀ μ,
      stable μ ↔ IsMatching M μ ∧ ∀ r h, ¬ IsBlockingPair M μ r h }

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
  have assigned (h : Fin n) : assignedResidents (fun r => some (μ r)) h = {μ.symm h} := by
    ext r
    simp [assignedResidents, ← μ.eq_symm_apply]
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
