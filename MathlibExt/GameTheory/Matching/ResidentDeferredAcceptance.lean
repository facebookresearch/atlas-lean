/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.CollegeAdmissions
public import MathlibExt.GameTheory.Matching.ProposerOptimal
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Basic.Finite.Sigma

/-!
# Resident deferred acceptance for college admissions

The sorted-slot construction realizes the stable, resident-optimal rule of Gale and Shapley
(1962), §§4–5, allowing unacceptable partners and capacities of zero.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.CollegeAdmissions
open RuralHospitals
variable {S C : Type*} [Fintype S] (q : C → ℕ) (sp : MPrefsSingle S C) (cp : WPrefsSingle S C)
/-- Collapse the applicant-proposing cumulative offer matching from the quota slots to colleges. -/
noncomputable def residentDA : Assignment S C q :=
  collapse (proposalMatching (studentPrefs q sp) (slotPrefs q cp))

/-- This constructed outcome is stable for the original college assignments. -/
theorem residentDA_stable [Finite C] : IsStable sp cp (residentDA q sp cp) :=
  stable_collapse (isStableSingle_proposalMatching _ _)

/-- No stable college assignment gives any student a college they strictly prefer to their
assignment under resident DA, evaluated using their actual college order, not seat indices. -/
theorem residentDA_optimal [Finite C] (v : Assignment S C q) (hv : IsStable sp cp v) (s : S) :
    ¬ (sp s).lt (v.assign s) ((residentDA q sp cp).assign s) := by
  intro hp
  apply proposalMatching_proposer_optimal ((stable_lift_iff sp cp v).2 hv) s
  apply Or.inl
  change (sp s).lt ((collapse (lift cp v)).assign s) ((residentDA q sp cp).assign s)
  simpa only [collapse_lift] using hp

end MathlibExt.GameTheory.Matching.CollegeAdmissions
