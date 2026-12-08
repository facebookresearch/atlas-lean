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
# College-optimal stable assignments via seat proposals

Source: Gale and Shapley, *College Admissions and the Stability of Marriage* (1962), §5.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.CollegeAdmissions
open RuralHospitals

/-- There is a stable assignment in which each college weakly prefers every entry of its
priority-sorted roster (vacancies included) to the corresponding entry in any stable assignment.
The proof constructs a witness by collapsing the seat-proposing assignment. -/
theorem exists_collegeOptimal_stable {S C : Type*} [Fintype S] [Finite C]
    (q : C → ℕ) (sp : MPrefsSingle S C) (cp : WPrefsSingle S C) :
    ∃ u : Assignment S C q, IsStable sp cp u ∧ ∀ v : Assignment S C q,
      IsStable sp cp v → ∀ c (i : Fin (q c)),
        ¬ (cp c).lt ((lift cp v).symm ⟨c,i⟩) ((lift cp u).symm ⟨c,i⟩) := by
  let μ := (proposalMatching (slotPrefs q cp) (studentPrefs q sp)).symm
  have hm : IsStableSingle (studentPrefs q sp) (slotPrefs q cp) μ :=
    (isStableSingle_symm_iff _ _ μ).mp (isStableSingle_proposalMatching _ _)
  refine ⟨collapse μ, stable_collapse hm, fun v hv c i => ?_⟩
  rw [lift_collapse_of_ordered (ordered_of_stable hm)]
  exact proposalMatching_swap_woman_optimal ((stable_lift_iff sp cp v).mpr hv) ⟨c,i⟩

end MathlibExt.GameTheory.Matching.CollegeAdmissions
