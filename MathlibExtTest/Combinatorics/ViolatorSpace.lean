/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ViolatorSpace

namespace ViolatorSpaceTest

/-- Each constraint outside the given subset violates it. -/
private def complementSpace : ViolatorSpace Bool where
  violators X := Finset.univ \ X
  consistency X := Finset.disjoint_left.mpr fun _ ha hx ↦ (Finset.mem_sdiff.mp ha).2 hx
  locality {X Y} hXY h := by
    have hYX : Y ⊆ X := by
      intro a ha
      by_contra hax
      exact (Finset.disjoint_left.mp h) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, hax⟩) ha
    rw [Finset.Subset.antisymm hXY hYX]

private theorem complement_basis_iff (B X : Finset Bool) :
    complementSpace.IsBasis B X ↔ B = X := by
  have hEq {S T : Finset Bool} (h : complementSpace.violators S = complementSpace.violators T) :
      S = T := by
    ext b
    simpa [complementSpace] using (Finset.ext_iff.mp h b).not
  constructor
  · intro h
    exact hEq h.2.1
  · rintro rfl
    refine ⟨Finset.Subset.rfl, rfl, ?_⟩
    intro B' hlt h
    exact hlt.not_ge (by rw [hEq h])

-- A proper subset cannot serve as a basis even for a one-constraint set.
example : ¬ complementSpace.IsBasis ∅ {true} := by simp [complement_basis_iff]

example : complementSpace.dimension = 2 := by
  classical
  unfold ViolatorSpace.dimension
  apply le_antisymm
  · refine Finset.sup_le fun B _ ↦ ?_
    exact (Finset.card_le_univ B).trans_eq (by decide)
  · have hm : (Finset.univ : Finset Bool) ∈
        Finset.univ.filter (fun B : Finset Bool ↦ ∃ X, complementSpace.IsBasis B X) := by
      simp [complement_basis_iff]
    simpa using (Finset.le_sup (f := Finset.card) hm)

private def noViolators : ViolatorSpace Bool where
  violators _ := ∅
  consistency X := Finset.disjoint_empty_left X
  locality _ _ := rfl

-- There can be nonempty constraint sets with empty bases.
example : noViolators.IsBasis ∅ {true} := by
  refine ⟨Finset.empty_subset _, rfl, ?_⟩
  intro B hB
  exact False.elim (hB.not_ge (Finset.empty_subset B))

-- Matching the violators is not enough: the empty subset already does so.
example : ¬ noViolators.IsBasis {true} {true} := by
  intro h
  have hproper : (∅ : Finset Bool) ⊂ {true} := by decide
  exact h.2.2 hproper rfl

end ViolatorSpaceTest
