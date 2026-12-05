/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.GroupPostCorrespondence

namespace GroupPostCorrespondence

private abbrev trivialMap (G : Type*) [Group G] : FreeGroup (Fin 2) →* G := 1

variable {G : Type*} [Group G]

example (g : FreeGroup (Fin 2) →* G) (hg : g (FreeGroup.of 0) ≠ 1) :
    HasSolution g g ∧ ¬ Subsingleton (solutionQuotient g g) := by
  have hs : HasSolution g g := ⟨FreeGroup.of 0, rfl, hg⟩
  exact ⟨hs, fun hq ↦ (not_hasSolution_iff_subsingleton g g).mpr hq hs⟩

example :
    ¬ HasSolution (trivialMap G) (trivialMap G) ∧
      Subsingleton (solutionQuotient (trivialMap G) (trivialMap G)) := by
  have hn : ¬ HasSolution (trivialMap G) (trivialMap G) := by
    rw [HasSolution]
    rintro ⟨_, _, hne⟩
    exact hne rfl
  exact ⟨hn, (not_hasSolution_iff_subsingleton _ _).mp hn⟩

-- The trivial maps have no solution even though their common kernel contains a nonidentity word.
example (a : G) (ha : a ≠ 1) :
    ∃ x : (trivialMap G).eqLocus (trivialMap G),
      x.1 ≠ 1 ∧ x ∈ ((trivialMap G).domRestrict ((trivialMap G).eqLocus (trivialMap G))).ker := by
  refine ⟨⟨FreeGroup.of (0 : Fin 2), rfl⟩, ?_, ?_⟩
  · intro hx
    let f : FreeGroup (Fin 2) →* G := FreeGroup.lift fun _ ↦ a
    have hf : f (FreeGroup.of 0) = 1 := (congrArg (fun x ↦ f x) hx).trans (map_one f)
    exact ha (by simpa only [f, FreeGroup.lift_apply_of] using hf)
  · rw [ker_domRestrict_eq_inf_comap]
    change trivialMap G (FreeGroup.of 0) = 1 ∧ trivialMap G (FreeGroup.of 0) = 1
    exact ⟨rfl, rfl⟩

example (g h : FreeGroup (Fin 0) →* G) : ¬ HasSolution g h := by
  have hg : g = 1 := by
    apply (FreeGroup.lift : (Fin 0 → G) ≃ (FreeGroup (Fin 0) →* G)).symm.injective
    funext i
    exact Fin.elim0 i
  rw [hg, HasSolution]
  rintro ⟨_, _, hne⟩
  exact hne rfl

end GroupPostCorrespondence
