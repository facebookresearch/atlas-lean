/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentPathMaximumFlags

/-!
# Path inclusion in a maximum flag

On paths from the first front vertex to the final vertex, inclusion in the flag determined by
the maximum front vertex gives a natural transformation from the identity to flag completion. A
path skipping an intermediate vertex differs from its completed flag, so completion is not an
equality of functors with the identity.
-/

noncomputable section
universe u
open CategoryTheory

namespace CategoryTheory.CoherentRealization.PathFlagComparison
open PathLastMaximum PathMaximumFlags
variable {n : ℕ}

/-- The natural inclusion of each zero-to-last path in its maximum flag. -/
def completion : 𝟭 (LastPath.{u} (0 : Fin (n + 1))) ⟶
    maximumFunctor (0 : Fin (n + 1)) ⋙ flagFunctor.{u} where
  app p := ⟨homOfLE (path_le_flag p)⟩
  naturality p q f := by
    apply InducedCategory.Hom.ext
    exact Subsingleton.elim _ _

/-- The completion component is the path inclusion supplied by path_le_flag. -/
theorem completion_app (p : LastPath.{u} (0 : Fin (n + 1))) :
    (completion.{u}).app p = ⟨homOfLE (path_le_flag p)⟩ := rfl

/-- The zero-to-last path in Fin 4 with vertex set {0, 2, 3}. -/
def skippedPath : LastPath.{u} (0 : Fin 3) where
  I := {ULift.up.{u} (0 : Fin 4), ULift.up.{u} (2 : Fin 4), ULift.up.{u} (3 : Fin 4)}
  left := by simp
  right := by simp
  left_le x _ := Fin.zero_le x.down
  le_right x _ := Fin.le_last x.down

/-- The largest front vertex of skippedPath is 2. -/
theorem skippedPath_maximum : maximum 0 (skippedPath.{u}) = (2 : Fin 3) := by
  apply le_antisymm
  · exact Fin.le_last _
  · apply le_maximum 0 (skippedPath.{u}) (2 : Fin 3)
    apply (mem_frontSet 0 (skippedPath.{u}) _).mpr
    simp only [skippedPath, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact Or.inr (Or.inl rfl)

/-- Vertex 1 belongs to the maximum flag of skippedPath. -/
theorem one_mem_maximum_flag : ULift.up.{u} (1 : Fin 4) ∈ (flag (maximum 0
  (skippedPath.{u}))).I := by
  rw [skippedPath_maximum]
  exact Or.inl (by change (1 : Fin 4) ≤ 2; decide)

/-- Vertex 1 does not belong to skippedPath. -/
theorem one_not_mem_skippedPath : ULift.up.{u} (1 : Fin 4) ∉ (skippedPath.{u}).I := by
  simp only [skippedPath, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

/-- The path skipping vertex 1 differs from its maximum flag. -/
theorem skippedPath_ne_flag : skippedPath.{u} ≠ flag (maximum 0 (skippedPath.{u})) := by
  intro h
  exact one_not_mem_skippedPath (h ▸ one_mem_maximum_flag)

end CategoryTheory.CoherentRealization.PathFlagComparison
