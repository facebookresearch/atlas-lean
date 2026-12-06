/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.StableSpectraLevelTrivialFibrationRLP

/-!
# Tests: the boundary right lifting property at spectrum level `2`

At level `2`, the level arrow of `f : E ⟶ F` is `(evaluation 2 ⋙ Under.forget _).map f`. A level
trivial fibration lifts there against the boundary inclusion `∂Δ[3] ⟶ Δ[3]`, against a
monomorphism, and against the horn inclusion `Λ[2, 1] ⟶ Δ[2]`; conversely, the boundary lifting
conditions at every level give back `IsLevelTrivialFibration f`.
-/

set_option autoImplicit false

open CategoryTheory MorphismProperty MathlibExt.SpectraSource SSet.modelCategoryQuillen
open MathlibExt.AlgebraicTopology.StableSpectraInfinitySource
open scoped Simplicial

variable {E F : SymmetricSpectrum} (f : E ⟶ F)

/-- The level-`2` arrow is evaluation followed by forgetting the base point. -/
example : ((SymmetricSpectrum.evaluation 2).map f).right =
    (SymmetricSpectrum.evaluation 2 ⋙ Under.forget _).map f :=
  evaluation_map_right_eq f 2

/-- At level `2`, the boundary lifting condition in every dimension is membership in `I.rlp`. -/
example (h : ∀ m : ℕ,
      HasLiftingProperty ∂Δ[m].ι ((SymmetricSpectrum.evaluation 2 ⋙ Under.forget _).map f)) :
    I.rlp ((SymmetricSpectrum.evaluation 2 ⋙ Under.forget _).map f) := by
  rintro _ _ _ ⟨m⟩
  exact h m

/-- A level trivial fibration lifts at level `2` against `∂Δ[3] ⟶ Δ[3]`. -/
example (hf : IsLevelTrivialFibration f) :
    HasLiftingProperty ∂Δ[3].ι ((SymmetricSpectrum.evaluation 2 ⋙ Under.forget _).map f) := by
  rw [← evaluation_map_right_eq]
  exact (isLevelTrivialFibration_iff_rlp_I f).1 hf 2 _ (boundary_ι_mem_I 3)

/-- A level trivial fibration lifts at level `2` against the monomorphism `∂Δ[3] ⟶ Δ[3]`, through
the right lifting property with respect to all monomorphisms. -/
example (hf : IsLevelTrivialFibration f) :
    HasLiftingProperty ∂Δ[3].ι ((SymmetricSpectrum.evaluation 2 ⋙ Under.forget _).map f) := by
  rw [← evaluation_map_right_eq]
  exact (isLevelTrivialFibration_iff_rlp_monomorphisms f).1 hf 2 _
    (monomorphisms.infer_property _)

/-- A level trivial fibration lifts at level `2` against the horn inclusion `Λ[2, 1] ⟶ Δ[2]`. -/
example (hf : IsLevelTrivialFibration f) :
    HasLiftingProperty Λ[2, 1].ι ((SymmetricSpectrum.evaluation 2 ⋙ Under.forget _).map f) := by
  rw [← evaluation_map_right_eq]
  exact hf.level_rlp_J 2 _ (horn_ι_mem_J 2 1)

/-- The boundary lifting conditions at every level give back `IsLevelTrivialFibration f`. -/
example (h : ∀ n m : ℕ,
      HasLiftingProperty ∂Δ[m].ι ((SymmetricSpectrum.evaluation n ⋙ Under.forget _).map f)) :
    IsLevelTrivialFibration f := by
  rw [isLevelTrivialFibration_iff_rlp_I]
  rintro n _ _ _ ⟨m⟩
  exact h n m
