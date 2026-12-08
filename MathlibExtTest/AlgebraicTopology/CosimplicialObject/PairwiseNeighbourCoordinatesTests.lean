/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.CosimplicialObject.PairwiseNeighbourCoordinates
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for cosimplicial based pairwise-neighbour coordinates
-/

noncomputable section

open CategoryTheory
open scoped Simplicial

namespace PairwiseNeighbour

private abbrev intCoordinates := cosimplicial ℤ (Fin 1)

private abbrev dropZero : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.δ 0

private abbrev dropZeroAgain : ⦋2⦌ ⟶ ⦋3⦌ := SimplexCategory.δ 0

private abbrev repeatZero : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 0

private theorem dropZero_coord :
    (intCoordinates.map dropZero) (coord ℤ (0 : Fin 1) (0 : Fin 1)) =
      coord ℤ (1 : Fin 2) (0 : Fin 1) - coord ℤ (0 : Fin 2) (0 : Fin 1) := by
  change reindex ℤ dropZero _ = _
  rw [reindex_coord]
  rfl

private def intTriangle : Fin 3 → Fin 1 → DualNumber ℤ :=
  fun v _ ↦ ![0, DualNumber.eps, 0] v

private theorem intTriangle_isBased : IsBasedPairwise intTriangle := by
  refine isBasedPairwise_iff.mpr ⟨by simp [intTriangle], ?_, ?_⟩
  · intro b i j
    fin_cases b <;> simp [intTriangle]
  · intro b c h i j
    have hb : b = 0 := by omega
    have hc : c = 1 := by omega
    subst b
    subst c
    simp [intTriangle]

-- The actual face dropping vertex zero gives −ε, not +ε, on the tuple (0, ε, 0).
private theorem dropZero_eval :
    lift (R := ℤ) intTriangle_isBased
        ((intCoordinates.map dropZero) (coord ℤ (0 : Fin 1) (0 : Fin 1))) =
      -DualNumber.eps := by
  rw [dropZero_coord, map_sub, lift_coord, lift_coord]
  simp [intTriangle]

example : lift (R := ℤ) intTriangle_isBased
      ((intCoordinates.map dropZero) (coord ℤ (0 : Fin 1) (0 : Fin 1))) ≠ DualNumber.eps := by
  rw [dropZero_eval]
  intro h
  have hs := congrArg TrivSqZeroExt.snd h
  norm_num at hs

-- The point description of the same face is contravariant and also sees the sign.
example :
    (basedPointsEquiv ((lift (R := ℤ) intTriangle_isBased).comp (reindex ℤ dropZero))).val
        (1 : Fin 2) (0 : Fin 1) = -DualNumber.eps := by
  rw [basedPointsEquiv_comp_reindex, basedPointsEquiv_apply, basedPointsEquiv_apply,
    lift_vertex, lift_vertex]
  change (0 : DualNumber ℤ) - DualNumber.eps = -DualNumber.eps
  exact zero_sub _

-- Repeating vertex zero kills the first displacement and preserves the second one.
example : (intCoordinates.map repeatZero) (coord ℤ (0 : Fin 2) (0 : Fin 1)) = 0 := by
  change reindex ℤ repeatZero _ = _
  rw [reindex_coord]
  exact sub_self _

example : (intCoordinates.map repeatZero) (coord ℤ (1 : Fin 2) (0 : Fin 1)) =
    coord ℤ (0 : Fin 1) (0 : Fin 1) := by
  change reindex ℤ repeatZero _ = _
  rw [reindex_coord]
  change coord ℤ (0 : Fin 1) (0 : Fin 1) - 0 = _
  exact sub_zero _

-- Skipping zero twice sends the degree-one displacement to the difference of vertices 3 and 2.
example : (intCoordinates.map dropZeroAgain)
      ((intCoordinates.map dropZero) (coord ℤ (0 : Fin 1) (0 : Fin 1))) =
    coord ℤ (2 : Fin 3) (0 : Fin 1) - coord ℤ (1 : Fin 3) (0 : Fin 1) := by
  change reindex ℤ dropZeroAgain (reindex ℤ dropZero _) = _
  rw [← AlgHom.comp_apply, ← reindex_comp, reindex_coord]
  rfl

end PairwiseNeighbour
