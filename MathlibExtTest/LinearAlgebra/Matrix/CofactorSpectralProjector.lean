/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.CofactorSpectralProjector
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for characteristic-polynomial cofactor projectors -/

open Polynomial Matrix MathlibExt.LinearAlgebra.SpectralProjectors
open scoped Polynomial

private noncomputable abbrev cofactor {K V : Type*} [Field K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : Module.End K V)
    (i : f.charpoly.roots.toFinset) : K[X] :=
  ∏ j ∈ Finset.univ.erase i, (X - C (j : K)) ^ f.charpoly.rootMultiplicity (j : K)

-- The four projection properties need no assumed direct-sum decomposition.
example {K V : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) (hf : f.charpoly.Splits) :
    let S := f.charpoly.roots.toFinset
    let B := ∑ i, aeval f (cofactor f i)
    let P := fun i ↦ Ring.inverse B * aeval f (cofactor f i)
    (∑ i, P i) = 1 ∧ (∀ i : S, (P i).range = f.maxGenEigenspace (i : K)) ∧
      (∀ (i : S) x, x ∈ f.maxGenEigenspace (i : K) → P i x = x) ∧
      (∀ i j : S, j ≠ i → ∀ x ∈ f.maxGenEigenspace (j : K), P i x = 0) := by
  obtain ⟨_, h, hP⟩ := normalized_cofactor_eq_projector f hf
  dsimp only
  simp_rw [show ∀ i, Ring.inverse (∑ j, aeval f (cofactor f j)) * aeval f (cofactor f i) =
      projector f _ h i from hP]
  exact ⟨sum_projector .., fun i ↦ range_projector f _ h i,
    fun _ _ hx ↦ projector_eq_self_of_mem f _ h hx,
    fun _ _ hji _ hx ↦ projector_eq_zero_of_mem f _ h hji hx⟩

-- A two-step Jordan chain at zero and a separate eigenline at 2. Its top vector is fixed by
-- the zero-root cofactor projector even though it is not an eigenvector.
example :
    let A : Matrix (Fin 3) (Fin 3) ℚ := !![0, 1, 0; 0, 0, 0; 0, 0, 2]
    let f : Module.End ℚ (Fin 3 → ℚ) := A.toLin'
    let B := ∑ i, aeval f (cofactor f i)
    ∀ i, (Ring.inverse B * aeval f (cofactor f i)) ![0, 1, 0] =
      if (i : ℚ) = 0 then ![0, 1, 0] else 0 := by
  intro A f B i
  have htri : A.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.cons_val_fin_one] at *
  have hχ : f.charpoly = X ^ 2 * (X - C 2) := by
    rw [show f.charpoly = A.charpoly from Matrix.charpoly_toLin' _,
      A.charpoly_of_isUpperTriangular htri]
    simp [A, Fin.prod_univ_three, pow_two]
  have hf : f.charpoly.Splits := by rw [hχ]; exact (Splits.X.pow 2).mul (Splits.X_sub_C _)
  let z : f.charpoly.roots.toFinset := ⟨0, by simp [mem_roots', hχ, IsRoot.def, X_sub_C_ne_zero]⟩
  have hx : ![0, 1, 0] ∈ f.maxGenEigenspace (z : ℚ) := by
    apply (f.mem_maxGenEigenspace _ _).mpr
    refine ⟨2, ?_⟩
    ext k
    fin_cases k <;> norm_num [z, f, A, pow_two, mul_apply_eq_comp, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_fin_one]
  obtain ⟨_, h, hP⟩ := normalized_cofactor_eq_projector f hf
  change (Ring.inverse (∑ j, aeval f (cofactor f j)) * aeval f (cofactor f i)) _ = _
  rw [hP i]
  by_cases hiz : i = z
  · subst i
    simpa [z] using projector_eq_self_of_mem f _ h hx
  · have hne : (i : ℚ) ≠ 0 := fun he ↦ hiz (Subtype.ext he)
    simpa [hne] using projector_eq_zero_of_mem f _ h (Ne.symm hiz) hx
