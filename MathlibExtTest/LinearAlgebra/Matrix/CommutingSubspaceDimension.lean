/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.CommutingSubspaceDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
open Matrix Module

namespace MathlibExtTest.LinearAlgebra.Matrix.CommutingSubspaceDimension

-- In odd order five the scalar and six independent rectangle entries all count. Every space
-- of dimension eight or more must contain a pair that does not commute.
example (V : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)) (h : 8 ≤ finrank ℂ V) :
    finrank ℂ (scalarCornerSubspace 5) = 7 ∧ ∃ A ∈ V, ∃ B ∈ V, ¬ Commute A B := by
  refine ⟨(scalarCornerSubspace_attains (by decide : 0 < 5)).1, ?_⟩
  by_contra! hc
  have hd := (isGreatest_finrank_commuting_subspace (by decide : 0 < 5)).2 ⟨V, hc, rfl⟩
  change finrank ℂ V ≤ 7 at hd; omega

-- An extremizer need not be the scalar-corner space: in order two the diagonal matrices
-- already attain the maximum, and the first diagonal matrix unit is not in the scalar corner.
example : let f := (diagonalAlgHom ℂ : (Fin 2 → ℂ) →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ).toLinearMap
    finrank ℂ f.range = 2 ∧ (∀ A ∈ f.range, ∀ B ∈ f.range, Commute A B) ∧
      f.range ≠ scalarCornerSubspace 2 := by
  intro f
  have inj : Function.Injective f := fun x y h ↦ funext fun i ↦ by
    simpa [f] using congrFun (congrFun h i) i
  refine ⟨by rw [LinearMap.finrank_range_of_inj inj, Module.finrank_pi, Fintype.card_fin], ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    change diagonal x * diagonal y = diagonal y * diagonal x
    simp only [diagonal_mul_diagonal, mul_comm]
  · intro he
    let x : Fin 2 → ℂ := Pi.single 0 1
    obtain ⟨c,hc⟩ := (show f x ∈ scalarCornerSubspace 2 from he ▸ LinearMap.mem_range_self _ _)
    have h0 := hc 0 0 (fun h ↦ h.2 h.1)
    have h1 := hc 1 1 (fun h ↦ h.2 h.1)
    have hc1 : (1 : ℂ) = c := by simpa [f, x] using h0
    have hc0 : (0 : ℂ) = c := by simpa [f, x, Pi.single_apply] using h1
    exact one_ne_zero (hc1.trans hc0.symm)

end MathlibExtTest.LinearAlgebra.Matrix.CommutingSubspaceDimension
