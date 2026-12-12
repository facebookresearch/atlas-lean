/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.FiniteDimensional.OneSidedInverse

namespace MathlibExtTest.LinearAlgebra.FiniteDimensional.OneSidedInverse

open LinearMap Module

variable {K : Type*} [Field K]

-- The source and target are different types representing two-dimensional spaces.
example (T : (Fin 2 → K) →ₗ[K] K × K) (S : (K × K) →ₗ[K] (Fin 2 → K))
    (h : S ∘ₗ T = LinearMap.id) (y : K × K) : T (S y) = y := by
  have hd : finrank K (Fin 2 → K) = finrank K (K × K) := by simp [finrank_prod]
  exact DFunLike.congr_fun ((comp_eq_id_comm_of_finrank_eq_finrank hd).mp h) y

-- The reverse implication also accepts a right inverse given pointwise.
example (T : (Fin 2 → K) →ₗ[K] K × K) (S : (K × K) →ₗ[K] (Fin 2 → K))
    (h : ∀ y, T (S y) = y) : S ∘ₗ T = LinearMap.id := by
  apply (comp_eq_id_comm_of_finrank_eq_finrank (by simp [finrank_prod])).mpr
  exact LinearMap.ext h

-- When dimensions differ, projecting onto the first coordinate undoes inclusion only on one side.
example : fst K K K ∘ₗ inl K K K = LinearMap.id ∧ inl K K K ∘ₗ fst K K K ≠ LinearMap.id := by
  refine ⟨rfl, fun h ↦ ?_⟩
  have he := congrArg Prod.snd (DFunLike.congr_fun h (0, 1))
  simp at he

end MathlibExtTest.LinearAlgebra.FiniteDimensional.OneSidedInverse
