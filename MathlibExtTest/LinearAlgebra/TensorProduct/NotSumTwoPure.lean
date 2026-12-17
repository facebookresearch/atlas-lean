/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorProduct.NotSumTwoPure
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Field.ZMod

open Module TensorProduct
open scoped TensorProduct

-- Rectangular factors over the two-element field: cancellation in characteristic two does not
-- remove the obstruction.
example : ∃ t : (Fin 3 → ZMod 2) ⊗[ZMod 2] (Fin 4 → ZMod 2),
    ∀ x y u v, t ≠ x ⊗ₜ[ZMod 2] u + y ⊗ₜ[ZMod 2] v :=
  exists_ne_tmul_add_tmul (by simp) (by simp)

-- If the first factor is a plane, every tensor is a sum of two pure tensors: use the two rows.
private theorem two_rows {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (t : (Fin 2 → K) ⊗[K] W) : ∃ (x y : Fin 2 → K) (u v : W), t = x ⊗ₜ[K] u + y ⊗ₜ[K] v := by
  classical
  let b := Pi.basisFun K (Fin 2)
  obtain ⟨a, h⟩ := t.eq_repr_basis_left b
  refine ⟨b 0, b 1, a 0, a 1, ?_⟩
  rw [← h, Finsupp.sum_fintype, Fin.sum_univ_two]
  simp

-- Swapping factors shows the second dimension bound cannot be weakened either.
example {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (t : V ⊗[K] (Fin 2 → K)) :
    ∃ (x y : V) (u v : Fin 2 → K), t = x ⊗ₜ[K] u + y ⊗ₜ[K] v := by
  obtain ⟨u, v, x, y, h⟩ := two_rows (TensorProduct.comm K V _ t)
  refine ⟨x, y, u, v, (TensorProduct.comm K V _).injective ?_⟩
  simpa only [map_add, comm_tmul] using h
