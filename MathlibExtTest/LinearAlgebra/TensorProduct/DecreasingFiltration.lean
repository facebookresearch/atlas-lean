/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.TensorProduct.DecreasingFiltration

/-!
# Tests for decreasing filtrations and tensor products

For a filtration of `V` and any `W`, every element of `V ⊗ W` lies in the image of some
`Fil^i V ⊗ W` and only `0` lies in all of them; the coordinates of `v ⊗ w` in a basis of `W` lie in
every subspace containing `v`.
-/

open scoped TensorProduct

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

-- Exhaustiveness and separatedness pass to `V ⊗ W`, with no finiteness assumption.
example (F : DecreasingFiltration K V) (z : V ⊗[K] W) :
    (∃ i, z ∈ LinearMap.range (LinearMap.rTensor W (F.Fil i).subtype)) ∧
      ((∀ i, z ∈ LinearMap.range (LinearMap.rTensor W (F.Fil i).subtype)) → z = 0) :=
  ⟨F.exists_mem_range_rTensor z, F.eq_zero_of_forall_mem_range_rTensor⟩

-- The coordinates of `v ⊗ w` in a basis of `W` lie in every subspace `P` containing `v`.
example {ι : Type*} [DecidableEq ι] (P : Submodule K V) (b : Module.Basis ι K W) {v : V}
    (hv : v ∈ P) (w : W) (k : ι) : TensorProduct.equivFinsuppOfBasisRight b (v ⊗ₜ[K] w) k ∈ P :=
  TensorProduct.equivFinsuppOfBasisRight_apply_mem_of_mem_range_rTensor P b
    ⟨(⟨v, hv⟩ : P) ⊗ₜ w, rfl⟩ k
