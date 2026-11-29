/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from `ZInQKernel/Contrib/OneProof/DeRhamHTMult/Graded.lean`
(https://github.com/Deicyde/diophantine-z-q), compared with the source file at commit
`1cb9b236c5cae24eeef94ed844b6ddd27b38da9e`.
Copyright 2026 the contributors to Deicyde/diophantine-z-q.
Licensed under the Apache License, Version 2.0.
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import MathlibExt.LinearAlgebra.DecreasingFiltration

/-!
# Decreasing filtrations and tensor products

Let `K` be a field, `V` and `W` vector spaces over `K`, and `(Fil^i V)_{i ∈ ℤ}` a decreasing,
separated and exhaustive filtration of `V` (`DecreasingFiltration K V`). The images in `V ⊗_K W` of
the maps `Fil^i V ⊗_K W → V ⊗_K W` are again exhaustive and separated:

* every element of `V ⊗_K W` lies in the image of `Fil^i V ⊗_K W` for some `i`
  (`DecreasingFiltration.exists_mem_range_rTensor`);
* an element of `V ⊗_K W` lying in the image of every `Fil^i V ⊗_K W` is `0`
  (`DecreasingFiltration.eq_zero_of_forall_mem_range_rTensor`), since its coordinates in a basis of
  `W` lie in every `Fil^i V`
  (`TensorProduct.equivFinsuppOfBasisRight_apply_mem_of_mem_range_rTensor`).

Neither statement asks `V` or `W` to be finite-dimensional.
-/

@[expose] public section

open scoped TensorProduct

namespace TensorProduct

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- **The coordinates of an element of the image of `P ⊗_R N` lie in `P`**: let `P` be a submodule
of `M` and `b` a basis of `N`, indexed by a type with decidable equality. If `z ∈ M ⊗_R N` lies in
the image of `P ⊗_R N → M ⊗_R N`, then each coordinate of `z` in the decomposition
`M ⊗_R N ≃ (ι →₀ M)` given by `b` (`TensorProduct.equivFinsuppOfBasisRight`) lies in `P`. -/
theorem equivFinsuppOfBasisRight_apply_mem_of_mem_range_rTensor {ι : Type*} [DecidableEq ι]
    (P : Submodule R M) (b : Module.Basis ι R N) {z : M ⊗[R] N}
    (hz : z ∈ LinearMap.range (LinearMap.rTensor N P.subtype)) (k : ι) :
    equivFinsuppOfBasisRight b z k ∈ P := by
  obtain ⟨y, rfl⟩ := hz
  induction y using TensorProduct.inductionOn with
  | tmul m n =>
    rw [LinearMap.rTensor_tmul, Submodule.subtype_apply, equivFinsuppOfBasisRight_apply_tmul_apply]
    exact P.smul_mem _ m.2
  | add x y hx hy =>
    rw [map_add, map_add, Finsupp.add_apply]
    exact P.add_mem hx hy

end TensorProduct

namespace DecreasingFiltration

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- **Exhaustiveness passes to `V ⊗_K W`**: for a decreasing, separated and exhaustive filtration
`(Fil^i V)` of `V` and any `K`-vector space `W`, every element of `V ⊗_K W` lies in the image of
`Fil^i V ⊗_K W → V ⊗_K W` for some `i : ℤ`. -/
theorem exists_mem_range_rTensor (F : DecreasingFiltration K V) (z : V ⊗[K] W) :
    ∃ i, z ∈ LinearMap.range (LinearMap.rTensor W (F.Fil i).subtype) := by
  have hmono {i j : ℤ} (h : i ≤ j) :
      LinearMap.range (LinearMap.rTensor W (F.Fil j).subtype) ≤
        LinearMap.range (LinearMap.rTensor W (F.Fil i).subtype) := by
    rintro _ ⟨y, rfl⟩
    refine ⟨LinearMap.rTensor W (Submodule.inclusion (F.antitone h)) y, ?_⟩
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, Submodule.subtype_comp_inclusion]
  induction z using TensorProduct.inductionOn with
  | tmul v w =>
    obtain ⟨i, hi⟩ := F.exists_mem_fil v
    exact ⟨i, ⟨(⟨v, hi⟩ : F.Fil i) ⊗ₜ w, rfl⟩⟩
  | add x y hx hy =>
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    exact ⟨min i j, add_mem (hmono (min_le_left i j) hi) (hmono (min_le_right i j) hj)⟩

/-- **Separatedness passes to `V ⊗_K W`**: for a decreasing, separated and exhaustive filtration
`(Fil^i V)` of `V` and any `K`-vector space `W`, an element of `V ⊗_K W` lying in the image of
`Fil^i V ⊗_K W → V ⊗_K W` for every `i : ℤ` is `0`, since its coordinates in a basis of `W` lie in
every `Fil^i V`. -/
theorem eq_zero_of_forall_mem_range_rTensor (F : DecreasingFiltration K V) {z : V ⊗[K] W}
    (hz : ∀ i, z ∈ LinearMap.range (LinearMap.rTensor W (F.Fil i).subtype)) : z = 0 := by
  classical
  let b := Module.Free.chooseBasis K W
  refine (TensorProduct.equivFinsuppOfBasisRight b).injective (Finsupp.ext fun k => ?_)
  rw [map_zero, Finsupp.zero_apply]
  exact F.eq_zero_of_forall_mem_fil fun i =>
    TensorProduct.equivFinsuppOfBasisRight_apply_mem_of_mem_range_rTensor (F.Fil i) b (hz i) k

end DecreasingFiltration
