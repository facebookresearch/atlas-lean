/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Faithfully flat order reflection for scalar-extended subalgebras

A faithfully flat coefficient algebra reflects inclusion of subalgebras from the ranges
of the actual tensor maps. In particular, the intersection of such a range with the image
of `a ↦ 1 ⊗ₜ a` consists precisely of the elements of the original subalgebra.
-/

@[expose] public section

open scoped TensorProduct

namespace Subalgebra

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
  [CommRing B] [Algebra R B] [Module.FaithfullyFlat R B]

/-- Membership in the actual extended range on a tensor `1 ⊗ₜ a` descends to membership of `a`.
The test is the native quotient by the underlying submodule. -/
theorem one_tmul_mem_tensorProduct_range_iff (U : Subalgebra R A) (a : A) :
    (1 : B) ⊗ₜ[R] a ∈ (Algebra.TensorProduct.map (AlgHom.id B B) U.val).range ↔ a ∈ U := by
  refine ⟨fun h ↦ ?_, fun ha ↦ U.tmul_mem_baseChange ha 1⟩
  change (1 : B) ⊗ₜ[R] a ∈ LinearMap.range (U.toSubmodule.subtype.lTensor B) at h
  rw [← lTensor_mkQ] at h
  have he := LinearMap.mem_ker.mp h
  rw [LinearMap.lTensor_tmul] at he
  apply (Submodule.Quotient.mk_eq_zero (p := U.toSubmodule)).mp
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := B)
  change (1 : B) ⊗ₜ[R] (Submodule.Quotient.mk a : A ⧸ U.toSubmodule) = 0 at he
  simpa only [TensorProduct.mk_apply, TensorProduct.tmul_zero] using he

/-- Inclusion of the actual tensor-map ranges is equivalent to the original inclusion. -/
theorem tensorProduct_range_le_iff_of_faithfullyFlat (U V : Subalgebra R A) :
    (Algebra.TensorProduct.map (AlgHom.id B B) U.val).range ≤
      (Algebra.TensorProduct.map (AlgHom.id B B) V.val).range ↔ U ≤ V := by
  change U.toSubmodule.baseChange B ≤ V.toSubmodule.baseChange B ↔
    U.toSubmodule ≤ V.toSubmodule
  exact Submodule.baseChange_le_iff

/-- Equality of the actual tensor-map ranges is equivalent to the original equality. -/
theorem tensorProduct_range_eq_iff_of_faithfullyFlat (U V : Subalgebra R A) :
    (Algebra.TensorProduct.map (AlgHom.id B B) U.val).range =
      (Algebra.TensorProduct.map (AlgHom.id B B) V.val).range ↔ U = V := by
  simp only [le_antisymm_iff, tensorProduct_range_le_iff_of_faithfullyFlat]

end Subalgebra
