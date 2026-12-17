/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KoszulComplex.GeneratorTopDegreeReaders
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Native top coordinates for a finite ordered generator basis

The given basis has `n` elements. Its top exterior-power coordinate is injective,
and the original basis wedge reads one. This earns an actual coordinate equivalence,
including after tensoring an arbitrary coefficient module; flatness is unnecessary.
The matrix formula concerns the actual exterior map, without a cycle assertion.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory
open scoped TensorProduct

namespace KoszulComplex

universe u v w h c

variable (R : Type u) [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

private theorem fullTopIndex_unique (n : ℕ) (s : Set.powersetCard (Fin n) n) :
    s = Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.refl (Fin n)) := by
  apply Subtype.ext
  have hs : s.val = Finset.univ := Finset.eq_univ_of_card s.val (by simpa using s.property)
  have ht : (Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.refl (Fin n))).val =
      Finset.univ := Finset.eq_univ_of_card _ (by simp)
  exact hs.trans ht.symm

/-- A finite ordered generator basis has an injective original top coordinate. -/
theorem generatorTopReader_injective (n : ℕ) (b : Module.Basis (Fin n) R M) :
    Function.Injective (generatorTopReader R n b) := by
  intro z t hzt
  apply (b.exteriorPower n).repr.injective
  apply Finsupp.ext
  intro s
  rw [fullTopIndex_unique n s, exteriorPower.basis_repr_apply,
    exteriorPower.basis_repr_apply]
  exact hzt

/-- The existing top coordinate and original basis wedge earn their actual equivalence. -/
def generatorTopCoordinateEquiv (n : ℕ) (b : Module.Basis (Fin n) R M) :
    (⋀[R]^n M) ≃ₗ[R] R :=
  LinearEquiv.ofBijective (generatorTopReader R n b)
    ⟨generatorTopReader_injective R n b, fun r =>
      ⟨r • exteriorPower.ιMulti R n b, by
        rw [map_smul, generatorTopReader_basis, smul_eq_mul, mul_one]⟩⟩

/-- The earned equivalence keeps the original native exterior coordinate. -/
theorem generatorTopCoordinateEquiv_apply (n : ℕ) (b : Module.Basis (Fin n) R M)
    (z : ⋀[R]^n M) : generatorTopCoordinateEquiv R n b z = generatorTopReader R n b z := rfl

/-- Every actual top exterior vector is its original coordinate times the basis wedge. -/
theorem generatorTopVector_normalform (n : ℕ) (b : Module.Basis (Fin n) R M)
    (z : ⋀[R]^n M) : z = generatorTopReader R n b z • exteriorPower.ιMulti R n b := by
  apply generatorTopReader_injective R n b
  rw [map_smul, generatorTopReader_basis, smul_eq_mul, mul_one]

/-- The actual exterior map sends the original top wedge to its native determinant multiple. -/
theorem generatorTopVector_map (n : ℕ) (b : Module.Basis (Fin n) R M)
    (d : Module.Basis (Fin n) R N) (a : M →ₗ[R] N) :
    exteriorPower.map n a (exteriorPower.ιMulti R n b) =
      (LinearMap.toMatrix b d a).det • exteriorPower.ιMulti R n d := by
  apply generatorTopReader_injective R n d
  rw [generatorTopReader_map, map_smul, generatorTopReader_basis, smul_eq_mul, mul_one]

/-- Tensoring the earned top coordinate retains an arbitrary original coefficient module. -/
def generatorTensorTopCoordinateEquiv (C : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin n) R M) :
    (C ⊗[R] ULift.{h} (⋀[R]^n M)) ≃ₗ[R] C :=
  (TensorProduct.congr (LinearEquiv.refl R C)
    ((ULift.moduleEquiv : ULift.{h} (⋀[R]^n M) ≃ₗ[R] (⋀[R]^n M)).trans
      (generatorTopCoordinateEquiv R n b))).trans (TensorProduct.rid R C)

/-- The original coefficient, tensored with the actual basis wedge, reads unchanged. -/
theorem generatorTensorTopCoordinateEquiv_tmul (C : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin n) R M) (r : C) :
    generatorTensorTopCoordinateEquiv R C n b
        (r ⊗ₜ[R] ULift.up (exteriorPower.ιMulti R n b)) = r := by
  rw [generatorTensorTopCoordinateEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul]
  change TensorProduct.rid R C (r ⊗ₜ[R] generatorTopReader R n b
    (exteriorPower.ιMulti R n b)) = r
  rw [generatorTopReader_basis, TensorProduct.rid_tmul, one_smul]

/-- Every actual tensor top vector has its original coefficient normal form. -/
theorem generatorTensorTopVector_normalform (C : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin n) R M) (z : C ⊗[R] ULift.{h} (⋀[R]^n M)) :
    z = generatorTensorTopCoordinateEquiv R C n b z ⊗ₜ[R]
      ULift.up (exteriorPower.ιMulti R n b) := by
  apply (generatorTensorTopCoordinateEquiv R C n b).injective
  rw [generatorTensorTopCoordinateEquiv_tmul]

end KoszulComplex
