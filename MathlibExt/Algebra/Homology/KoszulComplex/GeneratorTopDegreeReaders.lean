/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KoszulComplex.GeneratorTensorHomology
public import MathlibExt.Algebra.Homology.KoszulComplex.Polynomial.GeneratorMatrixMaps
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Determinant

/-!
# Native determinant readers of actual top-degree Koszul generator maps

The existing native top exterior coordinate `ιMultiDual` reads the actual exterior map on an
original ordered basis wedge as the determinant of the generator matrix. The lifted Koszul
map has the same reader. Native tensor right-unitor and tensor maps give its coefficient-
module reader, where the determinant acts on the original coefficient element.

The determinant formula and composition hold without a unit hypothesis. An actual generator
equivalence, or a unit determinant used to construct that equivalence, has its native Koszul
and tensor-homology comparisons from the preceding module. No noninvertible matrix is assigned
an isomorphism, and no arbitrary coefficient tensor/homology interchange is assumed.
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

private def fullExteriorIndex (n : ℕ) : Set.powersetCard (Fin n) n :=
  Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.refl (Fin n))

private theorem fullExteriorEnumeration (n : ℕ) :
    Set.powersetCard.ofFinEmbEquiv.symm (fullExteriorIndex n) = OrderEmbedding.refl (Fin n) :=
  Equiv.symm_apply_apply _ _

/-- The native top exterior coordinate in the actual ordered target basis. -/
abbrev generatorTopReader (n : ℕ) (b : Module.Basis (Fin n) R N) : (⋀[R]^n N) →ₗ[R] R :=
  exteriorPower.ιMultiDual R n b (Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.refl (Fin n)))

/-- The original source basis wedge is read after the actual exterior generator map. -/
theorem generatorTopReader_map (n : ℕ) (b : Module.Basis (Fin n) R M)
    (d : Module.Basis (Fin n) R N) (a : M →ₗ[R] N) :
    generatorTopReader R n d (exteriorPower.map n a (exteriorPower.ιMulti R n b)) =
      (LinearMap.toMatrix b d a).det := by
  rw [exteriorPower.map_apply_ιMulti, exteriorPower.ιMultiDual_apply_ιMulti]
  have ht : (Matrix.of fun i j => d.coord
      (Set.powersetCard.ofFinEmbEquiv.symm (fullExteriorIndex n) j) (a (b i))) =
        (LinearMap.toMatrix b d a).transpose := by
    apply Matrix.ext
    intro i j
    rw [fullExteriorEnumeration]
    simp only [Matrix.of_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply,
      Module.Basis.coord_apply]
    rfl
  rw [ht, Matrix.det_transpose]

/-- The original target basis wedge has native top coordinate one. -/
theorem generatorTopReader_basis (n : ℕ) (b : Module.Basis (Fin n) R M) :
    generatorTopReader R n b (exteriorPower.ιMulti R n b) = 1 := by
  have h := generatorTopReader_map R n b b (LinearMap.id : M →ₗ[R] M)
  simpa only [exteriorPower.map_id, LinearMap.id_apply, LinearMap.toMatrix_id,
    Matrix.det_one] using h

/-- The actual lifted Koszul component retains the native determinant reader. -/
theorem liftedGeneratorMap_topReader (n : ℕ) (b : Module.Basis (Fin n) R M)
    (d : Module.Basis (Fin n) R N) (x : M →ₗ[R] R) (y : N →ₗ[R] R)
    (a : M →ₗ[R] N) (hxy : y.comp a = x) :
    generatorTopReader R n d
        ((((liftedGeneratorMap.{u, v, w, h} R x y a hxy).f n).hom
          (ULift.up (exteriorPower.ιMulti R n b))).down) =
      (LinearMap.toMatrix b d a).det := by
  rw [liftedGeneratorMap_apply, ULift.down_up]
  exact generatorTopReader_map R n b d a

/-- Original coefficient scalars are retained by the actual native determinant reader. -/
theorem liftedGeneratorMap_topReader_smul (n : ℕ) (b : Module.Basis (Fin n) R M)
    (d : Module.Basis (Fin n) R N) (x : M →ₗ[R] R) (y : N →ₗ[R] R)
    (a : M →ₗ[R] N) (hxy : y.comp a = x) (r : R) :
    generatorTopReader R n d
        ((((liftedGeneratorMap.{u, v, w, h} R x y a hxy).f n).hom
          (ULift.up (r • exteriorPower.ιMulti R n b))).down) =
      r * (LinearMap.toMatrix b d a).det := by
  rw [liftedGeneratorMap_apply, ULift.down_up, map_smul, map_smul]
  rw [generatorTopReader_map, smul_eq_mul]

/-- The native tensor top reader uses the original coefficient and the right tensor unitor. -/
def generatorTensorTopReader (C : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin n) R N) : C ⊗[R] (⋀[R]^n N) →ₗ[R] C :=
  (TensorProduct.rid R C).toLinearMap.comp
    (TensorProduct.map LinearMap.id (generatorTopReader R n b))

/-- A pure tensor has the actual top coordinate acting on its original coefficient. -/
theorem generatorTensorTopReader_tmul (C : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin n) R N) (r : C) (z : ⋀[R]^n N) :
    generatorTensorTopReader R C n b (r ⊗ₜ[R] z) = generatorTopReader R n b z • r := by
  rw [generatorTensorTopReader, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, TensorProduct.rid_tmul]

/-- The actual tensor exterior map has the determinant acting on the original coefficient. -/
theorem generatorTensorTopReader_map (C : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin n) R M) (d : Module.Basis (Fin n) R N)
    (a : M →ₗ[R] N) (r : C) :
    generatorTensorTopReader R C n d
        (TensorProduct.map LinearMap.id (exteriorPower.map n a)
          (r ⊗ₜ[R] exteriorPower.ιMulti R n b)) =
      (LinearMap.toMatrix b d a).det • r := by
  rw [TensorProduct.map_tmul, LinearMap.id_apply, generatorTensorTopReader_tmul,
    generatorTopReader_map]

universe z

variable {P : Type z} [AddCommGroup P] [Module R P]

/-- The top-degree reader of actual composed generators is the product of native determinants. -/
theorem generatorTopReader_comp (n : ℕ) (b : Module.Basis (Fin n) R M)
    (d : Module.Basis (Fin n) R N) (e : Module.Basis (Fin n) R P)
    (a : M →ₗ[R] N) (q : N →ₗ[R] P) :
    generatorTopReader R n e
        (exteriorPower.map n q (exteriorPower.map n a (exteriorPower.ιMulti R n b))) =
      (LinearMap.toMatrix d e q).det * (LinearMap.toMatrix b d a).det := by
  rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, generatorTopReader_map,
    LinearMap.toMatrix_comp, Matrix.det_mul]

/-- A nonzero determinant readout proves the actual original exterior image is nonzero. -/
theorem generatorExterior_nonzero_of_topReader (n : ℕ) (b : Module.Basis (Fin n) R M)
    (d : Module.Basis (Fin n) R N) (a : M →ₗ[R] N)
    (ha : (LinearMap.toMatrix b d a).det ≠ 0) :
    exteriorPower.map n a (exteriorPower.ιMulti R n b) ≠ 0 := by
  intro h
  have hr := generatorTopReader_map R n b d a
  rw [h, map_zero] at hr
  exact ha hr.symm

/-- A nonzero actual coefficient readout proves the original tensor image is nonzero. -/
theorem generatorTensorExterior_nonzero_of_topReader (C : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin n) R M) (d : Module.Basis (Fin n) R N)
    (a : M →ₗ[R] N) (r : C) (hr : (LinearMap.toMatrix b d a).det • r ≠ 0) :
    TensorProduct.map LinearMap.id (exteriorPower.map n a)
      (r ⊗ₜ[R] exteriorPower.ιMulti R n b) ≠ 0 := by
  intro h
  have hread := generatorTensorTopReader_map R C n b d a r
  rw [h, map_zero] at hread
  exact hr hread.symm

end KoszulComplex
