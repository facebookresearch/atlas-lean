/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KoszulComplex.LiftedGeneratorMaps
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.LinearAlgebra.Determinant

/-!
# Actual invertible generator changes and native Koszul homology comparisons

An actual linear equivalence of generators, compatible with the two actual functionals, has
the inverse compatible generator map. Native exterior maps and the original lifted Koszul
models give the whole-complex isomorphism. Its native homology isomorphism retains the cycle,
homology projection and opcycle maps in every degree.

For a finite free generator module, a unit determinant constructs the actual linear
equivalence by Mathlib's native `equivOfIsUnitDet`. No chain-map isomorphism or homology
comparison is assumed. Coefficient change is not inferred to be invertible from this result.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace KoszulComplex

universe u v w h

variable (R : Type u) [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

local notation "Uᴹ" => ModuleCat.uliftFunctor.{max u v w h, max u v} R
local notation "Uᴺ" => ModuleCat.uliftFunctor.{max u v w h, max u w} R
local notation "Kᴹ" x => (Uᴹ.mapHomologicalComplex (ComplexShape.down ℕ)).obj (complex R M x)
local notation "Kᴺ" y => (Uᴺ.mapHomologicalComplex (ComplexShape.down ℕ)).obj (complex R N y)

/-- Functional compatibility for an actual linear equivalence gives its actual inverse equation. -/
theorem generatorEquiv_inverse_functional (x : M →ₗ[R] R) (y : N →ₗ[R] R)
    (e : M ≃ₗ[R] N) (hxy : y.comp e.toLinearMap = x) :
    x.comp e.symm.toLinearMap = y := by
  rw [← hxy, LinearMap.comp_assoc]
  simp

/-- The actual invertible generator change gives the original lifted Koszul isomorphism. -/
def liftedGeneratorIso (x : M →ₗ[R] R) (y : N →ₗ[R] R)
    (e : M ≃ₗ[R] N) (hxy : y.comp e.toLinearMap = x) : Kᴹ x ≅ Kᴺ y where
  hom := liftedGeneratorMap R x y e.toLinearMap hxy
  inv := liftedGeneratorMap.{u, w, v, h} R y x e.symm.toLinearMap
    (generatorEquiv_inverse_functional R x y e hxy)
  hom_inv_id := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro z
    change ULift.up (exteriorPower.map n e.symm.toLinearMap
      (exteriorPower.map n e.toLinearMap z.down)) = z
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]
    simp
  inv_hom_id := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro z
    change ULift.up (exteriorPower.map n e.toLinearMap
      (exteriorPower.map n e.symm.toLinearMap z.down)) = z
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]
    simp

/-- The original forward isomorphism map is the actual functional-compatible generator map. -/
theorem liftedGeneratorIso_hom (x : M →ₗ[R] R) (y : N →ₗ[R] R)
    (e : M ≃ₗ[R] N) (hxy : y.comp e.toLinearMap = x) :
    (liftedGeneratorIso R x y e hxy).hom = liftedGeneratorMap R x y e.toLinearMap hxy := rfl

/-- The inverse isomorphism retains the original inverse generator map. -/
theorem liftedGeneratorIso_inv (x : M →ₗ[R] R) (y : N →ₗ[R] R)
    (e : M ≃ₗ[R] N) (hxy : y.comp e.toLinearMap = x) :
    (liftedGeneratorIso R x y e hxy).inv = liftedGeneratorMap.{u, w, v, h} R y x
      e.symm.toLinearMap (generatorEquiv_inverse_functional R x y e hxy) := rfl

/-- Native homology of the actual isomorphism gives its all-degree comparison. -/
def liftedGeneratorHomologyIso (x : M →ₗ[R] R) (y : N →ₗ[R] R)
    (e : M ≃ₗ[R] N) (hxy : y.comp e.toLinearMap = x) (n : ℕ) :
    (Kᴹ x).homology n ≅ (Kᴺ y).homology n :=
  HomologicalComplex.homologyMapIso (liftedGeneratorIso R x y e hxy) n

/-- The all-degree native comparison retains the actual original forward homology map. -/
theorem liftedGeneratorHomologyIso_hom (x : M →ₗ[R] R) (y : N →ₗ[R] R)
    (e : M ≃ₗ[R] N) (hxy : y.comp e.toLinearMap = x) (n : ℕ) :
    (liftedGeneratorHomologyIso R x y e hxy n).hom =
      HomologicalComplex.homologyMap (liftedGeneratorMap R x y e.toLinearMap hxy) n := rfl

/-- The original native homology projection square is retained in every degree. -/
@[reassoc]
theorem liftedGeneratorHomologyIso_π (x : M →ₗ[R] R) (y : N →ₗ[R] R)
    (e : M ≃ₗ[R] N) (hxy : y.comp e.toLinearMap = x) (n : ℕ) :
    (Kᴹ x).homologyπ n ≫ (liftedGeneratorHomologyIso R x y e hxy n).hom =
      HomologicalComplex.cyclesMap (liftedGeneratorMap R x y e.toLinearMap hxy) n ≫
        (Kᴺ y).homologyπ n := by
  rw [liftedGeneratorHomologyIso_hom]
  exact HomologicalComplex.homologyπ_naturality _ _

/-- The original native homology inclusion square is retained in every degree. -/
@[reassoc]
theorem liftedGeneratorHomologyIso_ι (x : M →ₗ[R] R) (y : N →ₗ[R] R)
    (e : M ≃ₗ[R] N) (hxy : y.comp e.toLinearMap = x) (n : ℕ) :
    (liftedGeneratorHomologyIso R x y e hxy n).hom ≫ (Kᴺ y).homologyι n =
      (Kᴹ x).homologyι n ≫
        HomologicalComplex.opcyclesMap (liftedGeneratorMap R x y e.toLinearMap hxy) n := by
  rw [liftedGeneratorHomologyIso_hom]
  exact HomologicalComplex.homologyι_naturality _ _

section Determinant

variable [Module.Free R M] [Module.Finite R M]

/-- A native unit determinant constructs the actual compatible generator equivalence. -/
def generatorEquivOfUnitDet (a : M →ₗ[R] M) (ha : IsUnit a.det) : M ≃ₗ[R] M :=
  LinearMap.equivOfIsUnitDet ha

/-- Native determinant inversion retains the original linear generator map. -/
theorem generatorEquivOfUnitDet_coe (a : M →ₗ[R] M) (ha : IsUnit a.det) :
    (generatorEquivOfUnitDet R a ha).toLinearMap = a :=
  LinearMap.coe_equivOfIsUnitDet ha

/-- A unit determinant and actual functional compatibility earn the original model Iso. -/
def liftedGeneratorIsoOfUnitDet (x y : M →ₗ[R] R) (a : M →ₗ[R] M)
    (hxy : y.comp a = x) (ha : IsUnit a.det) :=
  liftedGeneratorIso.{u, v, v, h} R x y (generatorEquivOfUnitDet R a ha)
    (by rw [generatorEquivOfUnitDet_coe]; exact hxy)

/-- The determinant-earned isomorphism keeps the actual matrix homology map. -/
theorem liftedGeneratorIsoOfUnitDet_homology (x y : M →ₗ[R] R) (a : M →ₗ[R] M)
    (hxy : y.comp a = x) (ha : IsUnit a.det) (n : ℕ) :
    HomologicalComplex.homologyMap (liftedGeneratorIsoOfUnitDet R x y a hxy ha).hom n =
      HomologicalComplex.homologyMap (liftedGeneratorMap.{u, v, v, h} R x y a hxy) n := by
  rw [liftedGeneratorIsoOfUnitDet, liftedGeneratorIso_hom, generatorEquivOfUnitDet_coe]

end Determinant

end KoszulComplex
