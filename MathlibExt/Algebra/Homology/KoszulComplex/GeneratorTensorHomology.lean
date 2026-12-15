/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KoszulComplex.GeneratorIsomorphismHomology
public import MathlibExt.Algebra.Category.ModuleCat.TensorBifunctor
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Actual coefficient tensor and native homology maps for compatible Koszul generators

The existing mixed-universe tensor bifunctor acts on the actual lifted generator map.
Pure-tensor readers retain the original coefficient and exterior generator images. Native
coefficient-map naturality gives the whole tensor-complex square, and native homology of those
tensor complexes retains the square in every degree. No tensor/homology interchange is claimed.

An actual invertible generator map gives a native tensor-complex isomorphism, and hence its
native homology isomorphism, for every coefficient module. This uses preservation of actual
isomorphisms by a functor and requires no flatness of the coefficient module.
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

local notation "H" => max u v w h
local notation "Uᴹ" => ModuleCat.uliftFunctor.{max u v w h, max u v} R
local notation "Uᴺ" => ModuleCat.uliftFunctor.{max u v w h, max u w} R
local notation "Kᴹ" x => (Uᴹ.mapHomologicalComplex (ComplexShape.down ℕ)).obj (complex R M x)
local notation "Kᴺ" y => (Uᴺ.mapHomologicalComplex (ComplexShape.down ℕ)).obj (complex R N y)
local notation "T" C => (ModuleCat.tensorBifunctorAt.{u, c, max u v w h} R).obj C

/-- The actual mixed-universe tensor image of the original lifted generator map. -/
def liftedGeneratorTensorMap (C : ModuleCat.{c} R) (x : M →ₗ[R] R) (y : N →ₗ[R] R)
    (a : M →ₗ[R] N) (hxy : y.comp a = x) :
    ((T C).mapHomologicalComplex (ComplexShape.down ℕ)).obj (Kᴹ x) ⟶
      ((T C).mapHomologicalComplex (ComplexShape.down ℕ)).obj (Kᴺ y) :=
  ((T C).mapHomologicalComplex (ComplexShape.down ℕ)).map (liftedGeneratorMap R x y a hxy)

/-- The original coefficient remains unchanged on the actual mapped exterior pure tensor. -/
theorem liftedGeneratorTensorMap_tmul (C : ModuleCat.{c} R) (x : M →ₗ[R] R)
    (y : N →ₗ[R] R) (a : M →ₗ[R] N) (hxy : y.comp a = x)
    (n : ℕ) (r : C) (z : (Kᴹ x).X n) :
    ((liftedGeneratorTensorMap R C x y a hxy).f n).hom (r ⊗ₜ[R] z) =
      r ⊗ₜ[R] ULift.up (exteriorPower.map n a z.down) := by
  change TensorProduct.map LinearMap.id ((liftedGeneratorMap R x y a hxy).f n).hom
    (r ⊗ₜ[R] z) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply, liftedGeneratorMap_apply]

/-- Original finite wedges retain their coefficient and actual generator images after tensoring. -/
theorem liftedGeneratorTensorMap_tmul_ιMulti (C : ModuleCat.{c} R) (x : M →ₗ[R] R)
    (y : N →ₗ[R] R) (a : M →ₗ[R] N) (hxy : y.comp a = x)
    (n : ℕ) (r : C) (z : Fin n → M) :
    ((liftedGeneratorTensorMap R C x y a hxy).f n).hom
        (r ⊗ₜ[R] ULift.up (exteriorPower.ιMulti R n z)) =
      r ⊗ₜ[R] ULift.up (exteriorPower.ιMulti R n (a ∘ z)) := by
  rw [liftedGeneratorTensorMap_tmul, ULift.down_up, exteriorPower.map_apply_ιMulti]

/-- The original coefficient-map action on a lifted Koszul tensor model. -/
def liftedGeneratorTensorCoefficientMap {C D : ModuleCat.{c} R} (f : C ⟶ D)
    (x : M →ₗ[R] R) :
    ((T C).mapHomologicalComplex (ComplexShape.down ℕ)).obj (Kᴹ x) ⟶
      ((T D).mapHomologicalComplex (ComplexShape.down ℕ)).obj (Kᴹ x) :=
  (NatTrans.mapHomologicalComplex ((ModuleCat.tensorBifunctorAt.{u, c, max u v w h} R).map f)
    (ComplexShape.down ℕ)).app (Kᴹ x)

/-- The native coefficient map reads the original pure tensor without changing its Koszul term. -/
theorem liftedGeneratorTensorCoefficientMap_tmul {C D : ModuleCat.{c} R} (f : C ⟶ D)
    (x : M →ₗ[R] R) (n : ℕ) (r : C) (z : (Kᴹ x).X n) :
    ((liftedGeneratorTensorCoefficientMap R f x).f n).hom (r ⊗ₜ[R] z) = f.hom r ⊗ₜ[R] z := by
  change TensorProduct.map f.hom LinearMap.id (r ⊗ₜ[R] z) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply]

/-- Native tensor coefficient naturality retains the actual whole original generator square. -/
@[reassoc]
theorem liftedGeneratorTensorMap_coefficient_naturality {C D : ModuleCat.{c} R} (f : C ⟶ D)
    (x : M →ₗ[R] R) (y : N →ₗ[R] R) (a : M →ₗ[R] N) (hxy : y.comp a = x) :
    liftedGeneratorTensorMap R C x y a hxy ≫
        liftedGeneratorTensorCoefficientMap.{u, w, v, h, c} R f y =
      liftedGeneratorTensorCoefficientMap R f x ≫ liftedGeneratorTensorMap R D x y a hxy := by
  exact NatTrans.mapHomologicalComplex_naturality
    ((ModuleCat.tensorBifunctorAt.{u, c, max u v w h} R).map f) (liftedGeneratorMap R x y a hxy)

/-- Native homology of the actual tensor complexes has the induced map in every degree. -/
def liftedGeneratorTensorHomologyMap (C : ModuleCat.{c} R) (x : M →ₗ[R] R)
    (y : N →ₗ[R] R) (a : M →ₗ[R] N) (hxy : y.comp a = x) (n : ℕ) :=
  HomologicalComplex.homologyMap (liftedGeneratorTensorMap R C x y a hxy) n

/-- Native homology projection naturality retains the original tensor cycle map. -/
@[reassoc]
theorem liftedGeneratorTensorHomologyMap_π (C : ModuleCat.{c} R) (x : M →ₗ[R] R)
    (y : N →ₗ[R] R) (a : M →ₗ[R] N) (hxy : y.comp a = x) (n : ℕ) :
    (((T C).mapHomologicalComplex (ComplexShape.down ℕ)).obj (Kᴹ x)).homologyπ n ≫
        liftedGeneratorTensorHomologyMap R C x y a hxy n =
      HomologicalComplex.cyclesMap (liftedGeneratorTensorMap R C x y a hxy) n ≫
        (((T C).mapHomologicalComplex (ComplexShape.down ℕ)).obj (Kᴺ y)).homologyπ n := by
  change _ ≫ HomologicalComplex.homologyMap (liftedGeneratorTensorMap R C x y a hxy) n = _
  exact HomologicalComplex.homologyπ_naturality _ _

/-- Native tensor homology retains the original coefficient square without a flatness premise. -/
theorem liftedGeneratorTensorHomologyMap_coefficient_naturality {C D : ModuleCat.{c} R}
    (f : C ⟶ D) (x : M →ₗ[R] R) (y : N →ₗ[R] R)
    (a : M →ₗ[R] N) (hxy : y.comp a = x) (n : ℕ) :
    liftedGeneratorTensorHomologyMap R C x y a hxy n ≫
        HomologicalComplex.homologyMap
          (liftedGeneratorTensorCoefficientMap.{u, w, v, h, c} R f y) n =
      HomologicalComplex.homologyMap (liftedGeneratorTensorCoefficientMap R f x) n ≫
        liftedGeneratorTensorHomologyMap R D x y a hxy n := by
  have h := congrArg (fun g => HomologicalComplex.homologyMap g n)
    (liftedGeneratorTensorMap_coefficient_naturality R f x y a hxy)
  simpa only [HomologicalComplex.homologyMap_comp, liftedGeneratorTensorHomologyMap] using h

/-- An actual generator equivalence gives the native tensor-complex isomorphism for every C. -/
def liftedGeneratorTensorIso (C : ModuleCat.{c} R) (x : M →ₗ[R] R) (y : N →ₗ[R] R)
    (e : M ≃ₗ[R] N) (hxy : y.comp e.toLinearMap = x) :=
  ((T C).mapHomologicalComplex (ComplexShape.down ℕ)).mapIso (liftedGeneratorIso R x y e hxy)

/-- Tensoring the actual equivalence retains its actual original generator chain map. -/
theorem liftedGeneratorTensorIso_hom (C : ModuleCat.{c} R) (x : M →ₗ[R] R)
    (y : N →ₗ[R] R) (e : M ≃ₗ[R] N) (hxy : y.comp e.toLinearMap = x) :
    (liftedGeneratorTensorIso R C x y e hxy).hom =
      liftedGeneratorTensorMap R C x y e.toLinearMap hxy := rfl

/-- Native homology of the actual tensor-complex Iso gives the all-degree comparison. -/
def liftedGeneratorTensorHomologyIso (C : ModuleCat.{c} R) (x : M →ₗ[R] R)
    (y : N →ₗ[R] R) (e : M ≃ₗ[R] N) (hxy : y.comp e.toLinearMap = x) (n : ℕ) :=
  HomologicalComplex.homologyMapIso (liftedGeneratorTensorIso R C x y e hxy) n

/-- The comparison retains the actual tensor-homology map; flatness is unnecessary for an Iso. -/
theorem liftedGeneratorTensorHomologyIso_hom (C : ModuleCat.{c} R) (x : M →ₗ[R] R)
    (y : N →ₗ[R] R) (e : M ≃ₗ[R] N) (hxy : y.comp e.toLinearMap = x) (n : ℕ) :
    (liftedGeneratorTensorHomologyIso R C x y e hxy n).hom =
      liftedGeneratorTensorHomologyMap R C x y e.toLinearMap hxy n := rfl

/-- The actual tensor target augmentation reads the original native quotient scalar. -/
theorem liftedGeneratorTensorMap_augmentation (C : ModuleCat.{c} R) (x : M →ₗ[R] R)
    (y : N →ₗ[R] R) (a : M →ₗ[R] N) (hxy : y.comp a = x)
    (r : C) (z : (Kᴹ x).X 0) :
    ((T C).map (Uᴺ.map ((augmentation R N y).f 0))).hom
        (((liftedGeneratorTensorMap R C x y a hxy).f 0).hom (r ⊗ₜ[R] z)) =
      r ⊗ₜ[R] ULift.up (ULift.up
        (Ideal.Quotient.mk (ideal R N y) (exteriorPower.zeroEquiv R M z.down))) := by
  rw [liftedGeneratorTensorMap_tmul]
  change TensorProduct.map LinearMap.id (Uᴺ.map ((augmentation R N y).f 0)).hom
    (r ⊗ₜ[R] ULift.up (exteriorPower.map 0 a z.down)) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  change r ⊗ₜ[R] ULift.up (((augmentation R N y).f 0).hom (exteriorPower.map 0 a z.down)) = _
  have h := liftedGeneratorMap_augmentation_reader R x y a hxy z
  change ((augmentation R N y).f 0).hom (exteriorPower.map 0 a z.down) = _ at h
  rw [h]

end KoszulComplex
