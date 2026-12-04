/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.SuperAlgebra.WeilHom
import MathlibExt.LinearAlgebra.ExteriorAlgebra.SuperWeil
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.CategoryTheory.Iso
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.NormNum

/-! Morphisms of super-Weil algebras. Linear maps induce morphisms of exterior algebras, between
carriers in different universes; scalings give nonidentity morphisms and an isomorphism in the
bundled category; Koszul tensor products of morphisms preserve identities and composition. -/

noncomputable section

open scoped TensorProduct

namespace MathlibExtTest.SuperWeilHom

local instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

/-! ### Exterior algebras and linear maps -/

section Exterior

variable {V V' : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
variable [AddCommGroup V'] [Module ℚ V'] [FiniteDimensional ℚ V']

/-- The morphism of exterior super-Weil algebras induced by a linear map. -/
def exteriorHom (f : V →ₗ[ℚ] V') :
    (ExteriorAlgebra.superWeilAlgebra ℚ V).Hom (ExteriorAlgebra.superWeilAlgebra ℚ V') where
  toAlgHom := ExteriorAlgebra.map f
  map_parity' x := (ExteriorAlgebra.involute_map_apply ℚ V f x).symm
  map_augmentation' := ExteriorAlgebra.algebraMapInv_map ℚ V f

@[simp]
lemma exteriorHom_ι (f : V →ₗ[ℚ] V') (m : V) :
    exteriorHom f (ExteriorAlgebra.ι ℚ m) = ExteriorAlgebra.ι ℚ (f m) :=
  ExteriorAlgebra.map_apply_ι f m

end Exterior

abbrev E := ExteriorAlgebra ℚ (Fin 2 → ℚ)

abbrev X : SuperWeilAlgebra ℚ E := ExteriorAlgebra.superWeilAlgebra ℚ (Fin 2 → ℚ)

def e (i : Fin 2) : E := ExteriorAlgebra.ι ℚ (Pi.single i 1)

/-- Scaling every generator by `c`. -/
abbrev scale (c : ℚ) : X.Hom X := exteriorHom (c • LinearMap.id)

example (c : ℚ) (i : Fin 2) : scale c (e i) = c • e i := by
  simp [e, ExteriorAlgebra.ι]

example (c : ℚ) (x : E) : scale c (X.super.parity x) = X.super.parity (scale c x) :=
  (scale c).map_parity x

example (c : ℚ) (x : E) : X.augmentation (scale c x) = X.augmentation x :=
  (scale c).map_augmentation x

example (c : ℚ) (x : E) : (scale c).toAlgHom x = scale c x := by
  rw [SuperWeilAlgebra.Hom.coe_toAlgHom]

example (x : E) : SuperWeilAlgebra.Hom.id X x = x :=
  SuperWeilAlgebra.Hom.id_apply x

-- Composition applies the first morphism first; scalings multiply.
example (c d : ℚ) (i : Fin 2) : (scale d).comp (scale c) (e i) = (d * c) • e i := by
  rw [SuperWeilAlgebra.Hom.comp_apply]
  simp [e, ExteriorAlgebra.ι, smul_smul, mul_comm]

lemma scale_comp_scale_inv : (scale (1 / 2)).comp (scale 2) = SuperWeilAlgebra.Hom.id X := by
  ext x
  change ExteriorAlgebra.map _ (ExteriorAlgebra.map _ x) = x
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, LinearMap.smul_comp, LinearMap.comp_smul,
    smul_smul, show (1 / 2 * 2 : ℚ) = 1 by norm_num, one_smul, LinearMap.id_comp,
    ExteriorAlgebra.map_id, AlgHom.id_apply]

lemma scale_inv_comp_scale : (scale 2).comp (scale (1 / 2)) = SuperWeilAlgebra.Hom.id X := by
  ext x
  change ExteriorAlgebra.map _ (ExteriorAlgebra.map _ x) = x
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, LinearMap.smul_comp, LinearMap.comp_smul,
    smul_smul, show (2 * (1 / 2) : ℚ) = 1 by norm_num, one_smul, LinearMap.id_comp,
    ExteriorAlgebra.map_id, AlgHom.id_apply]

/-! ### Carriers in different universes -/

abbrev XU : SuperWeilAlgebra ℚ (ExteriorAlgebra ℚ (ULift.{1} (Fin 2 → ℚ))) :=
  ExteriorAlgebra.superWeilAlgebra ℚ (ULift.{1} (Fin 2 → ℚ))

def up : X.Hom XU := exteriorHom ULift.moduleEquiv.symm.toLinearMap

def down : XU.Hom X := exteriorHom ULift.moduleEquiv.toLinearMap

-- A composite through `Type 1` returns to `Type 0` and is the identity on generators.
example (m : Fin 2 → ℚ) : down.comp up (ExteriorAlgebra.ι ℚ m) = ExteriorAlgebra.ι ℚ m := by
  rw [SuperWeilAlgebra.Hom.comp_apply, up, down, exteriorHom_ι, exteriorHom_ι]
  rfl

example : down.comp up = SuperWeilAlgebra.Hom.id X := by
  ext x
  change ExteriorAlgebra.map _ (ExteriorAlgebra.map _ x) = x
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  have h : ULift.moduleEquiv.toLinearMap ∘ₗ ULift.moduleEquiv.symm.toLinearMap =
      (LinearMap.id : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) := by
    ext m
    rfl
  rw [h, ExteriorAlgebra.map_id, AlgHom.id_apply]

/-! ### Koszul tensor products of morphisms -/

abbrev D := TrivSqZeroExt ℚ ℚ

instance : Module.Finite ℚ D := by
  change Module.Finite ℚ (ℚ × ℚ)
  infer_instance

def dual : SuperWeilAlgebra ℚ D where
  super := SuperCommAlgebra.ofCommRing ℚ D
  augmentation := TrivSqZeroExt.fstHom ℚ ℚ ℚ
  augmentation_parity _ := rfl
  moduleFinite := inferInstance
  order := 1
  kernel_products x hx := by
    have h0 : (x 0).fst = 0 := hx 0
    have h1 : (x 1).fst = 0 := hx 1
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, h0, h1]

local notation "T" => dual.super.parity.parityPiece ᵍ⊗[ℚ] X.super.parity.parityPiece

example (a : D) (i : Fin 2) :
    (SuperWeilAlgebra.Hom.id dual).tensorMap (scale 2) (a ᵍ⊗ₜ[ℚ] e i : T) =
      a ᵍ⊗ₜ[ℚ] ((2 : ℚ) • e i) := by
  rw [SuperWeilAlgebra.Hom.tensorMap_tmul]
  simp [e, ExteriorAlgebra.ι]

example : (SuperWeilAlgebra.Hom.id dual).tensorMap (SuperWeilAlgebra.Hom.id X) =
    SuperWeilAlgebra.Hom.id (dual.tensorProduct X) :=
  SuperWeilAlgebra.Hom.tensorMap_id dual X

example : ((SuperWeilAlgebra.Hom.id dual).tensorMap (scale (1 / 2))).comp
      ((SuperWeilAlgebra.Hom.id dual).tensorMap (scale 2)) =
    SuperWeilAlgebra.Hom.id (dual.tensorProduct X) := by
  rw [← SuperWeilAlgebra.Hom.tensorMap_comp, scale_comp_scale_inv]
  exact SuperWeilAlgebra.Hom.tensorMap_id dual X

-- Tensor maps compose across the universes of `X` and `XU`.
example : (SuperWeilAlgebra.Hom.id dual).tensorMap (down.comp up) =
    ((SuperWeilAlgebra.Hom.id dual).tensorMap down).comp
      ((SuperWeilAlgebra.Hom.id dual).tensorMap up) :=
  SuperWeilAlgebra.Hom.tensorMap_comp (SuperWeilAlgebra.Hom.id dual)
    (SuperWeilAlgebra.Hom.id dual) down up

-- Tensor maps preserve the tensor augmentation and parity.
example (t : T) : (dual.tensorProduct X).augmentation
    ((SuperWeilAlgebra.Hom.id dual).tensorMap (scale 2) t) =
      (dual.tensorProduct X).augmentation t :=
  SuperWeilAlgebra.Hom.map_augmentation _ t

/-! ### The bundled category -/

section Category

open CategoryTheory

/-- Scaling by two is an isomorphism in the category of super-Weil algebras. -/
def scaleIso : SuperWeilAlgCat.of X ≅ SuperWeilAlgCat.of X where
  hom := scale 2
  inv := scale (1 / 2)
  hom_inv_id := scale_comp_scale_inv
  inv_hom_id := scale_inv_comp_scale

example (i : Fin 2) : scaleIso.hom (e i) = (2 : ℚ) • e i := by
  change scale 2 (e i) = _
  simp [e, ExteriorAlgebra.ι]

example (x : E) : (𝟙 (SuperWeilAlgCat.of X)) x = x := by
  rw [CategoryTheory.id_apply]

/-- Scaling by `c` as a morphism of the bundled category. -/
abbrev scaleCat (c : ℚ) : SuperWeilAlgCat.of X ⟶ SuperWeilAlgCat.of X := scale c

example (i : Fin 2) : (scaleIso.hom ≫ scaleCat 3) (e i) = (3 * 2 : ℚ) • e i := by
  rw [CategoryTheory.comp_apply]
  change scale 3 (scale 2 (e i)) = _
  simp [e, ExteriorAlgebra.ι, smul_smul, mul_comm]

example : scaleIso.hom ≫ scaleIso.inv = 𝟙 (SuperWeilAlgCat.of X) :=
  scaleIso.hom_inv_id

end Category

end MathlibExtTest.SuperWeilHom
