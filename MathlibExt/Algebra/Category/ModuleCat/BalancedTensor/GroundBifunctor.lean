/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor
public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.Bifunctor

/-!
# Balanced tensor over a commutative ground ring

Let `k` be a commutative ring and `A` a possibly noncommutative `k`-algebra.
Balanced tensor is a bifunctor from right and left `A`-modules to `k`-modules.
Right coefficient maps act on the first representative and left module maps
act on the second. Ground scalar actions are the actual restrictions of the
`Aᵐᵒᵖ` and `A` actions.

This retains the arbitrary ground ring and independent coefficient and
left-module universes, extending the existing integer-valued bifunctor.
-/

@[expose] public section

noncomputable section

universe uk uA w z

open CategoryTheory MulOpposite
open scoped ModuleCat.Algebra

namespace ModuleCat.BalancedTensor

variable (k : Type uk) [CommRing k] (A : Type uA) [Ring A] [Algebra k A]
  {M M' M'' : ModuleCat.{w} Aᵐᵒᵖ}

/-- The ground-linear balanced tensor component of a right coefficient
map, with the actual left-module action and ground restriction. -/
def groundCoefficientComponent (g : M ⟶ M') (X : ModuleCat.{z} A) :
    (functor k A M).obj X ⟶ (functor k A M').obj X := by
  letI : Module k X := Module.compHom X (algebraMap k A)
  let g₀ : M →ₗ[k] M' := ((ModuleCat.restrictScalars (algebraMap k Aᵐᵒᵖ)).map g).hom
  exact ModuleCat.ofHom (TensorProduct.Balanced.map g₀ (LinearMap.id : X →ₗ[k] X)
    (fun a m => g.hom.map_smul (op a) m) (fun _ _ => rfl))

/-- Right coefficient maps retain the left representative. -/
@[simp]
theorem groundCoefficientComponent_mk (g : M ⟶ M') (X : ModuleCat.{z} A) (m : M) (x : X) :
    letI : Module k X := Module.compHom X (algebraMap k A)
    (groundCoefficientComponent k A g X).hom (TensorProduct.Balanced.mk k A M X m x) =
      TensorProduct.Balanced.mk k A M' X (g.hom m) x := by
  letI : Module k X := Module.compHom X (algebraMap k A)
  let g₀ : M →ₗ[k] M' := ((ModuleCat.restrictScalars (algebraMap k Aᵐᵒᵖ)).map g).hom
  exact TensorProduct.Balanced.map_mk g₀ (LinearMap.id : X →ₗ[k] X)
    (fun a m => g.hom.map_smul (op a) m) (fun _ _ => rfl) m x

/-- The right coefficient map is natural in every left-module map. -/
def groundCoefficientTransformation (g : M ⟶ M') :
    (functor k A M : ModuleCat.{z} A ⥤ ModuleCat.{max w z} k) ⟶ functor k A M' where
  app := groundCoefficientComponent k A g
  naturality {X Y} f := by
    letI : Module k X := Module.compHom X (algebraMap k A)
    letI : Module k Y := Module.compHom Y (algebraMap k A)
    apply ModuleCat.hom_ext
    apply TensorProduct.Balanced.hom_ext
    intro m x
    change (groundCoefficientComponent k A g Y).hom
        ((ModuleCat.BalancedTensor.map k A M f).hom (TensorProduct.Balanced.mk k A M X m x)) =
      (ModuleCat.BalancedTensor.map k A M' f).hom
        ((groundCoefficientComponent k A g X).hom (TensorProduct.Balanced.mk k A M X m x))
    rw [ModuleCat.BalancedTensor.map_mk, groundCoefficientComponent_mk,
      groundCoefficientComponent_mk, ModuleCat.BalancedTensor.map_mk]

/-- Coefficient identities give identity natural transformations. -/
@[simp]
theorem groundCoefficientTransformation_id :
    groundCoefficientTransformation k A (𝟙 M) = 𝟙 (functor k A M) := by
  apply NatTrans.ext
  funext X
  letI : Module k X := Module.compHom X (algebraMap k A)
  apply ModuleCat.hom_ext
  apply TensorProduct.Balanced.hom_ext
  intro m x
  rw [groundCoefficientComponent_mk]
  rfl

/-- Coefficient composition gives composition in the same order. -/
@[simp]
theorem groundCoefficientTransformation_comp (g : M ⟶ M') (h : M' ⟶ M'') :
    groundCoefficientTransformation k A (g ≫ h) =
      groundCoefficientTransformation k A g ≫ groundCoefficientTransformation k A h := by
  apply NatTrans.ext
  funext X
  letI : Module k X := Module.compHom X (algebraMap k A)
  apply ModuleCat.hom_ext
  apply TensorProduct.Balanced.hom_ext
  intro m x
  change (groundCoefficientComponent k A (g ≫ h) X).hom
      (TensorProduct.Balanced.mk k A M X m x) =
    (groundCoefficientComponent k A h X).hom
      ((groundCoefficientComponent k A g X).hom (TensorProduct.Balanced.mk k A M X m x))
  rw [groundCoefficientComponent_mk, groundCoefficientComponent_mk, groundCoefficientComponent_mk]
  rfl

/-- Arbitrary-ground balanced tensor as a bifunctor, with independent
right-coefficient and left-module carrier universes. -/
def overGroundBifunctor :
    ModuleCat.{w} Aᵐᵒᵖ ⥤ ModuleCat.{z} A ⥤ ModuleCat.{max w z} k where
  obj M := functor k A M
  map g := groundCoefficientTransformation k A g
  map_id _ := groundCoefficientTransformation_id k A
  map_comp g h := groundCoefficientTransformation_comp k A g h

instance overGroundBifunctor_obj_additive (M : ModuleCat.{w} Aᵐᵒᵖ) :
    ((overGroundBifunctor k A).obj M).Additive :=
  ModuleCat.BalancedTensor.additive k A M

/-- The bifunctor preserves addition of right coefficient morphisms. -/
instance overGroundBifunctor_additive : (overGroundBifunctor k A).Additive where
  map_add {M M'} g h := by
    apply NatTrans.ext
    funext X
    letI : Module k X := Module.compHom X (algebraMap k A)
    apply ModuleCat.hom_ext
    apply TensorProduct.Balanced.hom_ext
    intro m x
    change (groundCoefficientComponent k A (g + h) X).hom
        (TensorProduct.Balanced.mk k A M X m x) =
      (groundCoefficientComponent k A g X).hom (TensorProduct.Balanced.mk k A M X m x) +
        (groundCoefficientComponent k A h X).hom (TensorProduct.Balanced.mk k A M X m x)
    rw [groundCoefficientComponent_mk, groundCoefficientComponent_mk,
      groundCoefficientComponent_mk]
    exact LinearMap.congr_fun ((TensorProduct.Balanced.mk k A M' X).map_add _ _) x

/-- Ground scalar multiplication of coefficient maps is preserved. -/
instance overGroundBifunctor_linear : (overGroundBifunctor k A).Linear k where
  map_smul {M M'} g r := by
    apply NatTrans.ext
    funext X
    letI : Module k X := Module.compHom X (algebraMap k A)
    apply ModuleCat.hom_ext
    apply TensorProduct.Balanced.hom_ext
    intro m x
    change (groundCoefficientComponent k A (r • g) X).hom
        (TensorProduct.Balanced.mk k A M X m x) =
      r • (groundCoefficientComponent k A g X).hom (TensorProduct.Balanced.mk k A M X m x)
    rw [groundCoefficientComponent_mk, groundCoefficientComponent_mk]
    exact LinearMap.congr_fun ((TensorProduct.Balanced.mk k A M' X).map_smul r (g.hom m)) x

end ModuleCat.BalancedTensor
