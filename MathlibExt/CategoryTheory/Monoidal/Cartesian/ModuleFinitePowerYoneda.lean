/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the LICENSE file in the root directory
of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePower
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleYoneda

/-!
# Module-valued Yoneda on finite internal module powers

The Yoneda presheaf of the iterated power has literal coordinate tuples at every stage.
The comparison is an isomorphism of presheaves of modules over the ring-valued Yoneda
presheaf. The inverse uses the original ambient lift, also for the specified empty power.
-/

public noncomputable section

open CategoryTheory Limits Opposite
open scoped AddMonObj ModuleObj RingObj

namespace CategoryTheory.ModuleObjCat.FinitePower

universe u v

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [RingObj R] (M Z : ModuleObjCat R) (hZ : IsTerminal Z.X) (n : ℕ)

/-- Literal coordinate tuples of generalized vectors, with restriction along a stage arrow
acting on each coordinate by the native Yoneda restriction. -/
@[expose] def coordinatePresheaf : PresheafOfModules.{v} (yonedaRingObj R) where
  obj X := ModuleCat.of ((yonedaRingObj R).obj X) (Fin n → (X.unop ⟶ M.X))
  map {_X Y} f := ModuleCat.ofHom
      (Y := (ModuleCat.restrictScalars ((yonedaRingObj R).map f).hom).obj
        (ModuleCat.of ((yonedaRingObj R).obj Y) (Fin n → (Y.unop ⟶ M.X))))
    { toFun := fun x i ↦ (ModuleObj.yonedaModule R M).map f (x i)
      map_add' x y := funext fun i ↦ ((ModuleObj.yonedaModule R M).map f).hom.map_add (x i) (y i)
      map_smul' r x := funext fun i ↦ ((ModuleObj.yonedaModule R M).map f).hom.map_smul r (x i) }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext (fun x ↦ funext fun i ↦ Category.id_comp (x i)))
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext (fun x ↦ funext fun i ↦
    Category.assoc _ _ (x i)))

private def stageEquiv (X : Cᵒᵖ) :
    (X.unop ⟶ (power M Z n).X) ≃ₗ[((yonedaRingObj R).obj X)] (Fin n → (X.unop ⟶ M.X)) where
  toFun x i := x ≫ (projection M Z n i).hom
  invFun := carrierLift M Z hZ n
  left_inv x := by
    apply (carrierIsLimit M Z hZ n).hom_ext
    rintro ⟨i⟩
    exact carrierLift_projection M Z hZ n (fun j ↦ x ≫ (projection M Z n j).hom) i
  right_inv x := funext (carrierLift_projection M Z hZ n x)
  map_add' x y := funext fun i ↦ AddMonObj.add_comp x y (projection M Z n i).hom
  map_smul' r x := funext fun i ↦ IsModHom.map_smul (projection M Z n i).hom r x

/-- The Yoneda presheaf of the power is isomorphic to the literal coordinate modules over the
varying stage rings. The components are the original projections and ambient lift. -/
def yonedaCoordinateIso : ModuleObj.yonedaModule R (power M Z n) ≅ coordinatePresheaf M n :=
  PresheafOfModules.isoMk (fun X ↦ LinearEquiv.toModuleIso (stageEquiv M Z hZ n X))
    (fun {_ _} _ ↦ ModuleCat.hom_ext (LinearMap.ext (fun _ ↦ funext fun _ ↦
      Category.assoc _ _ _)))

/-- The comparison takes the original coordinate of the whole generalized vector. -/
@[simp] theorem yonedaCoordinateIso_hom_app (X : Cᵒᵖ) (x : X.unop ⟶ (power M Z n).X)
    (i : Fin n) : (yonedaCoordinateIso M Z hZ n).hom.app X x i =
      x ≫ (projection M Z n i).hom := by
  rfl

/-- The inverse comparison reconstructs the generalized vector by the original ambient lift. -/
@[simp] theorem yonedaCoordinateIso_inv_app (X : Cᵒᵖ) (x : Fin n → (X.unop ⟶ M.X)) :
    ((yonedaCoordinateIso M Z hZ n).inv.app X x : X.unop ⟶ (power M Z n).X) =
      carrierLift M Z hZ n x := by
  rfl

end CategoryTheory.ModuleObjCat.FinitePower
