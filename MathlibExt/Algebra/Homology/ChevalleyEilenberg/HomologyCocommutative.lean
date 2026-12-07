/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.HomologyProjectiveFlatFunctor
public import Mathlib.CategoryTheory.Monoidal.CommComon_

/-!
# Koszul cocommutativity of earned CE homology coalgebras

The canonical CE chain coproduct is cocommutative for the signed chain
interchange. The canonical homology tensorator respects that interchange.
Its earned square invertibility therefore proves cocommutativity of the
actual graded homology coproduct. The Lie-map functor consequently lifts
to the native category of commutative comonoids.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal
open scoped ModuleCat.UniverseTensor
open scoped CategoryTheory.GradedObject.Koszul HomologicalComplex.Koszul

universe u v

namespace ChevalleyEilenberg.HomologyProjectiveFlat

variable (R : Type u) [CommRing R]
local notation "MC" => ModuleCat.{max u v} R
local notation "Gr" => GradedObject ℕ MC
local notation "H" => HomologicalComplex.GradedHomology.homologyFunctor (V := MC)

local instance : HasFiniteBiproducts MC := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MC :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, v} (R := R)
local instance : H.LaxBraided := HomologicalComplex.GradedHomology.koszulLaxBraided

/-- The earned CE homology coproduct is cocommutative for the actual Koszul braiding. -/
theorem homology_comul_comm (X : Eligible R) :
    ComonObj.comul (X := ((functor R).obj X).X) ≫
        (β_ ((functor R).obj X).X ((functor R).obj X).X).hom =
      ComonObj.comul (X := ((functor R).obj X).X) := by
  let C := (canonicalChainData R X.obj.carrier).complex
  let k := comparisonData R X
  letI : IsIso (μ H C C) := k.square
  apply (cancel_mono (μ H C C)).mp
  change HomologyTransport.comul R X.obj.carrier k ≫
      (β_ (H.obj C) (H.obj C)).hom ≫ μ H C C =
    HomologyTransport.comul R X.obj.carrier k ≫ μ H C C
  rw [← Functor.LaxBraided.braided, ← Category.assoc,
    HomologyTransport.comul_tensorator, ← H.map_comp]
  change H.map (nativeComplexComul R X.obj.carrier ≫
      (HomologicalComplex.koszulTensorBraidingIso C C).hom) =
    H.map (nativeComplexComul R X.obj.carrier)
  rw [nativeComplexComul_cocommutative]

/-- Native commutative-comonoid structure on the actually constructed CE homology object. -/
instance functor_obj_isCommComonObj (X : Eligible R) :
    IsCommComonObj ((functor R).obj X).X where
  comul_comm := homology_comul_comm R X

/-- The actual CE homology Lie-map functor lands in native commutative comonoids. -/
def commutativeFunctor : Eligible R ⥤ CommComon Gr where
  obj X := CommComon.mk ((functor R).obj X).X
  map f := InducedCategory.homMk ((functor R).map f)
  map_id X := by
    apply InducedCategory.hom_ext
    exact (functor R).map_id X
  map_comp f g := by
    apply InducedCategory.hom_ext
    exact (functor R).map_comp f g

/-- Forgetting the commutativity property retains the existing homology coalgebra. -/
@[simp] theorem commutativeFunctor_obj_toComon (X : Eligible R) :
    ((commutativeFunctor R).obj X).toComon = (functor R).obj X := rfl

/-- Its actual map remains the native homology map of the source Lie map. -/
@[simp] theorem commutativeFunctor_map_base {X Y : Eligible R} (f : X ⟶ Y) :
    ((commutativeFunctor R).map f).hom.hom =
      H.map (nativeComplexMap R X.obj.carrier f.hom.lieHom) := rfl

end ChevalleyEilenberg.HomologyProjectiveFlat
