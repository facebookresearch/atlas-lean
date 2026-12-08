/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyBialgebra.ProjectiveFlatHopf
public import MathlibExt.Algebra.Homology.GradedHomology.ZeroDifferential

/-!
# Computing earned homology Hopf operations in zero-differential coordinates

The native homology-to-degree isomorphism computes the actual earned
homology Hopf multiplication, coproduct and antipode. The unit and
counit computations retain the canonical unit comparison. These are
consequences of the existing zero-differential naturality and canonical
cycle tensorator comparison, applied to the constructed Hopf functor.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal
open scoped ModuleCat.UniverseTensor
open scoped CategoryTheory.GradedObject.Koszul HomologicalComplex.Koszul

universe u v

namespace HomologicalComplex.HomologyBialgebra.ProjectiveFlat

variable (R : Type u) [CommRing R]
local notation "MC" => ModuleCat.{max u v} R
local notation "Ch" => ChainComplex MC ℕ
local notation "H" => GradedHomology.homologyFunctor (V := MC)
local notation "U" => forget MC (ComplexShape.down ℕ)

local instance : HasFiniteBiproducts MC := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MC :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, v} (R := R)
local instance : H.LaxBraided := GradedHomology.koszulLaxBraided
local instance : IsIso (ε H) := GradedHomology.unitMap_isIso

/-- The actual native comparison is natural on structural zero-differential complexes. -/
@[reassoc] theorem gradedIso_naturality {K L : Ch}
    (hK : ZeroDifferential K) (hL : ZeroDifferential L) (f : K ⟶ L) :
    H.map f ≫ (ZeroDifferential.gradedIso hL).hom =
      (ZeroDifferential.gradedIso hK).hom ≫ U.map f := by
  funext n
  exact zeroDifferentialHomologyIso_naturality f n hK hL

variable (A : HopfEligible R) (hA : ZeroDifferential A.obj.X)

/-- The actual homology multiplication is computed by the native source degree multiplication. -/
theorem homologyHopfFunctor_mul_degrees :
    MonObj.mul (X := ((homologyHopfFunctor R).obj A).X) ≫
        (ZeroDifferential.gradedIso hA).hom =
      ((ZeroDifferential.gradedIso hA).hom ⊗ₘ (ZeroDifferential.gradedIso hA).hom) ≫
        U.map (MonObj.mul (X := A.obj.X)) := by
  rw [homologyHopfFunctor_obj_mul, Category.assoc,
    gradedIso_naturality R (ZeroDifferential.tensor hA hA) hA,
    ← Category.assoc, ZeroDifferential.tensorator_comparison]
  change _ ≫ 𝟙 (A.obj.X.X ⊗ A.obj.X.X) ≫ _ = _
  rw [Category.id_comp]

/-- The actual homology coproduct is computed by the native source degree coproduct. -/
theorem homologyHopfFunctor_comul_degrees :
    ComonObj.comul (X := ((homologyHopfFunctor R).obj A).X) ≫
        ((ZeroDifferential.gradedIso hA).hom ⊗ₘ (ZeroDifferential.gradedIso hA).hom) =
      (ZeroDifferential.gradedIso hA).hom ≫ U.map (ComonObj.comul (X := A.obj.X)) := by
  have ht : GradedHomology.tensorator A.obj.X A.obj.X ≫
      (ZeroDifferential.gradedIso (ZeroDifferential.tensor hA hA)).hom =
        ((ZeroDifferential.gradedIso hA).hom ⊗ₘ (ZeroDifferential.gradedIso hA).hom) := by
    simpa only [Category.comp_id] using ZeroDifferential.tensorator_comparison hA hA
  rw [← ht, ← Category.assoc,
    Hopf.LocalImage.functor_obj_comul_tensorator H ((hopfIntoSupported R).obj A),
    gradedIso_naturality R hA (ZeroDifferential.tensor hA hA)]

/-- The actual homology antipode retains the source antipode in native degree coordinates. -/
theorem homologyHopfFunctor_antipode_degrees :
    HopfObj.antipode (X := ((homologyHopfFunctor R).obj A).X) ≫
        (ZeroDifferential.gradedIso hA).hom =
      (ZeroDifferential.gradedIso hA).hom ≫ U.map (HopfObj.antipode (X := A.obj.X)) := by
  rw [homologyHopfFunctor_obj_antipode]
  exact gradedIso_naturality R hA hA _

/-- Unit computation retains the original canonical homology unit comparison. -/
theorem homologyHopfFunctor_one_degrees :
    MonObj.one (X := ((homologyHopfFunctor R).obj A).X) ≫
        (ZeroDifferential.gradedIso hA).hom =
      GradedHomology.unitMap (V := MC) ≫
        (ZeroDifferential.gradedIso (ZeroDifferential.unit (V := MC))).hom ≫
          U.map (MonObj.one (X := A.obj.X)) := by
  rw [homologyHopfFunctor_obj_one, Category.assoc,
    gradedIso_naturality R (ZeroDifferential.unit (V := MC)) hA]

/-- Counit computation retains that same canonical unit comparison. -/
theorem homologyHopfFunctor_counit_degrees :
    ComonObj.counit (X := ((homologyHopfFunctor R).obj A).X) ≫
        GradedHomology.unitMap (V := MC) ≫
          (ZeroDifferential.gradedIso (ZeroDifferential.unit (V := MC))).hom =
      (ZeroDifferential.gradedIso hA).hom ≫ U.map (ComonObj.counit (X := A.obj.X)) := by
  rw [Hopf.LocalImage.functor_obj_counit_unitMap_assoc H ((hopfIntoSupported R).obj A),
    gradedIso_naturality R hA (ZeroDifferential.unit (V := MC))]

end HomologicalComplex.HomologyBialgebra.ProjectiveFlat
