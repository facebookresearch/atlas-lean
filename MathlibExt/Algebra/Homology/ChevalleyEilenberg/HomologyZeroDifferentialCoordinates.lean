/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.HomologyCoproductComponents
public import MathlibExt.Algebra.Homology.GradedHomology.ZeroDifferential

/-!
# Native coordinates for zero-differential CE homology operations

The existing native homology-to-degree isomorphism computes the actual
CE homology Lie-map action and coproduct whenever the canonical CE
complex has structural zero differentials. Tensorator naturality and
the existing zero-differential tensor comparison identify the earned
homology coproduct with the canonical exterior degree coproduct.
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
local notation "H" => HomologicalComplex.GradedHomology.homologyFunctor (V := MC)
local notation "U" => HomologicalComplex.forget MC (ComplexShape.down ℕ)

local instance : HasFiniteBiproducts MC := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MC :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, v} (R := R)
local instance : H.LaxBraided := HomologicalComplex.GradedHomology.koszulLaxBraided

/-- The actual CE homology-to-degree comparison, with no new choice of homology coordinates. -/
abbrev degreeComparison (X : Eligible R)
    (hX : HomologicalComplex.ZeroDifferential (canonicalChainData R X.obj.carrier).complex) :=
  HomologicalComplex.ZeroDifferential.gradedIso hX

/-- Native Lie-map homology maps commute with the actual zero-differential degree comparisons. -/
@[reassoc] theorem degreeComparison_naturality {X Y : Eligible R} (f : X ⟶ Y)
    (hX : HomologicalComplex.ZeroDifferential (canonicalChainData R X.obj.carrier).complex)
    (hY : HomologicalComplex.ZeroDifferential (canonicalChainData R Y.obj.carrier).complex) :
    ((functor R).map f).hom ≫ (degreeComparison R Y hY).hom =
      (degreeComparison R X hX).hom ≫ U.map (nativeComplexMap R X.obj.carrier f.hom.lieHom) := by
  funext n
  exact HomologicalComplex.zeroDifferentialHomologyIso_naturality
    (nativeComplexMap R X.obj.carrier f.hom.lieHom) n hX hY

/-- The actual earned homology coproduct is computed by the canonical native exterior coproduct. -/
theorem comul_degreeComparison (X : Eligible R)
    (hX : HomologicalComplex.ZeroDifferential (canonicalChainData R X.obj.carrier).complex) :
    ComonObj.comul (X := ((functor R).obj X).X) ≫
        ((degreeComparison R X hX).hom ⊗ₘ (degreeComparison R X hX).hom) =
      (degreeComparison R X hX).hom ≫ U.map (nativeComplexComul R X.obj.carrier) := by
  let C := (canonicalChainData R X.obj.carrier).complex
  have ht : HomologicalComplex.GradedHomology.tensorator C C ≫
      (HomologicalComplex.ZeroDifferential.gradedIso
        (HomologicalComplex.ZeroDifferential.tensor hX hX)).hom =
      ((degreeComparison R X hX).hom ⊗ₘ (degreeComparison R X hX).hom) := by
    simpa only [Category.comp_id] using
      HomologicalComplex.ZeroDifferential.tensorator_comparison hX hX
  rw [← ht, ← Category.assoc]
  change HomologyTransport.comul R X.obj.carrier (comparisonData R X) ≫
      HomologicalComplex.GradedHomology.tensorator C C ≫ _ = _
  rw [HomologyTransport.comul_tensorator]
  funext n
  exact HomologicalComplex.zeroDifferentialHomologyIso_naturality
    (nativeComplexComul R X.obj.carrier) n hX
    (HomologicalComplex.ZeroDifferential.tensor hX hX)

end ChevalleyEilenberg.HomologyProjectiveFlat
