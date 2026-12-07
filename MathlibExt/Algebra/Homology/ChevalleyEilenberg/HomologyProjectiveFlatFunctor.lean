/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.HomologyCoalgebra
public import MathlibExt.Algebra.Homology.HomologyCoalgebra.ProjectiveFlatFunctor
public import MathlibExt.Algebra.Homology.GradedHomology.KoszulBraidedFunctor

/-!
# The CE homology coalgebra functor with earned coefficient comparisons

Models whose actual canonical CE terms are projective and whose native
homology modules are flat form a full subcategory. The flat-cycle
Künneth theorem earns the two tensor comparisons for each object.
Composing the canonical Lie-map coalgebra functor with the existing
projective-flat homology functor constructs their graded homology
coalgebras and the actual homology maps induced by Lie maps.

No tensor comparison certificate is an input to this functor. The
projectivity and flatness hypotheses remain explicit on the actual
canonical complexes.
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
local notation "Ch" => ChainComplex MC ℕ
local notation "Gr" => GradedObject ℕ MC
local notation "H" => HomologicalComplex.GradedHomology.homologyFunctor (V := MC)

local instance : HasFiniteBiproducts MC := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MC :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, v} (R := R)
local instance : H.LaxBraided := HomologicalComplex.GradedHomology.koszulLaxBraided
local instance : IsIso (ε H) := HomologicalComplex.GradedHomology.unitMap_isIso

/-- Eligibility records the coefficient hypotheses on the actual canonical CE complex. -/
def eligible : ObjectProperty (Model.{u, v} R) := fun X =>
  (∀ n : ℕ, Projective ((canonicalChainData R X.carrier).complex.X n)) ∧
    (∀ n : ℕ, Module.Flat R ((canonicalChainData R X.carrier).complex.homology n))

/-- The native full subcategory selected by these actual projective-flat hypotheses. -/
abbrev Eligible := (eligible R).FullSubcategory

/-- The source hypotheses earn the actual square and triple CE tensor comparisons. -/
def comparisonData (X : Eligible R) : HomologyTransport.Data R X.obj.carrier :=
  HomologicalComplex.HomologyCoalgebra.ProjectiveFlat.comparisonData R
    (canonicalChainData R X.obj.carrier).complex X.property.1 X.property.2

/-- The canonical CE coalgebra functor retains exactly the selected coefficient hypotheses. -/
def intoEligibleCoalgebra : Eligible R ⥤
    HomologicalComplex.HomologyCoalgebra.ProjectiveFlat.Eligible R :=
  (HomologicalComplex.HomologyCoalgebra.ProjectiveFlat.eligible R).lift
    ((eligible R).ι ⋙ CoalgebraTransport.coalgebraFunctor R) (fun X => X.property)

/-- The actual CE graded homology coalgebra functor with its tensor comparisons earned. -/
def functor : Eligible R ⥤ Comon Gr :=
  intoEligibleCoalgebra R ⋙
    HomologicalComplex.HomologyCoalgebra.ProjectiveFlat.homologyCoalgebraFunctor R

/-- The output has the original native graded homology carrier. -/
@[simp] theorem functor_obj_X (X : Eligible R) :
    ((functor R).obj X).X = H.obj (canonicalChainData R X.obj.carrier).complex := rfl

/-- The construction agrees with the existing CE homology coalgebra using the certificate it earns. -/
theorem functor_obj_eq (X : Eligible R) :
    (functor R).obj X = HomologyTransport.coalgebra R X.obj.carrier (comparisonData R X) := rfl

/-- The map is the actual native homology map of the canonical exterior Lie-map chain map. -/
@[simp] theorem functor_map_hom {X Y : Eligible R} (f : X ⟶ Y) :
    ((functor R).map f).hom = H.map (nativeComplexMap R X.obj.carrier f.hom.lieHom) := rfl

/-- The degree map retains the canonical homology-map interface. -/
@[simp] theorem functor_map_hom_degree {X Y : Eligible R} (f : X ⟶ Y) (n : ℕ) :
    ((functor R).map f).hom n =
      HomologicalComplex.homologyMap (nativeComplexMap R X.obj.carrier f.hom.lieHom) n := rfl

/-- The functor map agrees with the existing CE homology map at the earned certificates. -/
theorem functor_map_eq {X Y : Eligible R} (f : X ⟶ Y) :
    (functor R).map f =
      HomologyTransport.map R (comparisonData R X) (comparisonData R Y) f.hom.lieHom := rfl

/-- The actual induced homology maps preserve the constructed CE counits. -/
@[reassoc] theorem functor_map_counit {X Y : Eligible R} (f : X ⟶ Y) :
    ((functor R).map f).hom ≫ ComonObj.counit (X := ((functor R).obj Y).X) =
      ComonObj.counit (X := ((functor R).obj X).X) :=
  IsComonHom.hom_counit ((functor R).map f).hom

/-- The actual induced homology maps preserve the constructed CE coproducts. -/
@[reassoc] theorem functor_map_comul {X Y : Eligible R} (f : X ⟶ Y) :
    ((functor R).map f).hom ≫ ComonObj.comul (X := ((functor R).obj Y).X) =
      ComonObj.comul (X := ((functor R).obj X).X) ≫
        (((functor R).map f).hom ⊗ₘ ((functor R).map f).hom) :=
  IsComonHom.hom_comul ((functor R).map f).hom

/-- Identity Lie-model maps induce the actual identity homology coalgebra maps. -/
theorem functor_map_id (X : Eligible R) : (functor R).map (𝟙 X) = 𝟙 ((functor R).obj X) :=
  (functor R).map_id X

/-- Composing source Lie-model maps composes the actual CE homology maps. -/
theorem functor_map_comp {X Y Z : Eligible R} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (functor R).map (f ≫ g) = (functor R).map f ≫ (functor R).map g :=
  (functor R).map_comp f g

/-- Equality of the actual underlying Lie maps gives equality of the induced homology maps. -/
theorem functor_map_eq_of_lieHom_eq {X Y : Eligible R} (f g : X ⟶ Y)
    (h : f.hom.lieHom = g.hom.lieHom) : (functor R).map f = (functor R).map g := by
  apply Comon.ext
  simp only [functor_map_hom, h]

end ChevalleyEilenberg.HomologyProjectiveFlat
