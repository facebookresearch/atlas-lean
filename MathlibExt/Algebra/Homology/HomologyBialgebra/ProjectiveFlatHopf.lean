/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyBialgebra.ProjectiveFlatFunctor
public import MathlibExt.CategoryTheory.Monoidal.LocalHopfFunctor

/-!
# The graded homology Hopf functor with earned Künneth comparisons

Projective actual terms and flat native homology earn the canonical
tensor comparisons for a chain Hopf object. Its native graded homology
bimonoid receives the actual homology image of the chain antipode.
Both convolution inverse laws follow from the chain laws and the earned
comparisons. The resulting functor preserves the actual antipodes.

The coefficient hypotheses contain no selected tensorator, inverse,
output bimonoid or output antipode law.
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
local notation "Gr" => GradedObject ℕ MC
local notation "H" => GradedHomology.homologyFunctor (V := MC)

local instance : HasFiniteBiproducts MC := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MC :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, v} (R := R)
local instance : H.LaxBraided := GradedHomology.koszulLaxBraided
local instance : IsIso (ε H) := GradedHomology.unitMap_isIso

/-- Eligibility for chain Hopf objects retains only the actual coefficient hypotheses. -/
def hopfEligible : ObjectProperty (Hopf Ch) := fun A =>
  (∀ n : ℕ, Projective (A.X.X n)) ∧ (∀ n : ℕ, Module.Flat R (A.X.homology n))

/-- The native full subcategory of eligible chain Hopf objects. -/
abbrev HopfEligible := (hopfEligible R).FullSubcategory

/-- The coefficient hypotheses earn the actual comparisons for the native Hopf image. -/
def hopfIntoSupported : HopfEligible R ⥤ Hopf.LocalImage.Supported H :=
  (Hopf.LocalImage.Supports H : ObjectProperty (Hopf Ch)).lift (hopfEligible R).ι (fun A => by
    let k := HomologyCoalgebra.ProjectiveFlat.comparisonData R A.obj.X
      A.property.1 A.property.2
    exact ⟨k.square, k.triple⟩)

/-- The actual native graded homology Hopf functor. -/
def homologyHopfFunctor : HopfEligible R ⥤ Hopf Gr :=
  hopfIntoSupported R ⋙ Hopf.LocalImage.functor H

/-- The output carrier remains native graded homology. -/
@[simp] theorem homologyHopfFunctor_obj_X (A : HopfEligible R) :
    ((homologyHopfFunctor R).obj A).X = H.obj A.obj.X := rfl

/-- The output map remains the actual native homology map. -/
@[simp] theorem homologyHopfFunctor_map_base {A B : HopfEligible R} (f : A ⟶ B) :
    ((homologyHopfFunctor R).map f).hom.hom.hom = H.map f.hom.hom.hom.hom := rfl

/-- The actual homology antipode is the native homology image of the chain antipode. -/
@[simp] theorem homologyHopfFunctor_obj_antipode (A : HopfEligible R) :
    HopfObj.antipode (X := ((homologyHopfFunctor R).obj A).X) =
      H.map (HopfObj.antipode (X := A.obj.X)) := rfl

/-- Multiplication is the canonical comparison followed by the source multiplication image. -/
theorem homologyHopfFunctor_obj_mul (A : HopfEligible R) :
    MonObj.mul (X := ((homologyHopfFunctor R).obj A).X) =
      GradedHomology.tensorator A.obj.X A.obj.X ≫ H.map (MonObj.mul (X := A.obj.X)) := rfl

/-- The unit is the canonical unit comparison followed by the source unit image. -/
theorem homologyHopfFunctor_obj_one (A : HopfEligible R) :
    MonObj.one (X := ((homologyHopfFunctor R).obj A).X) =
      GradedHomology.unitMap (V := MC) ≫ H.map (MonObj.one (X := A.obj.X)) := rfl

/-- The actual homology antipode satisfies the native left convolution inverse law. -/
theorem homologyHopfFunctor_antipode_left (A : HopfEligible R) :
    let X := ((homologyHopfFunctor R).obj A).X
    ComonObj.comul (X := X) ≫ HopfObj.antipode (X := X) ▷ X ≫ MonObj.mul (X := X) =
      ComonObj.counit (X := X) ≫ MonObj.one (X := X) := HopfObj.antipode_left _

/-- The same earned comparisons prove the native right convolution inverse law. -/
theorem homologyHopfFunctor_antipode_right (A : HopfEligible R) :
    let X := ((homologyHopfFunctor R).obj A).X
    ComonObj.comul (X := X) ≫ X ◁ HopfObj.antipode (X := X) ≫ MonObj.mul (X := X) =
      ComonObj.counit (X := X) ≫ MonObj.one (X := X) := HopfObj.antipode_right _

/-- The actual homology antipode fixes the unit. -/
theorem homologyHopfFunctor_one_antipode (A : HopfEligible R) :
    MonObj.one (X := ((homologyHopfFunctor R).obj A).X) ≫
        HopfObj.antipode (X := ((homologyHopfFunctor R).obj A).X) =
      MonObj.one (X := ((homologyHopfFunctor R).obj A).X) := HopfObj.one_antipode _

/-- The actual homology antipode fixes the counit. -/
theorem homologyHopfFunctor_antipode_counit (A : HopfEligible R) :
    HopfObj.antipode (X := ((homologyHopfFunctor R).obj A).X) ≫
        ComonObj.counit (X := ((homologyHopfFunctor R).obj A).X) =
      ComonObj.counit (X := ((homologyHopfFunctor R).obj A).X) := HopfObj.antipode_counit _

/-- Multiplication reverses under the homology antipode with the canonical Koszul braiding. -/
theorem homologyHopfFunctor_mul_antipode (A : HopfEligible R) :
    let X := ((homologyHopfFunctor R).obj A).X
    MonObj.mul (X := X) ≫ HopfObj.antipode (X := X) =
      (HopfObj.antipode (X := X) ⊗ₘ HopfObj.antipode (X := X)) ≫
        (β_ X X).hom ≫ MonObj.mul (X := X) := HopfObj.mul_antipode _

/-- The actual antipode also reverses the homology coproduct with that same braiding. -/
theorem homologyHopfFunctor_antipode_comul (A : HopfEligible R) :
    let X := ((homologyHopfFunctor R).obj A).X
    HopfObj.antipode (X := X) ≫ ComonObj.comul (X := X) =
      ComonObj.comul (X := X) ≫ (β_ X X).hom ≫
        (HopfObj.antipode (X := X) ⊗ₘ HopfObj.antipode (X := X)) := HopfObj.antipode_comul _

/-- Native homology maps of chain Hopf maps commute with the actual received antipodes. -/
@[reassoc]
theorem homologyHopfFunctor_map_antipode {A B : HopfEligible R} (f : A ⟶ B) :
    H.map f.hom.hom.hom.hom ≫ HopfObj.antipode (X := ((homologyHopfFunctor R).obj B).X) =
      HopfObj.antipode (X := ((homologyHopfFunctor R).obj A).X) ≫ H.map f.hom.hom.hom.hom :=
  Hopf.LocalImage.map_antipode H ((hopfIntoSupported R).map f)

end HomologicalComplex.HomologyBialgebra.ProjectiveFlat
