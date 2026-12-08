/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.GradedHomology.KoszulBraidedFunctor
public import MathlibExt.Algebra.Homology.HomologyCoalgebra.ProjectiveFlatFunctor
public import MathlibExt.CategoryTheory.Monoidal.LocalBimonImage

/-!
# The graded homology bimonoid functor

Native chain bimonoids with projective terms and flat native homology
form a full subcategory. Flat-cycle Künneth earns the square and triple
comparisons for every object. Lax braided homology lifts the source
monoid, and these comparisons construct the comonoid in that native
monoid category. This proves all four bimonoid compatibility laws.

The output multiplication is the canonical tensorator followed by the
homology image of multiplication. Its coproduct and counit are the
previously constructed homology coalgebra maps. Source bimonoid maps
give the actual native homology maps, preserving all four operations.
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

/-- Eligibility retains projectivity of actual terms and flatness of actual native homology. -/
def eligible : ObjectProperty (Bimon Ch) := fun A =>
  (∀ n : ℕ, Projective (A.X.X.X n)) ∧
    (∀ n : ℕ, Module.Flat R (A.X.X.homology n))

/-- The native full subcategory of eligible chain bimonoids. -/
abbrev Eligible := (eligible R).FullSubcategory

/-- Actual coefficient hypotheses earn the local comparisons in the native bimonoid category. -/
def intoSupported : Eligible R ⥤ Bimon.LocalImage.Supported H :=
  (Bimon.LocalImage.Supports H : ObjectProperty (Bimon Ch)).lift (eligible R).ι (fun A => by
    let k := HomologyCoalgebra.ProjectiveFlat.comparisonData R A.obj.X.X
      A.property.1 A.property.2
    exact ⟨k.square, k.triple⟩)

/-- The constructed native graded homology bimonoid functor. -/
def homologyBialgebraFunctor : Eligible R ⥤ Bimon Gr :=
  intoSupported R ⋙ Bimon.LocalImage.functor H

/-- Its actual carrier is native graded homology, with no new homology object. -/
@[simp] theorem homologyBialgebraFunctor_obj_carrier (A : Eligible R) :
    ((homologyBialgebraFunctor R).obj A).X.X = H.obj A.obj.X.X := rfl

/-- Its actual map is the existing native homology map. -/
@[simp] theorem homologyBialgebraFunctor_map_base {A B : Eligible R} (f : A ⟶ B) :
    ((homologyBialgebraFunctor R).map f).hom.hom = H.map f.hom.hom.hom := rfl

/-- The multiplication uses the actually earned canonical tensorator. -/
theorem homologyBialgebraFunctor_obj_mul (A : Eligible R) :
    MonObj.mul (X := ((homologyBialgebraFunctor R).obj A).X.X) =
      GradedHomology.tensorator A.obj.X.X A.obj.X.X ≫
        H.map (MonObj.mul (X := A.obj.X.X)) := rfl

/-- The unit uses the original canonical homology unit map. -/
theorem homologyBialgebraFunctor_obj_one (A : Eligible R) :
    MonObj.one (X := ((homologyBialgebraFunctor R).obj A).X.X) =
      GradedHomology.unitMap (V := MC) ≫ H.map (MonObj.one (X := A.obj.X.X)) := rfl

/-- The coproduct agrees with the existing homology coalgebra construction. -/
theorem homologyBialgebraFunctor_obj_comul (A : Eligible R) :
    ComonObj.comul (X := ((homologyBialgebraFunctor R).obj A).X.X) =
      HomologyCoalgebra.Kunneth.comul A.obj.X.X
        (HomologyCoalgebra.ProjectiveFlat.comparisonData R A.obj.X.X
          A.property.1 A.property.2) := by
  let k := HomologyCoalgebra.ProjectiveFlat.comparisonData R A.obj.X.X
    A.property.1 A.property.2
  letI : IsIso (μ H A.obj.X.X A.obj.X.X) := k.square
  letI : IsIso (μ H A.obj.X.X (A.obj.X.X ⊗ A.obj.X.X)) := k.triple
  apply (cancel_mono (GradedHomology.tensorator A.obj.X.X A.obj.X.X)).mp
  exact (Bimon.LocalImage.object_comul_tensorator H A.obj).trans
    (HomologyCoalgebra.Kunneth.comul_tensorator A.obj.X.X k).symm

/-- The counit agrees with the existing homology coalgebra construction. -/
theorem homologyBialgebraFunctor_obj_counit (A : Eligible R) :
    ComonObj.counit (X := ((homologyBialgebraFunctor R).obj A).X.X) =
      HomologyCoalgebra.Kunneth.counit A.obj.X.X
        (HomologyCoalgebra.ProjectiveFlat.comparisonData R A.obj.X.X
          A.property.1 A.property.2) := by
  let k := HomologyCoalgebra.ProjectiveFlat.comparisonData R A.obj.X.X
    A.property.1 A.property.2
  letI : IsIso (μ H A.obj.X.X A.obj.X.X) := k.square
  letI : IsIso (μ H A.obj.X.X (A.obj.X.X ⊗ A.obj.X.X)) := k.triple
  apply (cancel_mono (GradedHomology.unitMap (V := MC))).mp
  exact (Bimon.LocalImage.object_counit_unitMap H A.obj).trans
    (HomologyCoalgebra.Kunneth.counit_unitMap A.obj.X.X
      (HomologyCoalgebra.ProjectiveFlat.comparisonData R A.obj.X.X
        A.property.1 A.property.2)).symm

/-- The actual unit and counit have composite identity. -/
theorem homologyBialgebraFunctor_one_counit (A : Eligible R) :
    MonObj.one (X := ((homologyBialgebraFunctor R).obj A).X.X) ≫
      ComonObj.counit (X := ((homologyBialgebraFunctor R).obj A).X.X) = 𝟙 (𝟙_ Gr) :=
  BimonObj.one_counit _

/-- The coproduct preserves the actual unit through the canonical unitors. -/
theorem homologyBialgebraFunctor_one_comul (A : Eligible R) :
    MonObj.one (X := ((homologyBialgebraFunctor R).obj A).X.X) ≫
        ComonObj.comul (X := ((homologyBialgebraFunctor R).obj A).X.X) =
      (λ_ (𝟙_ Gr)).inv ≫
        (MonObj.one (X := ((homologyBialgebraFunctor R).obj A).X.X) ⊗ₘ
          MonObj.one (X := ((homologyBialgebraFunctor R).obj A).X.X)) := Bimon.one_comul _

/-- The actual counit preserves multiplication. -/
theorem homologyBialgebraFunctor_mul_counit (A : Eligible R) :
    MonObj.mul (X := ((homologyBialgebraFunctor R).obj A).X.X) ≫
        ComonObj.counit (X := ((homologyBialgebraFunctor R).obj A).X.X) =
      (ComonObj.counit (X := ((homologyBialgebraFunctor R).obj A).X.X) ⊗ₘ
        ComonObj.counit (X := ((homologyBialgebraFunctor R).obj A).X.X)) ≫
          (λ_ (𝟙_ Gr)).hom := Bimon.mul_counit _

/-- The native Koszul tensor interchange proves multiplication-coproduct compatibility. -/
theorem homologyBialgebraFunctor_mul_comul (A : Eligible R) :
    let X := ((homologyBialgebraFunctor R).obj A).X.X
    MonObj.mul (X := X) ≫ ComonObj.comul (X := X) =
      (ComonObj.comul (X := X) ⊗ₘ ComonObj.comul (X := X)) ≫ tensorμ X X X X ≫
        (MonObj.mul (X := X) ⊗ₘ MonObj.mul (X := X)) := BimonObj.mul_comul _

/-- The actual homology map preserves units. -/
theorem homologyBialgebraFunctor_map_one {A B : Eligible R} (f : A ⟶ B) :
    MonObj.one (X := ((homologyBialgebraFunctor R).obj A).X.X) ≫ H.map f.hom.hom.hom =
      MonObj.one (X := ((homologyBialgebraFunctor R).obj B).X.X) :=
  IsMonHom.one_hom (((homologyBialgebraFunctor R).map f).hom.hom)

/-- The actual homology map preserves multiplication. -/
theorem homologyBialgebraFunctor_map_mul {A B : Eligible R} (f : A ⟶ B) :
    MonObj.mul (X := ((homologyBialgebraFunctor R).obj A).X.X) ≫ H.map f.hom.hom.hom =
      (H.map f.hom.hom.hom ⊗ₘ H.map f.hom.hom.hom) ≫
        MonObj.mul (X := ((homologyBialgebraFunctor R).obj B).X.X) :=
  IsMonHom.mul_hom (((homologyBialgebraFunctor R).map f).hom.hom)

/-- The actual homology map preserves counits. -/
theorem homologyBialgebraFunctor_map_counit {A B : Eligible R} (f : A ⟶ B) :
    H.map f.hom.hom.hom ≫ ComonObj.counit (X := ((homologyBialgebraFunctor R).obj B).X.X) =
      ComonObj.counit (X := ((homologyBialgebraFunctor R).obj A).X.X) :=
  IsComonHom.hom_counit (((homologyBialgebraFunctor R).map f).hom.hom)

/-- The actual homology map preserves coproducts. -/
theorem homologyBialgebraFunctor_map_comul {A B : Eligible R} (f : A ⟶ B) :
    H.map f.hom.hom.hom ≫ ComonObj.comul (X := ((homologyBialgebraFunctor R).obj B).X.X) =
      ComonObj.comul (X := ((homologyBialgebraFunctor R).obj A).X.X) ≫
        (H.map f.hom.hom.hom ⊗ₘ H.map f.hom.hom.hom) :=
  IsComonHom.hom_comul (((homologyBialgebraFunctor R).map f).hom.hom)

end HomologicalComplex.HomologyBialgebra.ProjectiveFlat
