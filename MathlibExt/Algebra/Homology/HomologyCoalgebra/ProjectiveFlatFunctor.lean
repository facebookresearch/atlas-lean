/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyCoalgebra.ProjectiveFlatCertificates
public import MathlibExt.CategoryTheory.Monoidal.ComonObjKunnethCoderivation
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The graded homology coalgebra functor on projective-flat complexes

Chain coalgebras with projective actual terms and flat native homology
form a native full subcategory. Their earned Künneth certificates place
them in the supported category of the canonical homology functor. The
constructed homology coalgebra functor therefore uses the actual native
homology maps and satisfies the counit and coproduct laws.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal
open scoped ModuleCat.UniverseTensor

universe u v

namespace HomologicalComplex.HomologyCoalgebra.ProjectiveFlat

variable (R : Type u) [CommRing R]
local notation "MC" => ModuleCat.{max u v} R
local notation "Ch" => ChainComplex MC ℕ
local notation "Gr" => GradedObject ℕ MC
local notation "H" => GradedHomology.homologyFunctor (V := MC)

local instance : HasFiniteBiproducts MC := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MC :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, v} (R := R)
local instance : H.LaxMonoidal := GradedHomology.laxMonoidal
local instance : IsIso (ε H) := by
  change IsIso (GradedHomology.unitMap (V := MC))
  infer_instance

/-- The actual coefficient hypotheses on a native source chain coalgebra. -/
def eligible : ObjectProperty (Comon Ch) := fun X =>
  (∀ n : ℕ, Projective (X.X.X n)) ∧ (∀ n : ℕ, Module.Flat R (X.X.homology n))

/-- The native full subcategory selected only by projective terms and flat homology. -/
abbrev Eligible := (eligible R).FullSubcategory

/-- The source hypotheses earn membership in the canonical supported-coalgebra category. -/
def intoSupported : Eligible R ⥤ ComonObj.LaxImage.Supported H :=
  (ComonObj.LaxImage.Supports H : ObjectProperty (Comon Ch)).lift (eligible R).ι (fun X => by
    let k := comparisonData R X.obj.X X.property.1 X.property.2
    exact ⟨k.square, k.triple⟩)

/-- The actual graded homology coalgebra functor, with its output laws constructed. -/
def homologyCoalgebraFunctor : Eligible R ⥤ Comon Gr :=
  intoSupported R ⋙ ComonObj.LaxImage.coalgebraFunctor H

/-- Its actual carrier is the native graded homology object. -/
@[simp] theorem homologyCoalgebraFunctor_obj_X (X : Eligible R) :
    ((homologyCoalgebraFunctor R).obj X).X = H.obj X.obj.X := rfl

/-- Its actual underlying map is the native homology map of the source coalgebra map. -/
@[simp] theorem homologyCoalgebraFunctor_map_hom {X Y : Eligible R} (f : X ⟶ Y) :
    ((homologyCoalgebraFunctor R).map f).hom = H.map f.hom.hom := rfl

/-- The actual induced homology map preserves the constructed counits. -/
theorem homologyCoalgebraFunctor_map_counit {X Y : Eligible R} (f : X ⟶ Y) :
    ((homologyCoalgebraFunctor R).map f).hom ≫
        ComonObj.counit (X := ((homologyCoalgebraFunctor R).obj Y).X) =
      ComonObj.counit (X := ((homologyCoalgebraFunctor R).obj X).X) :=
  IsComonHom.hom_counit _

/-- The actual induced homology map preserves the constructed coproducts. -/
theorem homologyCoalgebraFunctor_map_comul {X Y : Eligible R} (f : X ⟶ Y) :
    ((homologyCoalgebraFunctor R).map f).hom ≫
        ComonObj.comul (X := ((homologyCoalgebraFunctor R).obj Y).X) =
      ComonObj.comul (X := ((homologyCoalgebraFunctor R).obj X).X) ≫
        (((homologyCoalgebraFunctor R).map f).hom ⊗ₘ ((homologyCoalgebraFunctor R).map f).hom) :=
  IsComonHom.hom_comul _

/-- The earned comparison transports a source signed coderivation to the actual homology coproduct. -/
theorem signedCoderivation_comul (K : Ch) [ComonObj K]
    (hP : ∀ n : ℕ, Projective (K.X n))
    (hH : ∀ n : ℕ, Module.Flat R (K.homology n))
    (γ d : K ⟶ K)
    (hd : d ≫ ComonObj.comul (X := K) =
      ComonObj.comul (X := K) ≫ SignedCoderivation.tensorEnd γ d) :
    H.map d ≫ Kunneth.comul K (comparisonData R K hP hH) =
      Kunneth.comul K (comparisonData R K hP hH) ≫
        SignedCoderivation.tensorEnd (H.map γ) (H.map d) := by
  let k := comparisonData R K hP hH
  letI : IsIso (μ H K K) := k.square
  exact ComonObj.LaxImage.boundary_comul H K γ d hd

end HomologicalComplex.HomologyCoalgebra.ProjectiveFlat
