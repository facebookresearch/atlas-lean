/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.HomologyCocommutative

/-!
# The natural coaugmentation of earned CE homology coalgebras

The canonical unit comparison and actual homology image of the CE
coaugmentation define the graded homology coaugmentation. The chain
splitting proves its counit composite is identity. Tensorator naturality
and lax unit coherence prove it is grouplike. Lie maps preserve this
constructed coaugmentation, giving a natural native comonoid morphism
from the constant unit coalgebra.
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

/-- The coaugmentation uses the actual canonical unit comparison and chain coaugmentation image. -/
def coaugmentation (X : Eligible R) : 𝟙_ Gr ⟶ ((functor R).obj X).X :=
  ε H ≫ H.map (nativeComplexCoaug R X.obj.carrier)

/-- The actual coaugmentation splits the constructed homology counit. -/
@[reassoc] theorem coaugmentation_counit (X : Eligible R) :
    coaugmentation R X ≫ ComonObj.counit (X := ((functor R).obj X).X) = 𝟙 (𝟙_ Gr) := by
  apply (cancel_mono (ε H)).mp
  change (ε H ≫ H.map (nativeComplexCoaug R X.obj.carrier)) ≫
      HomologyTransport.counit R X.obj.carrier (comparisonData R X) ≫ ε H = _
  rw [Category.assoc, Category.assoc, HomologyTransport.counit_unitMap,
    ← H.map_comp, nativeComplexCoaug_counit, H.map_id, Category.comp_id,
    Category.id_comp]

/-- The actual coaugmentation is grouplike through the earned canonical tensorator. -/
@[reassoc] theorem coaugmentation_comul (X : Eligible R) :
    coaugmentation R X ≫ ComonObj.comul (X := ((functor R).obj X).X) =
      (λ_ (𝟙_ Gr)).inv ≫ (coaugmentation R X ⊗ₘ coaugmentation R X) := by
  let C := (canonicalChainData R X.obj.carrier).complex
  let η := nativeComplexCoaug R X.obj.carrier
  letI : IsIso (μ H C C) := (comparisonData R X).square
  apply (cancel_mono (μ H C C)).mp
  change (ε H ≫ H.map η) ≫ HomologyTransport.comul R X.obj.carrier
      (comparisonData R X) ≫ μ H C C =
    (λ_ (𝟙_ Gr)).inv ≫ ((ε H ≫ H.map η) ⊗ₘ (ε H ≫ H.map η)) ≫ μ H C C
  calc
    _ = ε H ≫ H.map η ≫ H.map (nativeComplexComul R X.obj.carrier) := by
      rw [Category.assoc, Category.assoc, HomologyTransport.comul_tensorator]
    _ = ε H ≫ H.map ((λ_ (𝟙_ Ch)).inv ≫ (η ⊗ₘ η)) := by
      rw [← H.map_comp, nativeComplexCoaug_comul]
    _ = ε H ≫ H.map (λ_ (𝟙_ Ch)).inv ≫ H.map (η ⊗ₘ η) := by
      rw [H.map_comp]
    _ = (λ_ (𝟙_ Gr)).inv ≫ (ε H ⊗ₘ ε H) ≫ μ H (𝟙_ Ch) (𝟙_ Ch) ≫
        H.map (η ⊗ₘ η) := by
      rw [ε_tensorHom_comp_μ]
      rw [leftUnitor_inv_naturality_assoc]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = (λ_ (𝟙_ Gr)).inv ≫ (ε H ⊗ₘ ε H) ≫
        (H.map η ⊗ₘ H.map η) ≫ μ H C C := by rw [← μ_natural]
    _ = _ := by rw [tensorHom_comp_tensorHom]; simp only [Category.assoc]

/-- Native homology maps of Lie maps preserve the actual constructed coaugmentation. -/
@[reassoc] theorem coaugmentation_naturality {X Y : Eligible R} (f : X ⟶ Y) :
    coaugmentation R X ≫ ((functor R).map f).hom = coaugmentation R Y := by
  rw [coaugmentation, functor_map_hom, Category.assoc, ← H.map_comp,
    nativeComplexMap_coaug]
  rfl

/-- The constructed coaugmentation is a native comonoid morphism from the unit coalgebra. -/
def coaugmentationMap (X : Eligible R) : Comon.trivial Gr ⟶ (functor R).obj X :=
  Comon.Hom.mk' (coaugmentation R X) (coaugmentation_counit R X)
    (coaugmentation_comul R X)

/-- This native comonoid morphism has the actual canonical coaugmentation map. -/
@[simp] theorem coaugmentationMap_hom (X : Eligible R) :
    (coaugmentationMap R X).hom = coaugmentation R X := rfl

/-- The constructed coaugmentations form a natural transformation of native coalgebra functors. -/
def coaugmentationNat : (Functor.const (Eligible R)).obj (Comon.trivial Gr) ⟶ functor R where
  app X := coaugmentationMap R X
  naturality X Y f := by
    apply Comon.ext
    simpa only [Category.id_comp] using (coaugmentation_naturality R f).symm

/-- The natural transformation retains the original unit and homology comparison maps. -/
@[simp] theorem coaugmentationNat_app_hom (X : Eligible R) :
    ((coaugmentationNat R).app X).hom =
      ε H ≫ H.map (nativeComplexCoaug R X.obj.carrier) := rfl

end ChevalleyEilenberg.HomologyProjectiveFlat
