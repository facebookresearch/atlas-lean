/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedLocalizedPointRepresentation
import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedHomClassesFromAdjunctions

/-!
# Literal adjunction comparison at an original source

The supplied localized adjunction and right comparison compute the actual point
functor, including the literal original generator in the final Q/R coordinates.
A supplied unit isomorphism with the literal unit readback earns bijectivity;
an arbitrary lax projection is not assumed to have this property.
-/

set_option autoImplicit false

noncomputable section

universe uV vV uC vC

open CategoryTheory CategoryTheory.Functor MonoidalCategory Opposite HomotopicalAlgebra
open ChosenDerivedEnrichedComposition ChosenEnrichedHomLocalization
open EnrichedReplacementChoiceNaturality EnrichedHomClassesFromAdjunctions

namespace MathlibExtTest.EnrichedLocalizedPointRepresentation

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]
  [MonoidalCategory (weakEquivalences V).Localization] [(weakEquivalences V).Q.LaxMonoidal]

local notation "HC" => MorphismProperty.Localization (weakEquivalences C)
local notation "HV" => MorphismProperty.Localization (weakEquivalences V)
local notation "γC" => MorphismProperty.Q (weakEquivalences C)
local notation "γV" => MorphismProperty.Q (weakEquivalences V)

variable (d : PointsetData (V := V) (C := C))
  (q : CofibrantReplacementData (C := C)) (r : FibrantReplacementData (C := C))
  (X : C) {L : (weakEquivalences V).Localization ⥤ (weakEquivalences C).Localization}
  {R : (weakEquivalences C).Localization ⥤ (weakEquivalences V).Localization} (adj : L ⊣ R)
  (χ : R ≅ (derived q r (compatibility d)).obj (op ((weakEquivalences C).Q.obj X)))

local notation "h" => compatibility d

example (Y : HC) (f : (γC).obj X ⟶ Y) :
    let : EnrichedCategory HV HC := enrichment q r h
    localizedPointHomEquiv q r h ((γC).obj X) adj χ Y
        (ordinaryPointUnitAdjoint q r h ((γC).obj X) adj χ ≫ f) =
      ForgetEnrichment.homTo (C := HC) HV ((ordinaryPointFunctor q r h).map f) :=
  ordinaryPoint_representation q r h ((γC).obj X) adj χ f

example {Y : C} (f : X ⟶ Y) :
    localizedPointHomEquiv q r h ((γC).obj X) adj χ ((γC).obj Y)
        (ordinaryPointUnitAdjoint q r h ((γC).obj X) adj χ ≫ (γC).map f) ≫
      (valueIso q r h X Y).hom =
    Functor.LaxMonoidal.ε γV ≫ (γV).map (eHomEquiv V (q.q.app X ≫ f ≫ r.r.app Y)) := by
  let coord := valueIso q r h X Y
  let raw := Functor.LaxMonoidal.ε γV ≫ (γV).map (eHomEquiv V (q.q.app X ≫ f ≫ r.r.app Y))
  have normal : ordinaryPoint q r h ((γC).map f) = raw ≫ coord.inv :=
    (ordinaryPoint_on_map q r h f).trans (Category.assoc _ _ _).symm
  calc
    _ = (raw ≫ coord.inv) ≫ coord.hom := congrArg (· ≫ coord.hom)
      ((ordinaryPoint_representation q r h ((γC).obj X) adj χ ((γC).map f)).trans normal)
    _ = _ := (Category.assoc _ _ _).trans
      ((congrArg (raw ≫ ·) coord.inv_hom_id).trans (Category.comp_id _))

-- Only the literal unit comparison is given; bijectivity of the actual map is derived.
example (unitIso : L.obj (𝟙_ HV) ≅ (γC).obj X)
    (literal : localizedPointHomEquiv q r h ((γC).obj X) adj χ ((γC).obj X) unitIso.hom ≫
        (valueIso q r h X X).hom =
      Functor.LaxMonoidal.ε γV ≫ (γV).map (eHomEquiv V (q.q.app X ≫ r.r.app X))) :
    ∀ Y : HC, Function.Bijective (ordinaryPoint q r h (X := (γC).obj X) (Y := Y)) := by
  have same := (unitAdjoint_eq_iff_valueIso q r h X adj χ unitIso.hom).2 literal
  have unit_isIso : IsIso (ordinaryPointUnitAdjoint q r h ((γC).obj X) adj χ) := by
    rw [← same]
    infer_instance
  exact (ordinaryPoint_bijective_iff_unitAdjoint_isIso q r h ((γC).obj X) adj χ).2 unit_isIso

#print axioms EnrichedReplacementChoiceNaturality.ordinaryPoint_representation
#print axioms EnrichedReplacementChoiceNaturality.ordinaryPoint_bijective_iff_unitAdjoint_isIso
#print axioms EnrichedReplacementChoiceNaturality.unitAdjoint_eq_iff_valueIso

end MathlibExtTest.EnrichedLocalizedPointRepresentation
