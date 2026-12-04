/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedDerivedPointFunctor
import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedHomClassesFromAdjunctions

/-!
# The ordinary point functor on actual representatives

The clients read the chosen unit in raw Q/R coordinates, check an original arrow, and
compose an arrow with the inverse of the actual localized counit. The composite commutes
with the underlying functor of the reverse comparison. None of the tests assumes that
all enriched points come from ordinary morphisms.
-/

set_option autoImplicit false

noncomputable section

universe uV vV uC vC

open CategoryTheory CategoryTheory.Functor MonoidalCategory Opposite HomotopicalAlgebra
open ChosenDerivedEnrichedComposition ChosenEnrichedHomLocalization EnrichedReplacementChoiceIso
open EnrichedHomClassesFromAdjunctions EnrichedReplacementChoiceNaturality

namespace MathlibExtTest.EnrichedDerivedPointFunctor

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]
  [MonoidalCategory (weakEquivalences V).Localization] [(weakEquivalences V).Q.LaxMonoidal]

local notation "HC" => MorphismProperty.Localization (weakEquivalences C)
local notation "HV" => MorphismProperty.Localization (weakEquivalences V)
local notation "γC" => MorphismProperty.Q (weakEquivalences C)
local notation "γV" => MorphismProperty.Q (weakEquivalences V)

variable (d : PointsetData (V := V) (C := C))
  (q q₂ : CofibrantReplacementData (C := C)) (r r₂ : FibrantReplacementData (C := C))

local notation "h" => compatibility d

example (X : C) :
    let : EnrichedCategory HV HC := enrichment q r h
    ForgetEnrichment.homTo (C := HC) HV ((ordinaryPointFunctor q r h).map (𝟙 ((γC).obj X))) ≫
        (valueIso q r h X X).hom =
      Functor.LaxMonoidal.ε γV ≫ (γV).map (eHomEquiv V (q.q.app X ≫ r.r.app X)) := by
  change ordinaryPoint q r h (𝟙 ((γC).obj X)) ≫ (valueIso q r h X X).hom = _
  exact (congrArg (· ≫ (valueIso q r h X X).hom) (ordinaryPoint_id q r h ((γC).obj X))).trans
    (identity_valueIso q r h X)

example {X Y : C} (f : X ⟶ Y) :
    let : EnrichedCategory HV HC := enrichment q r h
    ForgetEnrichment.homTo (C := HC) HV ((ordinaryPointFunctor q r h).map ((γC).map f)) =
      Functor.LaxMonoidal.ε γV ≫
        (γV).map (eHomEquiv V (q.q.app X ≫ f ≫ r.r.app Y)) ≫ (valueIso q r h X Y).inv :=
  ordinaryPoint_on_map q r h f

private def counitIso (Y : C) : (γC).obj (q.Q.obj Y) ≅ (γC).obj Y := by
  let p : q.Q.obj Y ⟶ Y := q.q.app Y
  let : IsIso ((γC).map p) := Localization.inverts γC (weakEquivalences C) p
    (q.q_trivialFibration Y).2
  exact asIso ((γC).map p)

private abbrev reverse :=
  @EnrichedFunctor.forget HV _ _ HC (enrichment q₂ r₂ h) HC (enrichment q r h)
    (replacementChoiceFunctor q₂ r₂ h q r)

-- First compose the two ordinary point maps; then apply the actual reverse functor.
example {X Y : C} (f : X ⟶ Y) :
    (reverse d q q₂ r r₂).map ((ordinaryPointFunctor q₂ r₂ h).map ((γC).map f) ≫
      (ordinaryPointFunctor q₂ r₂ h).map (counitIso q Y).inv) =
      (ordinaryPointFunctor q r h).map ((γC).map f ≫ (counitIso q Y).inv) := by
  let F := ordinaryPointFunctor q₂ r₂ h
  let G := ordinaryPointFunctor q r h
  let R := reverse d q q₂ r r₂
  let u := (γC).map f
  let v := (counitIso q Y).inv
  let comparison := ordinaryPointFunctor_choice q₂ r₂ h q r
  have natural := comparison.hom.naturality (u ≫ v)
  change R.map (F.map (u ≫ v)) ≫ 𝟙 _ = 𝟙 _ ≫ G.map (u ≫ v) at natural
  rw [Category.comp_id, Category.id_comp, F.map_comp] at natural
  exact natural

example {X Y : HC} (f : X ⟶ Y) :
    ordinaryPoint q₂ r₂ h f ≫ ((derivedChoiceIso q q₂ r r₂ h).inv.app (op X)).app Y =
      ordinaryPoint q r h f := by
  rw [← replacementChoiceFunctor_reverse_map q r h q₂ r₂ X Y]
  exact ordinaryPoint_choice q₂ r₂ h q r f

#print axioms EnrichedReplacementChoiceNaturality.chosenComposition_target
#print axioms EnrichedReplacementChoiceNaturality.ordinaryPoint_id
#print axioms EnrichedReplacementChoiceNaturality.ordinaryPoint_comp
#print axioms EnrichedReplacementChoiceNaturality.ordinaryPointFunctor
#print axioms EnrichedReplacementChoiceNaturality.ordinaryPointFunctor_choice

end MathlibExtTest.EnrichedDerivedPointFunctor
