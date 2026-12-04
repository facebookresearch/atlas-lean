/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedDerivedPointComparison
import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedHomClassesFromAdjunctions

/-!
# Original arrows and an actual inverse-counit roof

These clients compare the point of an original generator and of a roof with the literal
Q/arrow/R word in the second choice. The roof uses the inverse of the localization of
the actual first counit, not an assumed enriched inverse or a faithfulness hypothesis.
-/

set_option autoImplicit false

noncomputable section

universe uV vV uC vC

open CategoryTheory CategoryTheory.Functor MonoidalCategory Opposite HomotopicalAlgebra
open ChosenDerivedEnrichedComposition ChosenEnrichedHomLocalization
open EnrichedHomClassesFromAdjunctions EnrichedReplacementChoiceNaturality

namespace MathlibExtTest.EnrichedDerivedPointComparison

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

private abbrev compare (X Y : HC) :=
  @EnrichedFunctor.map HV _ _ HC (enrichment q r h) HC (enrichment q₂ r₂ h)
    (replacementChoiceFunctor q r h q₂ r₂) X Y

example {X Y : C} (f : X ⟶ Y) :
    ordinaryPoint q r h ((γC).map f) ≫ compare d q q₂ r r₂ ((γC).obj X) ((γC).obj Y) =
      Functor.LaxMonoidal.ε γV ≫
        (γV).map (eHomEquiv V (q₂.q.app X ≫ f ≫ r₂.r.app Y)) ≫ (valueIso q₂ r₂ h X Y).inv :=
  (ordinaryPoint_choice q r h q₂ r₂ ((γC).map f)).trans (ordinaryPoint_on_map q₂ r₂ h f)

private def counitIso (Y : C) : (γC).obj (q.Q.obj Y) ≅ (γC).obj Y := by
  let f : q.Q.obj Y ⟶ Y := q.q.app Y
  let : IsIso ((γC).map f) := Localization.inverts γC (weakEquivalences C) f
    (q.q_trivialFibration Y).2
  exact asIso ((γC).map f)

-- Traverse the actual inverse counit after the original arrow, then compare choices.
example {X Y : C} (f : X ⟶ Y) :
    ordinaryPoint q r h ((γC).map f ≫ (counitIso q Y).inv) ≫
        compare d q q₂ r r₂ ((γC).obj X) ((γC).obj (q.Q.obj Y)) =
      (Functor.LaxMonoidal.ε γV ≫ (γV).map (eHomEquiv V (q₂.q.app X ≫ f ≫ r₂.r.app Y)) ≫
        (valueIso q₂ r₂ h X Y).inv) ≫
      ((derived q₂ r₂ h).obj (op ((γC).obj X))).map (counitIso q Y).inv := by
  let G := (derived q₂ r₂ h).obj (op ((γC).obj X))
  let p := (counitIso q Y).inv
  let expected : 𝟙_ HV ⟶ G.obj ((γC).obj Y) :=
    Functor.LaxMonoidal.ε γV ≫ (γV).map (eHomEquiv V (q₂.q.app X ≫ f ≫ r₂.r.app Y)) ≫
      (valueIso q₂ r₂ h X Y).inv
  have word : ordinaryPoint q₂ r₂ h ((γC).map f) = expected := ordinaryPoint_on_map q₂ r₂ h f
  have follow : ordinaryPoint q₂ r₂ h ((γC).map f ≫ p) =
      ordinaryPoint q₂ r₂ h ((γC).map f) ≫ G.map p := by
    change @eId HV _ _ HC (enrichment q₂ r₂ h) ((γC).obj X) ≫ G.map ((γC).map f ≫ p) = _
    rw [G.map_comp]
    exact (Category.assoc _ _ _).symm
  exact (ordinaryPoint_choice q r h q₂ r₂ ((γC).map f ≫ p)).trans
    (follow.trans (congrArg (fun k : 𝟙_ HV ⟶ G.obj ((γC).obj Y) => k ≫ G.map p) word))

#print axioms EnrichedReplacementChoiceNaturality.ordinaryPoint_on_map
#print axioms EnrichedReplacementChoiceNaturality.ordinaryPoint_choice

end MathlibExtTest.EnrichedDerivedPointComparison
