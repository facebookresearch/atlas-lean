/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedReplacementComparisonInverse

/-!
# The ordinary morphism to enriched point comparison

An ordinary localized arrow acts on the chosen enriched unit by the covariant variable
of the actual derived Hom. On an original arrow this point is the projection of the
literal Q/arrow/R word in the chosen coordinates. The map is compatible with the actual
choice functors. No bijectivity or ordinary homotopy-category adequacy is asserted.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uV vV uC vC

open CategoryTheory CategoryTheory.Functor MonoidalCategory Opposite

namespace HomotopicalAlgebra.EnrichedReplacementChoiceNaturality

open ChosenDerivedEnrichedComposition ChosenEnrichedHomLocalization EnrichedReplacementChoiceIso
open ReplacementEnrichedHomMap

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]
  [MonoidalCategory (weakEquivalences V).Localization] [(weakEquivalences V).Q.LaxMonoidal]

local notation "HC" => MorphismProperty.Localization (weakEquivalences C)
local notation "HV" => MorphismProperty.Localization (weakEquivalences V)
local notation "γC" => MorphismProperty.Q (weakEquivalences C)
local notation "γV" => MorphismProperty.Q (weakEquivalences V)

variable (q : CofibrantReplacementData (C := C)) (r : FibrantReplacementData (C := C))
  (h : HomClassCompatibility (V := V) (C := C))

/-- An ordinary localized morphism determines a unit-shaped point of the chosen Hom. -/
def ordinaryPoint {X Y : HC} (f : X ⟶ Y) :
    𝟙_ HV ⟶ ((derived q r h).obj (op X)).obj Y :=
  @eId HV _ _ HC (enrichment q r h) X ≫ ((derived q r h).obj (op X)).map f

/-- On a projected original morphism, the comparison is the actual original replacement word. -/
theorem ordinaryPoint_on_map {X Y : C} (f : X ⟶ Y) :
    ordinaryPoint q r h ((γC).map f) =
      Functor.LaxMonoidal.ε γV ≫
        (γV).map (eHomEquiv V (q.q.app X ≫ f ≫ r.r.app Y)) ≫ (valueIso q r h X Y).inv := by
  let ε := Functor.LaxMonoidal.ε γV
  let e := (γV).map (eId V X)
  let u := @eId HV _ _ HC (enrichment q r h) ((γC).obj X)
  let N := originalToDerived q r h
  let first : (γV).obj (X ⟶[V] X) ⟶
      ((derived q r h).obj (op ((γC).obj X))).obj ((γC).obj X) := (N.app (op X)).app X
  let second : (γV).obj (X ⟶[V] Y) ⟶
      ((derived q r h).obj (op ((γC).obj X))).obj ((γC).obj Y) := (N.app (op X)).app Y
  let action := ((derived q r h).obj (op ((γC).obj X))).map ((γC).map f)
  let post := (γV).map (eHomWhiskerLeft V X f)
  let unitPoint := (γV).map (eHomEquiv V f)
  let changeMap := (γV).map (homMap (V := V) q.q r.r X Y)
  let coord := (valueIso q r h X Y).inv
  have natural : post ≫ second = first ≫ action := (N.app (op X)).naturality f
  have after_id : eId V X ≫ eHomWhiskerLeft V X f = eHomEquiv V f := by
    rw [← eHomEquiv_id V, element_whiskerLeft, Category.id_comp]
  have after_projected_id : e ≫ post = unitPoint :=
    ((γV).map_comp _ _).symm.trans (congrArg (γV).map after_id)
  have after_change : unitPoint ≫ changeMap =
      (γV).map (eHomEquiv V (q.q.app X ≫ f ≫ r.r.app Y)) :=
    ((γV).map_comp _ _).symm.trans (congrArg (γV).map (homMap_element q.q r.r f))
  calc
    _ = u ≫ action := rfl
    _ = (ε ≫ e ≫ first) ≫ action := congrArg (· ≫ action) (originalToDerived_map_id q r h X).symm
    _ = (ε ≫ e) ≫ first ≫ action := by simp only [Category.assoc]
    _ = (ε ≫ e) ≫ post ≫ second := congrArg ((ε ≫ e) ≫ ·) natural.symm
    _ = ε ≫ (e ≫ post) ≫ second := by simp only [Category.assoc]
    _ = ε ≫ unitPoint ≫ second := congrArg (fun k => ε ≫ k ≫ second) after_projected_id
    _ = ε ≫ (unitPoint ≫ changeMap) ≫ coord :=
      congrArg (ε ≫ ·) (Category.assoc unitPoint changeMap coord).symm
    _ = _ := congrArg (fun k => ε ≫ k ≫ coord) after_change

variable (q₂ : CofibrantReplacementData (C := C)) (r₂ : FibrantReplacementData (C := C))

/-- The unit-shaped comparison commutes with the original enriched replacement-choice functor. -/
theorem ordinaryPoint_choice {X Y : HC} (f : X ⟶ Y) :
    ordinaryPoint q r h f ≫
        @EnrichedFunctor.map HV _ _ HC (enrichment q r h) HC (enrichment q₂ r₂ h)
          (replacementChoiceFunctor q r h q₂ r₂) X Y = ordinaryPoint q₂ r₂ h f := by
  let θ := (derivedChoiceIso q q₂ r r₂ h).hom.app (op X)
  let unit₁ := @eId HV _ _ HC (enrichment q r h) X
  let unit₂ := @eId HV _ _ HC (enrichment q₂ r₂ h) X
  let map₁ := ((derived q r h).obj (op X)).map f
  let map₂ := ((derived q₂ r₂ h).obj (op X)).map f
  change (unit₁ ≫ map₁) ≫ θ.app Y = unit₂ ≫ map₂
  calc
    _ = unit₁ ≫ map₁ ≫ θ.app Y := Category.assoc _ _ _
    _ = unit₁ ≫ θ.app X ≫ map₂ := congrArg (unit₁ ≫ ·) (θ.naturality f)
    _ = (unit₁ ≫ θ.app X) ≫ map₂ := (Category.assoc _ _ _).symm
    _ = _ := congrArg (· ≫ map₂) (derivedChoiceIso_map_id q r h q₂ r₂ X)

end HomotopicalAlgebra.EnrichedReplacementChoiceNaturality
