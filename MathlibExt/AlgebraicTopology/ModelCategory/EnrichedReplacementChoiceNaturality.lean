/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedReplacementChoiceIso

/-!
# Compatibility of the original enriched Hom with replacement choices

Project the original full enriched Hom to the value localization. Its map to the chosen
bifunctor, restricted back along the two source projections, uses exactly precomposition
by `q` and postcomposition by `r`. The natural isomorphism obtained from the common
replacement span and cospan commutes with this map.

The original Hom bifunctor itself is not asserted to descend along the source localization.
The statement concerns full Hom objects and their naturality, not comparison of units or
composition in two independently constructed enrichments.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uV vV uC vC

open CategoryTheory CategoryTheory.Functor MonoidalCategory Opposite

namespace HomotopicalAlgebra.EnrichedReplacementChoiceNaturality

open ChosenEnrichedHomLocalization EnrichedReplacementChoiceIso
open CofibrantReplacementData FibrantReplacementData
open CategoryTheory.Enriched.BivariantHomChange

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]

local notation "γC" => MorphismProperty.Q (weakEquivalences C)
local notation "γV" => MorphismProperty.Q (weakEquivalences V)
local notation "restrict" => Functor.obj
  (Functor.obj (whiskeringLeft₂ (MorphismProperty.Localization (weakEquivalences V)))
    (Functor.op γC)) γC

/-- The original full Hom maps to the localized chosen Hom, on the original variables. -/
def originalToDerived (q : CofibrantReplacementData (C := C))
    (r : FibrantReplacementData (C := C)) (h : HomClassCompatibility (V := V) (C := C)) :
    functor γV (𝟭 C) (𝟭 C) ⟶ (restrict).obj (derived q r h) :=
  change q.q r.r γV ≫ (comparison q r h).inv

variable (q₁ q₂ : CofibrantReplacementData (C := C))
  (r₁ r₂ : FibrantReplacementData (C := C)) (h : HomClassCompatibility (V := V) (C := C))

private theorem raw_square (X Y : C) :
    ((change q₁.q r₁.r γV).app (op X)).app Y ≫
        ((rawChoiceIso q₁ q₂ r₁ r₂ h).hom.app (op X)).app Y =
      ((change q₂.q r₂.r γV).app (op X)).app Y := by
  let first : (γV).obj (q₁.Q.obj X ⟶[V] r₁.R.obj Y) ≅
      (γV).obj (q₂.Q.obj (q₁.Q.obj X) ⟶[V] r₂.R.obj (r₁.R.obj Y)) :=
    ((firstPath q₁ q₂ r₁ r₂ h).app (op X)).app Y
  let second : (γV).obj (q₂.Q.obj X ⟶[V] r₂.R.obj Y) ≅
      (γV).obj (q₂.Q.obj (q₁.Q.obj X) ⟶[V] r₂.R.obj (r₁.R.obj Y)) :=
    ((secondPath q₁ q₂ r₁ r₂ h).app (op X)).app Y
  change (γV).map (component q₁.q r₁.r X Y) ≫ (first.hom ≫ second.inv) =
    (γV).map (component q₂.q r₂.r X Y)
  rw [← Category.assoc, Iso.comp_inv_eq]
  let left := component (V := V) (qComparisonLeft q₁ q₂) (rComparisonLeft r₁ r₂) X Y
  let right := component (V := V) (qComparisonRight q₁ q₂) (rComparisonRight r₁ r₂) X Y
  have square : component (V := V) q₁.q r₁.r X Y ≫ left =
      component (V := V) q₂.q r₂.r X Y ≫ right := by
    dsimp only [left, right]
    rw [component_comp, component_comp, Q_comparison_counits q₁ q₂, R_comparison_units r₁ r₂]
  exact (((γV).map_comp _ left).symm.trans (congrArg (γV).map square)).trans
    ((γV).map_comp _ right)

/-- The actual replacement-choice comparison commutes with the map from the original full
Hom, as a natural transformation in both variables. Only the chosen bifunctors are descended. -/
theorem originalToDerived_choice :
    originalToDerived q₁ r₁ h ≫ (restrict).map (derivedChoiceIso q₁ q₂ r₁ r₂ h).hom =
      originalToDerived q₂ r₂ h := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext Y
  obtain ⟨X⟩ := X
  let pre₁ : (γV).obj (X ⟶[V] Y) ⟶ (γV).obj (q₁.Q.obj X ⟶[V] r₁.R.obj Y) :=
    ((change q₁.q r₁.r γV).app (op X)).app Y
  let pre₂ : (γV).obj (X ⟶[V] Y) ⟶ (γV).obj (q₂.Q.obj X ⟶[V] r₂.R.obj Y) :=
    ((change q₂.q r₂.r γV).app (op X)).app Y
  let middle : (γV).obj (q₁.Q.obj X ⟶[V] r₁.R.obj Y) ⟶
      (γV).obj (q₂.Q.obj X ⟶[V] r₂.R.obj Y) :=
    ((rawChoiceIso q₁ q₂ r₁ r₂ h).hom.app (op X)).app Y
  let coord₁ := valueIso q₁ r₁ h X Y
  let coord₂ := valueIso q₂ r₂ h X Y
  let lifted := ((derivedChoiceIso q₁ q₂ r₁ r₂ h).hom.app (op ((γC).obj X))).app ((γC).obj Y)
  have liftWord : lifted = coord₁.hom ≫ middle ≫ coord₂.inv :=
    Localization.lift₂NatTrans_app_app (γC).op γC (weakEquivalences C).op (weakEquivalences C)
      (raw (V := V) q₁ r₁) (raw q₂ r₂) (derived q₁ r₁ h) (derived q₂ r₂ h)
      (rawChoiceIso q₁ q₂ r₁ r₂ h).hom (op X) Y
  change (pre₁ ≫ coord₁.inv) ≫ lifted = pre₂ ≫ coord₂.inv
  calc
    _ = pre₁ ≫ coord₁.inv ≫ lifted := Category.assoc _ _ _
    _ = pre₁ ≫ coord₁.inv ≫ coord₁.hom ≫ middle ≫ coord₂.inv :=
      congrArg (fun k => pre₁ ≫ coord₁.inv ≫ k) liftWord
    _ = pre₁ ≫ middle ≫ coord₂.inv :=
      congrArg (fun k => pre₁ ≫ k) (coord₁.inv_hom_id_assoc _)
    _ = _ := (Category.assoc pre₁ middle coord₂.inv).symm.trans
      (congrArg (fun k => k ≫ coord₂.inv) (raw_square q₁ q₂ r₁ r₂ h X Y))

end HomotopicalAlgebra.EnrichedReplacementChoiceNaturality
