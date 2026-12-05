/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedDerivedPointComparison

/-!
# The ordinary point functor of a chosen derived enrichment

The chosen unit and target naturality make the actual `ordinaryPoint` map functorial.
The comparison functors commute with it up to the natural isomorphisms with identity
components, including the actual inverse when the choices are reversed. No fullness,
faithfulness, or ordinary homotopy-category adequacy is asserted.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uV vV uC vC

open CategoryTheory CategoryTheory.Functor MonoidalCategory Opposite

namespace HomotopicalAlgebra.EnrichedReplacementChoiceNaturality

open ChosenDerivedEnrichedComposition ChosenEnrichedHomLocalization

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]
  [MonoidalCategory (weakEquivalences V).Localization] [(weakEquivalences V).Q.LaxMonoidal]

local notation "HC" => MorphismProperty.Localization (weakEquivalences C)
local notation "HV" => MorphismProperty.Localization (weakEquivalences V)

variable (q : CofibrantReplacementData (C := C)) (r : FibrantReplacementData (C := C))
  (h : HomClassCompatibility (V := V) (C := C))

/-- The ordinary identity maps to the actual chosen enriched unit. -/
theorem ordinaryPoint_id (X : HC) :
    ordinaryPoint q r h (𝟙 X) = @eId HV _ _ HC (enrichment q r h) X := by
  unfold ordinaryPoint
  rw [((derived q r h).obj (op X)).map_id]
  exact Category.comp_id _

/-- Ordinary composition maps to composition of the actual chosen unit-shaped points. -/
theorem ordinaryPoint_comp {X Y Z : HC} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (λ_ (𝟙_ HV)).inv ≫ (ordinaryPoint q r h f ⊗ₘ ordinaryPoint q r h g) ≫
        @eComp HV _ _ HC (enrichment q r h) X Y Z = ordinaryPoint q r h (f ≫ g) := by
  let F := (derived q r h).obj (op X)
  let G := (derived q r h).obj (op Y)
  let point := ordinaryPoint q r h f
  let u := @eId HV _ _ HC (enrichment q r h) Y
  let c₁ := @eComp HV _ _ HC (enrichment q r h) X Y Y
  let c₂ := @eComp HV _ _ HC (enrichment q r h) X Y Z
  let m := G.map g
  let n := F.map g
  let unitor := (λ_ (𝟙_ HV)).inv
  have move : c₁ ≫ n = (F.obj Y ◁ m) ≫ c₂ := chosenComposition_target q r h X Y g
  have unit : unitor ≫ (point ⊗ₘ u) ≫ c₁ = point := by
    dsimp only [unitor]
    rw [unitors_inv_equal, rightUnitor_inv_comp_tensorHom_assoc]
    have eq := @e_comp_id HV _ _ HC (enrichment q r h) X Y
    change (ρ_ (F.obj Y)).inv ≫ F.obj Y ◁ u ≫ c₁ = 𝟙 _ at eq
    exact (congrArg (point ≫ ·) eq).trans (Category.comp_id _)
  change unitor ≫ (point ⊗ₘ (u ≫ m)) ≫ c₂ = _
  calc
    _ = unitor ≫ (point ⊗ₘ u) ≫ (𝟙 (F.obj Y) ⊗ₘ m) ≫ c₂ := by
      rw [tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = unitor ≫ (point ⊗ₘ u) ≫ c₁ ≫ n := by rw [id_tensorHom, move]
    _ = (unitor ≫ (point ⊗ₘ u) ≫ c₁) ≫ n := by simp only [Category.assoc]
    _ = point ≫ n := congrArg (· ≫ n) unit
    _ = _ := by
      change (@eId HV _ _ HC (enrichment q r h) X ≫ F.map f) ≫ F.map g =
        @eId HV _ _ HC (enrichment q r h) X ≫ F.map (f ≫ g)
      rw [F.map_comp, Category.assoc]

/-- The ordinary localization maps to the underlying category of the chosen enrichment.
It is the identity on objects and uses `ordinaryPoint` on morphisms. -/
def ordinaryPointFunctor : HC ⥤ @ForgetEnrichment HV _ _ HC (enrichment q r h) := by
  letI : EnrichedCategory HV HC := enrichment q r h
  refine { obj := ForgetEnrichment.of HV
           map := fun f => ForgetEnrichment.homOf HV (ordinaryPoint q r h f)
           map_id := ?_
           map_comp := ?_ }
  · intro X
    rw [ordinaryPoint_id]
    exact ForgetEnrichment.homOf_eId HV X
  · intro X Y Z f g
    rw [← ordinaryPoint_comp q r h f g]
    exact ForgetEnrichment.homOf_comp (C := HC) HV (X := X) (Y := Y) (Z := Z)
      (ordinaryPoint q r h f) (ordinaryPoint q r h g)

variable (q₂ : CofibrantReplacementData (C := C)) (r₂ : FibrantReplacementData (C := C))

/-- The point functor commutes with the actual enriched replacement comparison, through
identity components. Reversing the choices uses the actual inverse enriched functor. -/
def ordinaryPointFunctor_choice :
    ordinaryPointFunctor q r h ⋙
        @EnrichedFunctor.forget HV _ _ HC (enrichment q r h) HC (enrichment q₂ r₂ h)
          (replacementChoiceFunctor q r h q₂ r₂) ≅ ordinaryPointFunctor q₂ r₂ h := by
  let Φ := @EnrichedFunctor.forget HV _ _ HC (enrichment q r h) HC (enrichment q₂ r₂ h)
    (replacementChoiceFunctor q r h q₂ r₂)
  change ordinaryPointFunctor q r h ⋙ Φ ≅ ordinaryPointFunctor q₂ r₂ h
  refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
  intro X Y f
  change (ordinaryPointFunctor q r h ⋙ Φ).map f ≫ 𝟙 _ =
    𝟙 _ ≫ (ordinaryPointFunctor q₂ r₂ h).map f
  rw [Category.comp_id, Category.id_comp]
  let : EnrichedCategory HV HC := enrichment q₂ r₂ h
  exact congrArg (fun p : 𝟙_ HV ⟶ ((derived q₂ r₂ h).obj (op X)).obj Y =>
    ForgetEnrichment.homOf (C := HC) HV (X := X) (Y := Y) p)
      (ordinaryPoint_choice q r h q₂ r₂ f)

end HomotopicalAlgebra.EnrichedReplacementChoiceNaturality
