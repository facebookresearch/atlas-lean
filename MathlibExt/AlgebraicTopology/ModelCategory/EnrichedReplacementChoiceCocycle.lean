/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedReplacementChoiceNaturality

/-!
# Identity and cocycle of the actual derived Hom replacement comparisons

At a cofibrant source and a fibrant target, Brown's lemma makes the map from the original
full Hom to each chosen Hom invertible in the value localization. Hence the square with
that map determines a comparison there. Naturality along the actual replacement counit
and unit determines the comparison everywhere else in the source localizations.

The resulting identity and cocycle refer to natural isomorphisms of derived Hom bifunctors.
They do not compare the units or composition of independently constructed enrichments.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uV vV uC vC

open CategoryTheory CategoryTheory.Functor MonoidalCategory Opposite

namespace HomotopicalAlgebra.EnrichedReplacementChoiceNaturality

open ChosenEnrichedHomLocalization EnrichedReplacementChoiceIso

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]

local notation "HC" => MorphismProperty.Localization (weakEquivalences C)
local notation "HV" => MorphismProperty.Localization (weakEquivalences V)
local notation "γC" => MorphismProperty.Q (weakEquivalences C)
local notation "γV" => MorphismProperty.Q (weakEquivalences V)
local notation "restrict" => Functor.obj (Functor.obj (whiskeringLeft₂ HV) (Functor.op γC)) γC

omit [MonoidalCategory V] [EnrichedOrdinaryCategory V C] in
private theorem ext_at_cofibrant_fibrant
    (q : CofibrantReplacementData (C := C)) (r : FibrantReplacementData (C := C))
    {F G : HCᵒᵖ ⥤ HC ⥤ HV} {α β : F ⟶ G}
    (equal : ∀ (X Y : C) [IsCofibrant X] [IsFibrant Y],
      (α.app (op ((γC).obj X))).app ((γC).obj Y) =
        (β.app (op ((γC).obj X))).app ((γC).obj Y)) : α = β := by
  apply Localization.natTrans₂_ext (γC).op γC (weakEquivalences C).op (weakEquivalences C)
  intro X Y
  obtain ⟨X⟩ := X
  let : IsCofibrant (q.Q.obj X) := q.q_cofibrant X
  let : IsFibrant (r.R.obj Y) := r.r_fibrant Y
  let : IsIso ((γC).map (q.q.app X)) :=
    Localization.inverts γC (weakEquivalences C) _ (q.q_trivialFibration X).2
  let : IsIso ((γC).map (r.r.app Y)) :=
    Localization.inverts γC (weakEquivalences C) _ (r.r_trivialCofibration Y).2
  let step : ((op ((γC).obj X), (γC).obj Y) : HCᵒᵖ × HC) ⟶
      (op ((γC).obj (q.Q.obj X)), (γC).obj (r.R.obj Y)) :=
    (((γC).map (q.q.app X)).op, (γC).map (r.r.app Y))
  let : IsIso step := (isIso_prod_iff (f := step)).2
    ⟨by change IsIso ((γC).map (q.q.app X)).op; infer_instance,
      by change IsIso ((γC).map (r.r.app Y)); infer_instance⟩
  apply (cancel_mono ((uncurry.obj G).map step)).mp
  exact ((uncurry.map α).naturality step).symm.trans
    ((congrArg (fun k => (uncurry.obj F).map step ≫ k) (equal (q.Q.obj X) (r.R.obj Y))).trans
      ((uncurry.map β).naturality step))

variable (q₁ q₂ q₃ : CofibrantReplacementData (C := C))
  (r₁ r₂ r₃ : FibrantReplacementData (C := C)) (h : HomClassCompatibility (V := V) (C := C))

private theorem originalToDerived_cancel {G : HCᵒᵖ ⥤ HC ⥤ HV}
    {α β : derived q₁ r₁ h ⟶ G}
    (equal : originalToDerived q₁ r₁ h ≫ (restrict).map α =
      originalToDerived q₁ r₁ h ≫ (restrict).map β) : α = β := by
  apply ext_at_cofibrant_fibrant q₁ r₁
  intro X Y hX hY
  let first := ReplacementEnrichedHomMap.homMap (V := V) q₁.q r₁.r X Y
  let : IsIso ((γV).map first) := Localization.inverts γV (weakEquivalences V) first
    (replacementHomMap_weak q₁ r₁ h X Y)
  let coord := valueIso q₁ r₁ h X Y
  let : IsIso ((γV).map first ≫ coord.inv) := by infer_instance
  apply (cancel_epi ((γV).map first ≫ coord.inv)).mp
  exact congrArg (fun t => (t.app (op X)).app Y) equal

/-- Comparing a chosen derived mapping bifunctor with itself gives the identity. -/
theorem derivedChoiceIso_refl :
    derivedChoiceIso q₁ q₁ r₁ r₁ h = Iso.refl (derived q₁ r₁ h) := by
  apply Iso.ext
  apply originalToDerived_cancel q₁ r₁ h
  exact (originalToDerived_choice q₁ q₁ r₁ r₁ h).trans
    (by rw [Iso.refl_hom, (restrict).map_id, Category.comp_id])

/-- Two actual successive replacement comparisons agree with the direct comparison. -/
theorem derivedChoiceIso_trans :
    derivedChoiceIso q₁ q₂ r₁ r₂ h ≪≫ derivedChoiceIso q₂ q₃ r₂ r₃ h =
      derivedChoiceIso q₁ q₃ r₁ r₃ h := by
  apply Iso.ext
  apply originalToDerived_cancel q₁ r₁ h
  change originalToDerived q₁ r₁ h ≫ (restrict).map
      ((derivedChoiceIso q₁ q₂ r₁ r₂ h).hom ≫ (derivedChoiceIso q₂ q₃ r₂ r₃ h).hom) =
    originalToDerived q₁ r₁ h ≫ (restrict).map (derivedChoiceIso q₁ q₃ r₁ r₃ h).hom
  rw [Functor.map_comp, ← Category.assoc, originalToDerived_choice q₁ q₂ r₁ r₂ h,
    originalToDerived_choice q₂ q₃ r₂ r₃ h, originalToDerived_choice q₁ q₃ r₁ r₃ h]

end HomotopicalAlgebra.EnrichedReplacementChoiceNaturality
