/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedDerivedPointFunctor
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Representing the ordinary point comparison by a supplied localized adjunction

Suppose an actual localized left adjoint has a right adjoint identified with the
chosen derived Hom by a natural isomorphism. The adjoint of the chosen enriched
unit is a definite arrow `L(𝟙) ⟶ X`. Under the given adjunction, `ordinaryPoint`
is precomposition by this arrow. Uniform bijectivity at `X` is equivalent to this
arrow being an isomorphism, not a consequence of the lax projection alone.

At an original object the normalization is testable against the literal Q/R unit
word. The module does not manufacture a localized adjunction or its comparison.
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
local notation "γC" => MorphismProperty.Q (weakEquivalences C)
local notation "γV" => MorphismProperty.Q (weakEquivalences V)

variable (q : CofibrantReplacementData (C := C)) (r : FibrantReplacementData (C := C))
  (h : HomClassCompatibility (V := V) (C := C)) (X : (weakEquivalences C).Localization)
  {L : (weakEquivalences V).Localization ⥤ (weakEquivalences C).Localization}
  {R : (weakEquivalences C).Localization ⥤ (weakEquivalences V).Localization}
  (adj : L ⊣ R)
  (χ : R ≅ (derived q r h).obj (op X))

/-- The supplied localized adjunction and literal right comparison represent the chosen points. -/
def localizedPointHomEquiv (Y : HC) :
    (L.obj (𝟙_ HV) ⟶ Y) ≃ (𝟙_ HV ⟶ ((derived q r h).obj (op X)).obj Y) :=
  (adj.homEquiv (𝟙_ HV) Y).trans (χ.app Y).homToEquiv

omit [(weakEquivalences V).Q.LaxMonoidal] in
/-- The target action of the representation is the actual derived Hom action. -/
theorem localizedPointHomEquiv_naturality {Y Z : HC} (u : L.obj (𝟙_ HV) ⟶ Y) (g : Y ⟶ Z) :
    localizedPointHomEquiv q r h X adj χ Z (u ≫ g) =
      localizedPointHomEquiv q r h X adj χ Y u ≫ ((derived q r h).obj (op X)).map g := by
  change adj.homEquiv (𝟙_ HV) Z (u ≫ g) ≫ χ.hom.app Z =
    (adj.homEquiv (𝟙_ HV) Y u ≫ χ.hom.app Y) ≫ ((derived q r h).obj (op X)).map g
  rw [adj.homEquiv_naturality_right, Category.assoc, Category.assoc, χ.hom.naturality]

/-- The representing arrow is the adjunct of the independently constructed enriched identity. -/
def ordinaryPointUnitAdjoint : L.obj (𝟙_ HV) ⟶ X :=
  (localizedPointHomEquiv q r h X adj χ X).symm (@eId HV _ _ HC (enrichment q r h) X)

/-- The actual ordinary point is the adjunct of precomposition with the representing arrow. -/
theorem ordinaryPoint_representation {Y : HC} (f : X ⟶ Y) :
    localizedPointHomEquiv q r h X adj χ Y (ordinaryPointUnitAdjoint q r h X adj χ ≫ f) =
      ordinaryPoint q r h f := by
  rw [localizedPointHomEquiv_naturality]
  change (localizedPointHomEquiv q r h X adj χ X)
      ((localizedPointHomEquiv q r h X adj χ X).symm (@eId HV _ _ HC (enrichment q r h) X)) ≫
        ((derived q r h).obj (op X)).map f = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- At a fixed source, the actual ordinary point maps are bijective for all targets exactly
when the canonical representing arrow is an isomorphism. No ordinary adequacy is assumed. -/
theorem ordinaryPoint_bijective_iff_unitAdjoint_isIso :
    (∀ Y : HC, Function.Bijective (ordinaryPoint q r h (X := X) (Y := Y))) ↔
      IsIso (ordinaryPointUnitAdjoint q r h X adj χ) := by
  let E := localizedPointHomEquiv q r h X adj χ
  let unit := ordinaryPointUnitAdjoint q r h X adj χ
  have rep {Y : HC} (f : X ⟶ Y) : E Y (unit ≫ f) = ordinaryPoint q r h f :=
    ordinaryPoint_representation q r h X adj χ f
  constructor
  · intro bijective
    let A := L.obj (𝟙_ HV)
    obtain ⟨back, back_eq⟩ := (bijective A).2 (E A (𝟙 A))
    have left : unit ≫ back = 𝟙 A := (E A).injective ((rep back).trans back_eq)
    have right : back ≫ unit = 𝟙 X := by
      apply (bijective X).1
      have cancel : unit ≫ (back ≫ unit) = unit ≫ 𝟙 X := by
        rw [← Category.assoc, left, Category.id_comp, Category.comp_id]
      exact (rep (back ≫ unit)).symm.trans ((congrArg (E X) cancel).trans (rep (𝟙 X)))
    exact ⟨⟨back, left, right⟩⟩
  · intro iso Y
    let : IsIso unit := iso
    constructor
    · intro f g equal
      exact (cancel_epi unit).mp ((E Y).injective ((rep f).trans (equal.trans (rep g).symm)))
    · intro point
      let raw := (E Y).symm point
      refine ⟨inv unit ≫ raw, ?_⟩
      exact (rep (inv unit ≫ raw)).symm.trans
        ((congrArg (E Y) (IsIso.hom_inv_id_assoc unit raw)).trans ((E Y).apply_symm_apply point))

/-- At an original object, a supplied unit comparison arrow is the canonical representing
arrow exactly when its adjunct has the literal original Q/R unit word in raw coordinates. -/
theorem unitAdjoint_eq_iff_valueIso (X₀ : C) (adj₀ : L ⊣ R)
    (χ₀ : R ≅ (derived q r h).obj (op ((γC).obj X₀))) (u : L.obj (𝟙_ HV) ⟶ (γC).obj X₀) :
    u = ordinaryPointUnitAdjoint q r h ((γC).obj X₀) adj₀ χ₀ ↔
      localizedPointHomEquiv q r h ((γC).obj X₀) adj₀ χ₀ ((γC).obj X₀) u ≫
          (valueIso q r h X₀ X₀).hom =
        Functor.LaxMonoidal.ε γV ≫ (γV).map (eHomEquiv V (q.q.app X₀ ≫ r.r.app X₀)) := by
  let E := localizedPointHomEquiv q r h ((γC).obj X₀) adj₀ χ₀ ((γC).obj X₀)
  let p := @eId HV _ _ HC (enrichment q r h) ((γC).obj X₀)
  let v := (valueIso q r h X₀ X₀).hom
  have read : p ≫ v = _ := identity_valueIso q r h X₀
  change u = E.symm p ↔ E u ≫ v = _
  constructor
  · intro equal
    rw [equal, E.apply_symm_apply]
    exact read
  · intro equal
    apply E.injective
    exact ((cancel_mono v).mp (equal.trans read.symm)).trans (E.apply_symm_apply p).symm

end HomotopicalAlgebra.EnrichedReplacementChoiceNaturality
