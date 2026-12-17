/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ReflectiveExactLocalizationMorphismProperties
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ReflectiveExactLocalizationComposition

/-!
# Composite localization Arrow comparisons

For $L:E\to D\dashv R$, $M:D\to B\dashv S$, the unit Arrow comparison
from $ML\mathrm R^nα$ to $ML\mathrm R^n(RSMLα)$ factors through
$ML\mathrm R^n(RLα)$. Endpoint maps follow the canonical unit factorization.
The inverse factors in reverse order and every iso-invariant morphism property
is transported through both stages.

**Hypotheses.** Abelian $C,E,D,B$, injective resolutions in $C$, additive
$F,G:C\to E$ and adjunctions, $L,M$ left exact, $R,S$ fully faithful.

**Source.** Canonical unit composition and second-stage naturality.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits CategoryTheory.Functor

universe uC vC uE vE uD vD uB vB

namespace CategoryTheory.Adjunction

variable {E : Type uE} [Category.{vE} E] [Abelian E]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {B : Type uB} [Category.{vB} B] [Abelian B]
  {L : E ⥤ D} {R : D ⥤ E} {M : D ⥤ B} {S : B ⥤ D}
  [L.Additive] [R.Additive] [M.Additive] [S.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteLimits M]
  [R.Full] [R.Faithful] [S.Full] [S.Faithful]
  (adj₁ : L ⊣ R) (adj₂ : M ⊣ S)

include adj₁ adj₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasInjectiveResolutions C]
  (F G : C ⥤ E) [F.Additive] [G.Additive]

/-- **Second-stage Arrow.** For $α:F\to G$, $n\ge0$, $X\in C$,
$ML((\mathrm R^n(RLα))_X)$ and $ML((\mathrm R^n(RSMLα))_X)$ are
canonically isomorphic arrows.

**Hypotheses.** Abelian $C,E,D,B$, injective resolutions in $C$, additive
$F,G$, $L:E\to D\dashv R$, $M:D\to B\dashv S$; $L,M$ left exact, $R,S$ fully faithful.

**Source.** The earned second-stage unit and its coefficient naturality.

Source: derived here. -/
def rightDerivedLocalizationSecondArrowIso
    (α : F ⟶ G) (n : ℕ) (X : C) :
    Arrow.mk ((L ⋙ M).map
      ((NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n).app X)) ≅
      Arrow.mk ((L ⋙ M).map
        ((NatTrans.rightDerived (whiskerRight α ((L ⋙ M) ⋙ (S ⋙ R))) n).app X)) := by
  refine Arrow.isoMk
    ((adj₁.rightDerivedLocalizationSecondUnitIso adj₂ F n).app X)
    ((adj₁.rightDerivedLocalizationSecondUnitIso adj₂ G n).app X) ?_
  exact congrArg
    (fun η : (F ⋙ (L ⋙ R)).rightDerived n ⋙ (L ⋙ M) ⟶
        (G ⋙ ((L ⋙ M) ⋙ (S ⋙ R))).rightDerived n ⋙ (L ⋙ M) => η.app X)
    (adj₁.rightDerivedLocalizationSecondUnitIso_naturality adj₂ F G α n)

/-- **Source endpoint.** For $α:F\to G$, $n\ge0$, $X\in C$, the source map
of the second Arrow isomorphism is $(v_F^n)_X$, with
$v_F^n:ML\mathrm R^n(RLF)\cong ML\mathrm R^n(RSMLF)$.

**Hypotheses.** Abelian $C,E,D,B$, injective resolutions in $C$, additive
$F,G$, $L:E\to D\dashv R$, $M:D\to B\dashv S$; $L,M$ left exact, $R,S$ fully faithful.

**Source.** The defining source endpoint unit.

Source: derived here. -/
@[simp]
theorem rightDerivedLocalizationSecondArrowIso_hom_left
    (α : F ⟶ G) (n : ℕ) (X : C) :
    (adj₁.rightDerivedLocalizationSecondArrowIso adj₂ F G α n X).hom.left =
      (adj₁.rightDerivedLocalizationSecondUnitIso adj₂ F n).hom.app X := rfl

/-- **Target endpoint.** For $α:F\to G$, $n\ge0$, $X\in C$, the target map
of the second Arrow isomorphism is $(v_G^n)_X$, with
$v_G^n:ML\mathrm R^n(RLG)\cong ML\mathrm R^n(RSMLG)$.

**Hypotheses.** Abelian $C,E,D,B$, injective resolutions in $C$, additive
$F,G$, $L:E\to D\dashv R$, $M:D\to B\dashv S$; $L,M$ left exact, $R,S$ fully faithful.

**Source.** The defining target endpoint unit.

Source: derived here. -/
@[simp]
theorem rightDerivedLocalizationSecondArrowIso_hom_right
    (α : F ⟶ G) (n : ℕ) (X : C) :
    (adj₁.rightDerivedLocalizationSecondArrowIso adj₂ F G α n X).hom.right =
      (adj₁.rightDerivedLocalizationSecondUnitIso adj₂ G n).hom.app X := rfl

/-- **Composite Arrow coherence.** For $α:F\to G$, $n\ge0$, $X\in C$, the
direct Arrow isomorphism for $ML\dashv RS$ equals the first unit Arrow map
followed by the second-stage Arrow map.

**Hypotheses.** Abelian $C,E,D,B$, injective resolutions in $C$, additive
$F,G$, $L:E\to D\dashv R$, $M:D\to B\dashv S$; $L,M$ left exact, $R,S$ fully faithful.

**Source.** Canonical unit factorization at both endpoints.

Source: derived here. -/
theorem rightDerivedLocalizationMappedArrowIso_comp
    (α : F ⟶ G) (n : ℕ) (X : C) :
    (adj₁.comp adj₂).rightDerivedLocalizationMappedArrowIso F G (𝟭 B) α n X =
      adj₁.rightDerivedLocalizationMappedArrowIso F G M α n X ≪≫
        adj₁.rightDerivedLocalizationSecondArrowIso adj₂ F G α n X := by
  apply Iso.ext
  apply Arrow.hom_ext _ _
  · change ((adj₁.comp adj₂).rightDerivedLocalizationUnitIso F n).hom.app X =
      (isoWhiskerRight (adj₁.rightDerivedLocalizationUnitIso F n) M).hom.app X ≫
        (adj₁.rightDerivedLocalizationSecondUnitIso adj₂ F n).hom.app X
    exact congrArg
      (fun e : F.rightDerived n ⋙ (L ⋙ M) ≅
          (F ⋙ ((L ⋙ M) ⋙ (S ⋙ R))).rightDerived n ⋙ (L ⋙ M) => e.hom.app X)
      (adj₁.rightDerivedLocalizationUnitIso_comp adj₂ F n)
  · change ((adj₁.comp adj₂).rightDerivedLocalizationUnitIso G n).hom.app X =
      (isoWhiskerRight (adj₁.rightDerivedLocalizationUnitIso G n) M).hom.app X ≫
        (adj₁.rightDerivedLocalizationSecondUnitIso adj₂ G n).hom.app X
    exact congrArg
      (fun e : G.rightDerived n ⋙ (L ⋙ M) ≅
          (G ⋙ ((L ⋙ M) ⋙ (S ⋙ R))).rightDerived n ⋙ (L ⋙ M) => e.hom.app X)
      (adj₁.rightDerivedLocalizationUnitIso_comp adj₂ G n)

/-- **Inverse Arrow coherence.** For $α:F\to G$, $n\ge0$, $X\in C$, the
inverse direct unit Arrow map is the inverse second-stage map followed by the
inverse first-stage map.

**Hypotheses.** Abelian $C,E,D,B$, injective resolutions in $C$, additive
$F,G$, $L:E\to D\dashv R$, $M:D\to B\dashv S$; $L,M$ left exact, $R,S$ fully faithful.

**Source.** Inversion of the canonical Arrow factorization.

Source: derived here. -/
theorem rightDerivedLocalizationMappedArrowIso_comp_inv
    (α : F ⟶ G) (n : ℕ) (X : C) :
    ((adj₁.comp adj₂).rightDerivedLocalizationMappedArrowIso F G (𝟭 B) α n X).inv =
      (adj₁.rightDerivedLocalizationSecondArrowIso adj₂ F G α n X).inv ≫
        (adj₁.rightDerivedLocalizationMappedArrowIso F G M α n X).inv := by
  rw [adj₁.rightDerivedLocalizationMappedArrowIso_comp adj₂ F G α n X]
  rfl

/-- **Second-stage property transport.** For an arrow-isomorphism invariant
predicate $P$ on morphisms of $B$, $ML((\mathrm R^n(RLα))_X)$ and
$ML((\mathrm R^n(RSMLα))_X)$ satisfy $P$ simultaneously.

**Hypotheses.** Abelian $C,E,D,B$, injective resolutions in $C$, additive
$F,G:C\to E$, $α:F\to G$, $n\ge0$, $X\in C$, and additive
$L:E\to D\dashv R$, $M:D\to B\dashv S$ with $L,M$ left exact and $R,S$ fully faithful.

**Source.** The canonical second-stage Arrow isomorphism.

Source: derived here. -/
theorem rightDerived_localization_second_property_iff
    (P : MorphismProperty B) [P.RespectsIso] (α : F ⟶ G) (n : ℕ) (X : C) :
    P ((L ⋙ M).map
      ((NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n).app X)) ↔
      P ((L ⋙ M).map
        ((NatTrans.rightDerived (whiskerRight α ((L ⋙ M) ⋙ (S ⋙ R))) n).app X)) := by
  exact P.arrow_mk_iso_iff
    (adj₁.rightDerivedLocalizationSecondArrowIso adj₂ F G α n X)

/-- **Two-stage property transport.** For an arrow-isomorphism invariant
predicate $P$ on morphisms of $B$, $ML((\mathrm R^nα)_X)$ satisfies $P$ iff
$ML((\mathrm R^n(RSMLα))_X)$ does.

**Hypotheses.** Abelian $C,E,D,B$, injective resolutions in $C$, additive
$F,G:C\to E$, $α:F\to G$, $n\ge0$, $X\in C$, and additive
$L:E\to D\dashv R$, $M:D\to B\dashv S$ with $L,M$ left exact and $R,S$ fully faithful.

**Source.** Successive transport through the two actual unit Arrow maps.

Source: derived here. -/
theorem rightDerived_localization_two_stage_property_iff
    (P : MorphismProperty B) [P.RespectsIso] (α : F ⟶ G) (n : ℕ) (X : C) :
    P ((L ⋙ M).map ((NatTrans.rightDerived α n).app X)) ↔
      P ((L ⋙ M).map
        ((NatTrans.rightDerived (whiskerRight α ((L ⋙ M) ⋙ (S ⋙ R))) n).app X)) := by
  exact (adj₁.rightDerived_localization_mapped_coefficient_property_iff
    F G M P α n X).trans
      (adj₁.rightDerived_localization_second_property_iff adj₂ F G P α n X)

end CategoryTheory.Adjunction
