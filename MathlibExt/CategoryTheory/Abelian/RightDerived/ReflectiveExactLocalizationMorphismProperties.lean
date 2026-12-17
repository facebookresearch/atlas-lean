/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Basic
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ReflectiveExactLocalizationNaturality

/-!
# Morphism properties under derived reflective localization

Let $L:E\to D\dashv R$ be an additive left exact reflector with additive
fully faithful right adjoint. For additive $F,G:C\to E$ and $α:F\to G$,
its localized derived unit square identifies the arrows
$L\mathrm R^nα$ and $L\mathrm R^n(RLα)$.

Any further functor $V:D\to B$ preserves the endpoint isomorphisms. Thus the
identified arrows have the same value under every predicate on morphisms that
respects isomorphisms of arrows, both at each object and in the functor category.

**Hypotheses.** $C,E,D$ are abelian, $C$ has injective resolutions, and $B$ is
a category. The further functor $V$ is arbitrary.

**Source.** Adjunction-unit naturality and invariance of morphism properties
under isomorphism of source and target arrows.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits CategoryTheory.Functor

universe uC vC uE vE uD vD uB vB

namespace CategoryTheory.Adjunction

variable {E : Type uE} [Category.{vE} E] [Abelian E]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {B : Type uB} [Category.{vB} B]
  {L : E ⥤ D} {R : D ⥤ E}
  [L.Additive] [R.Additive] [PreservesFiniteLimits L]
  [R.Full] [R.Faithful] (adj : L ⊣ R)

include adj

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasInjectiveResolutions C]
  (F G : C ⥤ E) [F.Additive] [G.Additive]

/-- **Pointwise unit Arrow isomorphism.** For $α:F\to G$, $n\ge0$, and
$X\in C$, the arrows $(VL)((\mathrm R^nα)_X)$ and
$(VL)((\mathrm R^n(RLα))_X)$ are canonically isomorphic.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
$F,G:C\to E$, $L:E\to D\dashv R$; $L$ left exact and $R$ fully faithful.
The category $B$ and functor $V:D\to B$ are arbitrary.

**Source.** The unit coefficient square with endpoint unit isomorphisms,
followed by $V$.

Source: derived here. -/
def rightDerivedLocalizationMappedArrowIso
    (V : D ⥤ B) (α : F ⟶ G) (n : ℕ) (X : C) :
    Arrow.mk ((L ⋙ V).map ((NatTrans.rightDerived α n).app X)) ≅
      Arrow.mk ((L ⋙ V).map
        ((NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n).app X)) := by
  refine Arrow.isoMk
    (V.mapIso ((adj.rightDerivedLocalizationUnitIso F n).app X))
    (V.mapIso ((adj.rightDerivedLocalizationUnitIso G n).app X)) ?_
  change V.map (L.map ((NatTrans.rightDerived (whiskerLeft F adj.unit) n).app X)) ≫
      V.map (L.map ((NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n).app X)) =
    V.map (L.map ((NatTrans.rightDerived α n).app X)) ≫
      V.map (L.map ((NatTrans.rightDerived (whiskerLeft G adj.unit) n).app X))
  rw [← V.map_comp, ← V.map_comp]
  exact congrArg (fun f => V.map f)
    (adj.rightDerived_localization_unit_naturality_app F G α n X)

/-- **Source endpoint of the pointwise Arrow comparison.** It is
$(VL)((\mathrm R^nη_F)_X)$, where $η_F:F\to RLF$ is the coefficient unit.

**Hypotheses.** Abelian $C,E,D$, injective resolutions in $C$, additive
$F,G:C\to E$ and $L\dashv R$ with $L$ left exact and $R$ fully faithful;
$V:D\to B$ is arbitrary, $α:F\to G$, $n\ge0$, $X\in C$.

**Source.** The defining source endpoint isomorphism.

Source: derived here. -/
@[simp]
theorem rightDerivedLocalizationMappedArrowIso_hom_left
    (V : D ⥤ B) (α : F ⟶ G) (n : ℕ) (X : C) :
    (adj.rightDerivedLocalizationMappedArrowIso F G V α n X).hom.left =
      (L ⋙ V).map
        ((NatTrans.rightDerived (whiskerLeft F adj.unit) n).app X) := rfl

/-- **Target endpoint of the pointwise Arrow comparison.** It is
$(VL)((\mathrm R^nη_G)_X)$, where $η_G:G\to RLG$ is the coefficient unit.

**Hypotheses.** Abelian $C,E,D$, injective resolutions in $C$, additive
$F,G:C\to E$ and $L\dashv R$ with $L$ left exact and $R$ fully faithful;
$V:D\to B$ is arbitrary, $α:F\to G$, $n\ge0$, $X\in C$.

**Source.** The defining target endpoint isomorphism.

Source: derived here. -/
@[simp]
theorem rightDerivedLocalizationMappedArrowIso_hom_right
    (V : D ⥤ B) (α : F ⟶ G) (n : ℕ) (X : C) :
    (adj.rightDerivedLocalizationMappedArrowIso F G V α n X).hom.right =
      (L ⋙ V).map
        ((NatTrans.rightDerived (whiskerLeft G adj.unit) n).app X) := rfl

/-- **Pointwise morphism-property transport.** For any predicate $P$ on
morphisms of $B$ invariant under arrow isomorphism,
$P((VL)((\mathrm R^nα)_X))$ holds iff
$P((VL)((\mathrm R^n(RLα))_X))$ holds.

**Hypotheses.** Abelian $C,E,D$, injective resolutions in $C$, additive
$F,G:C\to E$ and $L\dashv R$ with $L$ left exact and $R$ fully faithful;
$V:D\to B$ arbitrary, $α:F\to G$, $n\ge0$, $X\in C$.

**Source.** Invariance of $P$ under the canonical unit Arrow isomorphism.

Source: derived here. -/
theorem rightDerived_localization_mapped_coefficient_property_iff
    (V : D ⥤ B) (P : MorphismProperty B) [P.RespectsIso]
    (α : F ⟶ G) (n : ℕ) (X : C) :
    P ((L ⋙ V).map ((NatTrans.rightDerived α n).app X)) ↔
      P ((L ⋙ V).map
        ((NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n).app X)) := by
  exact P.arrow_mk_iso_iff
    (adj.rightDerivedLocalizationMappedArrowIso F G V α n X)

/-- **Functor-category unit Arrow isomorphism.** For $α:F\to G$ and
$n\ge0$, the transformations $VL\mathrm R^nα$ and
$VL\mathrm R^n(RLα)$ are canonically isomorphic arrows of the functor category
$C\to B$.

**Hypotheses.** Abelian $C,E,D$, injective resolutions in $C$, additive
$F,G:C\to E$ and $L\dashv R$ with $L$ left exact and $R$ fully faithful;
$B$ is a category and $V:D\to B$ arbitrary.

**Source.** The unit coefficient square and endpoint unit isomorphisms,
postcomposed with $V$.

Source: derived here. -/
def rightDerivedLocalizationMappedCoefficientArrowIso
    (V : D ⥤ B) (α : F ⟶ G) (n : ℕ) :
    Arrow.mk (whiskerRight (NatTrans.rightDerived α n) (L ⋙ V)) ≅
      Arrow.mk
        (whiskerRight (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n) (L ⋙ V)) := by
  refine Arrow.isoMk
    (isoWhiskerRight (adj.rightDerivedLocalizationUnitIso F n) V)
    (isoWhiskerRight (adj.rightDerivedLocalizationUnitIso G n) V) ?_
  apply NatTrans.ext'
  funext X
  change V.map (L.map ((NatTrans.rightDerived (whiskerLeft F adj.unit) n).app X)) ≫
      V.map (L.map ((NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n).app X)) =
    V.map (L.map ((NatTrans.rightDerived α n).app X)) ≫
      V.map (L.map ((NatTrans.rightDerived (whiskerLeft G adj.unit) n).app X))
  rw [← V.map_comp, ← V.map_comp]
  exact congrArg (fun f => V.map f)
    (adj.rightDerived_localization_unit_naturality_app F G α n X)

/-- **Source endpoint transformation.** The functor-category Arrow comparison
has source component $VL\mathrm R^nη_F$, with coefficient unit
$η_F:F\to RLF$.

**Hypotheses.** Abelian $C,E,D$, injective resolutions in $C$, additive
$F,G:C\to E$ and $L\dashv R$ with $L$ left exact and $R$ fully faithful;
$V:D\to B$ arbitrary, $α:F\to G$, $n\ge0$.

**Source.** The defining source endpoint isomorphism.

Source: derived here. -/
@[simp]
theorem rightDerivedLocalizationMappedCoefficientArrowIso_hom_left
    (V : D ⥤ B) (α : F ⟶ G) (n : ℕ) :
    (adj.rightDerivedLocalizationMappedCoefficientArrowIso F G V α n).hom.left =
      whiskerRight (NatTrans.rightDerived (whiskerLeft F adj.unit) n) (L ⋙ V) := rfl

/-- **Target endpoint transformation.** The functor-category Arrow comparison
has target component $VL\mathrm R^nη_G$, with coefficient unit
$η_G:G\to RLG$.

**Hypotheses.** Abelian $C,E,D$, injective resolutions in $C$, additive
$F,G:C\to E$ and $L\dashv R$ with $L$ left exact and $R$ fully faithful;
$V:D\to B$ arbitrary, $α:F\to G$, $n\ge0$.

**Source.** The defining target endpoint isomorphism.

Source: derived here. -/
@[simp]
theorem rightDerivedLocalizationMappedCoefficientArrowIso_hom_right
    (V : D ⥤ B) (α : F ⟶ G) (n : ℕ) :
    (adj.rightDerivedLocalizationMappedCoefficientArrowIso F G V α n).hom.right =
      whiskerRight (NatTrans.rightDerived (whiskerLeft G adj.unit) n) (L ⋙ V) := rfl

/-- **Transformation-property transport.** For every arrow-isomorphism
invariant predicate $P$ on morphisms of the functor category $C\to B$,
$P(VL\mathrm R^nα)$ holds iff $P(VL\mathrm R^n(RLα))$ holds.

**Hypotheses.** Abelian $C,E,D$, injective resolutions in $C$, additive
$F,G:C\to E$ and $L\dashv R$ with $L$ left exact and $R$ fully faithful;
$V:D\to B$ arbitrary, $α:F\to G$, $n\ge0$.

**Source.** Invariance under the functor-category unit Arrow isomorphism.

Source: derived here. -/
theorem rightDerived_localization_mapped_transformation_property_iff
    (V : D ⥤ B) (P : MorphismProperty (C ⥤ B)) [P.RespectsIso]
    (α : F ⟶ G) (n : ℕ) :
    P (whiskerRight (NatTrans.rightDerived α n) (L ⋙ V)) ↔
      P (whiskerRight
        (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n) (L ⋙ V)) := by
  exact P.arrow_mk_iso_iff
    (adj.rightDerivedLocalizationMappedCoefficientArrowIso F G V α n)

end CategoryTheory.Adjunction
