/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.KInjective.HomotopyResolution
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives
public import Mathlib.CategoryTheory.Localization.Equivalence

/-!
# Derivability through K-injective homotopy models

The inclusion of K-injective homotopy models defines a right derivability
structure for quasi-isomorphisms. Quasi-isomorphisms between these models are
isomorphisms, so every homotopy functor derives through the structure. Restricting
localization to the model category gives an equivalence with the derived category.

## References

* N. Spaltenstein, *Resolutions of unbounded complexes*, Compositio Math. 65 (1988).
* C. Serpé, *Resolution of unbounded complexes in Grothendieck categories*,
  J. Pure Appl. Algebra 177 (2003), 103–112.
* Mathlib's localization derivability structures and K-injective homotopy categories.
-/

@[expose] public section

noncomputable section

universe wD w vH uH v u

open CategoryTheory CategoryTheory.Limits

namespace HomotopyCategory.KInjectiveResolution

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- Homotopy quasi-isomorphisms satisfy two out of three, termwise under every
cohomology functor. -/
instance weakEquivalences_hasTwoOutOfThree :
    (weakEquivalences C).HasTwoOutOfThreeProperty where
  toIsStableUnderComposition := inferInstance
  of_postcomp f g hg hfg := by
    intro n
    exact (MorphismProperty.isomorphisms C).of_postcomp
      ((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n).map f)
      ((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n).map g)
      (hg n) (by simpa only [Functor.map_comp] using hfg n)
  of_precomp f g hf hfg := by
    intro n
    exact (MorphismProperty.isomorphisms C).of_precomp
      ((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n).map f)
      ((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n).map g)
      (hf n) (by simpa only [Functor.map_comp] using hfg n)

/-- A quasi-isomorphism between K-injective homotopy models is an isomorphism.
Both inverse equations are from locality. -/
theorem isIso_of_weakMap {I J : Model C} (f : I ⟶ J)
    (hf : (weakEquivalences C).inverseImage (inclusion C) f) : IsIso f := by
  change weakEquivalences C f.hom at hf
  obtain ⟨g, hfg⟩ := (model_isLocal C I f.hom hf).surjective (𝟙 I.obj)
  have hgf : g ≫ f.hom = 𝟙 J.obj := by
    apply (model_isLocal C J f.hom hf).injective
    calc
      f.hom ≫ (g ≫ f.hom) = (f.hom ≫ g) ≫ f.hom :=
        (Category.assoc _ _ _).symm
      _ = (𝟙 I.obj) ≫ f.hom := congrArg (fun h => h ≫ f.hom) hfg
      _ = f.hom := Category.id_comp _
      _ = f.hom ≫ 𝟙 J.obj := (Category.comp_id _).symm
  let e : I.obj ≅ J.obj := {
    hom := f.hom
    inv := g
    hom_inv_id := hfg
    inv_hom_id := hgf }
  letI : IsIso f.hom := e.isIso_hom
  exact (ObjectProperty.isIso_hom_iff f).1 inferInstance

/-- The weak maps induced on the full K-injective subcategory are exactly
isomorphisms. -/
theorem inverseImage_weakEquivalences :
    (weakEquivalences C).inverseImage (inclusion C) =
      MorphismProperty.isomorphisms (Model C) := by
  ext I J f
  constructor
  · exact isIso_of_weakMap C f
  · intro hf
    letI : IsIso f := hf
    intro n
    infer_instance

/-- Every functor on the homotopy category inverts weak maps after restriction
to K-injective models. -/
theorem derives {H : Type uH} [Category.{vH} H]
    (F : HomotopyCategory C (ComplexShape.up ℤ) ⥤ H) :
    (localizer C).Derives F := by
  intro I J f hf
  letI : IsIso f := isIso_of_weakMap C f hf
  change IsIso (F.map ((inclusion C).map f))
  infer_instance

variable [IsGrothendieckAbelian.{w} C]

/-- The functorial homotopy resolutions give a right derivability
structure for the induced K-injective localizer. -/
theorem isRightDerivabilityStructure :
    (localizer C).IsRightDerivabilityStructure :=
  (localizer C).isRightDerivabilityStructure_of_functorial_resolutions
    (unit C) (unit_mem C) rfl

instance : (localizer C).IsRightDerivabilityStructure :=
  isRightDerivabilityStructure C

instance : (localizer C).arrow.HasRightResolutions :=
  (localizer C).hasRightResolutions_arrow_of_functorial_resolutions
    (unit C) (unit_mem C)

/-- Every homotopy functor has a pointwise right-derived functor for
quasi-isomorphisms, obtained through the K-injective models. -/
theorem hasPointwiseRightDerivedFunctor {H : Type uH} [Category.{vH} H]
    (F : HomotopyCategory C (ComplexShape.up ℤ) ⥤ H) :
    F.HasPointwiseRightDerivedFunctor (weakEquivalences C) :=
  (derives C F).hasPointwiseRightDerivedFunctor

section DerivedCategory

variable [HasDerivedCategory.{wD} C]

/-- The localization functor restricted to K-injective models. -/
abbrev toDerived : Model C ⥤ DerivedCategory C :=
  inclusion C ⋙ DerivedCategory.Qh

/-- Localization is bijective on maps between K-injective homotopy models. -/
theorem toDerived_map_bijective (I J : Model C) :
    Function.Bijective ((toDerived C).map : (I ⟶ J) → _) := by
  have h := ObjectProperty.rightOrthogonal.map_bijective_of_isTriangulated
    (show (HomotopyCategory.subcategoryAcyclic C).rightOrthogonal J.obj from J.property)
    (show HomotopyCategory C (ComplexShape.up ℤ) ⥤ DerivedCategory C from
      DerivedCategory.Qh) I.obj
  exact h.comp (property C).fullyFaithfulι.homEquiv.bijective

/-- The restriction of localization to K-injective models is fully faithful. -/
def fullyFaithful_toDerived : (toDerived C).FullyFaithful where
  preimage {I J} f := Classical.choose ((toDerived_map_bijective C I J).surjective f)
  map_preimage {I J} f :=
    Classical.choose_spec ((toDerived_map_bijective C I J).surjective f)
  preimage_map {I J} f := by
    apply (toDerived_map_bijective C I J).injective
    exact Classical.choose_spec
      ((toDerived_map_bijective C I J).surjective ((toDerived C).map f))

instance : (toDerived C).Full := (fullyFaithful_toDerived C).full
instance : (toDerived C).Faithful := (fullyFaithful_toDerived C).faithful

/-- Every derived object is represented by a K-injective resolution. -/
instance : (toDerived C).EssSurj :=
  (localizer C).essSurj_of_hasRightResolutions
    (show HomotopyCategory C (ComplexShape.up ℤ) ⥤ DerivedCategory C from
      DerivedCategory.Qh)

instance : (toDerived C).IsEquivalence where

/-- The derived category is equivalent to the full K-injective homotopy
subcategory, using the restricted localization. -/
def equivalence : Model C ≌ DerivedCategory C :=
  (toDerived C).asEquivalence

end DerivedCategory

end HomotopyCategory.KInjectiveResolution
