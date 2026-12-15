/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactAdjunctionMixedInverse

/-!
# Actual paired unit/counit comparisons of mixed adjunction models

An exact additive adjunction F⊣G has an actual unit-side chain comparison
from the D-models to the C-models and an actual counit-side comparison
back to the D-models. Every supplied projective/injective pair on both
sides admits these maps and their original augmentation homotopies.

The record retains only those original maps and homotopies. Its two
additive class maps read the existing native adjunction Ext equivalence
and its inverse. No equality between the chosen chain maps, preservation
of resolved objects, or new equivalence/resolution factory is imposed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory

universe u v u' v' w w'

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (adj : F ⊣ G) {X : C} {Y : D}
  (P : ProjectiveResolution (F.obj X)) (I : InjectiveResolution Y)
  (Q : ProjectiveResolution X) (J : InjectiveResolution (G.obj Y))

/-- Original chain maps and augmentation homotopies for both legs of the exact adjunction. -/
structure ExactAdjunctionMixedPair where
  /-- The actual G-image projective comparison on the unit side. -/
  sourceProjectiveMap :
    Q.cochainComplex ⟶ (G.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex
  /-- The actual G-image injective comparison on the unit side. -/
  sourceInjectiveMap :
    (G.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex
  /-- The actual F-image projective comparison on the counit side. -/
  targetProjectiveMap :
    P.cochainComplex ⟶ (F.mapHomologicalComplex (.up ℤ)).obj Q.cochainComplex
  /-- The actual F-image injective comparison on the counit side. -/
  targetInjectiveMap :
    (F.mapHomologicalComplex (.up ℤ)).obj J.cochainComplex ⟶ I.cochainComplex
  /-- The original source unit square commutes up to native homotopy. -/
  sourceProjectiveHomotopy : Homotopy
    (sourceProjectiveMap ≫ G.imageProjectiveAugmentation P)
    (Q.π' ≫ (singleFunctor C 0).map (adj.unit.app X))
  /-- The original source coefficient square commutes up to native homotopy. -/
  sourceInjectiveHomotopy : Homotopy
    (G.imageInjectiveAugmentation I ≫ sourceInjectiveMap) J.ι'
  /-- The original target source square commutes up to native homotopy. -/
  targetProjectiveHomotopy : Homotopy
    (targetProjectiveMap ≫ F.imageProjectiveAugmentation Q) P.π'
  /-- The original target counit square commutes up to native homotopy. -/
  targetInjectiveHomotopy : Homotopy
    (F.imageInjectiveAugmentation J ≫ targetInjectiveMap)
    ((singleFunctor D 0).map (adj.counit.app Y) ≫ I.ι')

namespace ExactAdjunctionMixedPair

variable {adj P I Q J}

/-- The actual unit-side additive mixed-class map. -/
def toSource (c : ExactAdjunctionMixedPair adj P I Q J) (n : ℕ) :
    CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ) →+
      CohomologyClass Q.cochainComplex J.cochainComplex (n : ℤ) :=
  G.mapMixedClass P I Q J n c.sourceProjectiveMap c.sourceInjectiveMap

/-- The actual counit-side additive mixed-class map. -/
def toTarget (c : ExactAdjunctionMixedPair adj P I Q J) (n : ℕ) :
    CohomologyClass Q.cochainComplex J.cochainComplex (n : ℤ) →+
      CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ) :=
  F.mapMixedClass Q J P I n c.targetProjectiveMap c.targetInjectiveMap

/-- All supplied models have actual comparison maps on both sides of the adjunction. -/
theorem nonempty [HasExt.{w} C] [HasExt.{w'} D] :
    Nonempty (ExactAdjunctionMixedPair adj P I Q J) := by
  obtain ⟨a, ⟨ha⟩⟩ := G.exists_image_projective_comparison P Q (adj.unit.app X)
  obtain ⟨b, ⟨hb⟩⟩ := G.exists_image_injective_comparison I J (𝟙 (G.obj Y))
  obtain ⟨a', ⟨ha'⟩⟩ := F.exists_image_projective_comparison Q P (𝟙 (F.obj X))
  obtain ⟨b', ⟨hb'⟩⟩ := F.exists_image_injective_comparison J I (adj.counit.app Y)
  have hs : Homotopy (G.imageInjectiveAugmentation I ≫ b) J.ι' := by
    simpa only [Functor.map_id, Category.id_comp] using hb
  have ht : Homotopy (a' ≫ F.imageProjectiveAugmentation Q) P.π' := by
    simpa only [Functor.map_id, Category.comp_id] using ha'
  exact ⟨⟨a, b, a', b', ha, hs, ht, hb'⟩⟩

variable [HasExt.{w} C] [HasExt.{w'} D]

/-- The unit-side class map has the original native adjunction Ext reader. -/
theorem toSource_ext_read (c : ExactAdjunctionMixedPair adj P I Q J) (n : ℕ)
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    ProjectiveResolution.mixedExtClass Q J n (c.toSource n z) =
      adj.extEquiv (ProjectiveResolution.mixedExtClass P I n z) :=
  adj.mapMixedClass_extEquiv P I Q J n c.sourceProjectiveMap c.sourceInjectiveMap
    c.sourceProjectiveHomotopy c.sourceInjectiveHomotopy z

/-- The counit-side class map has the original inverse native adjunction Ext reader. -/
theorem toTarget_ext_read (c : ExactAdjunctionMixedPair adj P I Q J) (n : ℕ)
    (z : CohomologyClass Q.cochainComplex J.cochainComplex (n : ℤ)) :
    ProjectiveResolution.mixedExtClass P I n (c.toTarget n z) =
      adj.extEquiv.symm (ProjectiveResolution.mixedExtClass Q J n z) :=
  adj.mapMixedClass_extEquiv_symm Q J P I n c.targetProjectiveMap c.targetInjectiveMap
    c.targetProjectiveHomotopy c.targetInjectiveHomotopy z

end ExactAdjunctionMixedPair

end CategoryTheory
