/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactFunctorModelComparisonExistence

/-!
# Actual comparison data for exact functor mixed-class transport

The supplied source and target resolutions are retained together with
actual comparison chain maps and their native augmentation homotopies.
Every supplied target projective/injective pair admits such data through
the existing augmentation bijections. No image-object preservation is
required.

This record contains only the comparison data. Its actual class map and
native Ext reader reuse the already constructed functor transport.
Different comparison choices give the same target mixed class.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory

universe u v u' v' w w'

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y : C} (P : ProjectiveResolution X) (I : InjectiveResolution Y)
  (Q : ProjectiveResolution (F.obj X)) (J : InjectiveResolution (F.obj Y))

/-- Actual source/target model comparisons and original augmentation homotopies for F. -/
structure ExactFunctorMixedComparison where
  /-- The actual comparison into the functor image of the projective model. -/
  projectiveMap :
    Q.cochainComplex ⟶ (F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex
  /-- The actual comparison from the functor image of the injective model. -/
  injectiveMap :
    (F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex ⟶ J.cochainComplex
  /-- The original source augmentation commutes up to native homotopy. -/
  projectiveHomotopy : Homotopy (projectiveMap ≫ F.imageProjectiveAugmentation P) Q.π'
  /-- The original coefficient augmentation commutes up to native homotopy. -/
  injectiveHomotopy : Homotopy (F.imageInjectiveAugmentation I ≫ injectiveMap) J.ι'

namespace ExactFunctorMixedComparison

variable {F P I Q J}

/-- The original comparison data gives its actual additive target mixed-class map. -/
def mapClass (c : ExactFunctorMixedComparison F P I Q J) (n : ℕ) :
    CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ) →+
      CohomologyClass Q.cochainComplex J.cochainComplex (n : ℤ) :=
  F.mapMixedClass P I Q J n c.projectiveMap c.injectiveMap

/-- Every supplied target pair admits actual comparison data; no image preservation is needed. -/
theorem nonempty [HasExt.{w'} D] : Nonempty (ExactFunctorMixedComparison F P I Q J) := by
  obtain ⟨φ, ⟨hφ⟩⟩ := F.exists_image_projective_comparison P Q (𝟙 (F.obj X))
  obtain ⟨ψ, ⟨hψ⟩⟩ := F.exists_image_injective_comparison I J (𝟙 (F.obj Y))
  have hp : Homotopy (φ ≫ F.imageProjectiveAugmentation P) Q.π' := by
    simpa only [Functor.map_id, Category.comp_id] using hφ
  have hi : Homotopy (F.imageInjectiveAugmentation I ≫ ψ) J.ι' := by
    simpa only [Functor.map_id, Category.id_comp] using hψ
  exact ⟨⟨φ, ψ, hp, hi⟩⟩

variable [HasExt.{w} C] [HasExt.{w'} D]

/-- The original comparison data reads exactly the existing native exact-functor Ext map. -/
theorem mapClass_ext_read (c : ExactFunctorMixedComparison F P I Q J) (n : ℕ)
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    ProjectiveResolution.mixedExtClass Q J n (c.mapClass n z) =
      (ProjectiveResolution.mixedExtClass P I n z).mapExactFunctor F :=
  F.mapMixedClass_ext_read_identity P I Q J n c.projectiveMap c.injectiveMap
    c.projectiveHomotopy c.injectiveHomotopy z

/-- Different actual functor comparison choices retain the same original target mixed class. -/
theorem mapClass_independent (c c' : ExactFunctorMixedComparison F P I Q J) (n : ℕ)
    (z : CohomologyClass P.cochainComplex I.cochainComplex (n : ℤ)) :
    c.mapClass n z = c'.mapClass n z := by
  apply ProjectiveResolution.mixedExtClass_injective Q J n
  rw [mapClass_ext_read, mapClass_ext_read]

end ExactFunctorMixedComparison

end CategoryTheory
