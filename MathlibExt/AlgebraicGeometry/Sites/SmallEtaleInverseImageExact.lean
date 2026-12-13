/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleGeometricPointsCommonUniverse
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtalePointPullback
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Exactness of inverse image at the common abelian coefficient universe

The geometric stalks jointly reflect isomorphisms. Their initially-small
neighborhood categories give exact stalk functors at `max u w`. The stalk
comparison obtained from the inverse-image/skyscraper adjunctions
then proves that inverse image preserves finite limits. Finite colimits
are preserved by its left adjoint structure.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.DerivedSections

/-- Send an abelian sheaf on `X` to its `Discrete X`-indexed family of
stalks at the canonical residue-field geometric points, valued in
`AddCommGrpCat.{max u w}`. -/
def smallEtaleCoefficientStalkFamily.{w} (X : Scheme.{u}) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w} ⥤
      Discrete X ⥤ AddCommGrpCat.{max u w} :=
  (Discrete.functor (fun x : X ↦
    (smallEtaleGeometricPointCommon.{u, w}
      (smallEtaleCanonicalGeometricMorphism X x)).sheafFiber
      (A := AddCommGrpCat.{max u w}))).flip

instance smallEtaleCoefficientStalkFamily_preservesFiniteLimits.{w} (X : Scheme.{u}) :
    PreservesFiniteLimits (smallEtaleCoefficientStalkFamily.{u, w} X) := by
  apply preservesFiniteLimits_of_evaluation
  rintro ⟨x⟩
  change PreservesFiniteLimits
    ((smallEtaleGeometricPointCommon.{u, w}
      (smallEtaleCanonicalGeometricMorphism X x)).sheafFiber
      (A := AddCommGrpCat.{max u w}))
  infer_instance

/-- The geometric stalk family reflects isomorphisms in the full abelian
sheaf category, at the same coefficient universe. -/
instance smallEtaleCoefficientStalkFamily_reflectsIsomorphisms.{w} (X : Scheme.{u}) :
    (smallEtaleCoefficientStalkFamily.{u, w} X).ReflectsIsomorphisms := by
  let P := smallEtaleCanonicalGeometricPointsCommon.{u, w} X
  have hP : P.IsConservativeFamilyOfPoints :=
    smallEtaleCanonicalGeometricPointsCommon_conservative.{u, w} X
  refine ⟨fun {F G} a ha ↦ ?_⟩
  have : IsIso ((smallEtaleCoefficientStalkFamily.{u, w} X).map a) := ha
  have : ∀ p : P.FullSubcategory,
      IsIso ((p.obj.sheafFiber (A := AddCommGrpCat.{max u w})).map a) := by
    intro p
    obtain ⟨x, hx⟩ := (ObjectProperty.ofObj_iff
      (fun x : X ↦ smallEtaleGeometricPointCommon.{u, w}
        (smallEtaleCanonicalGeometricMorphism X x)) p.obj).mp p.property
    rw [← hx]
    change IsIso (((CategoryTheory.evaluation (Discrete X) AddCommGrpCat.{max u w}).obj ⟨x⟩).map
      ((smallEtaleCoefficientStalkFamily.{u, w} X).map a))
    infer_instance
  exact (hP.jointlyReflectIsomorphisms AddCommGrpCat.{max u w}).isIso a

/-- Inverse image followed by the geometric stalk family preserves finite
limits, because each component is the stalk at the image geometric point. -/
instance smallEtaleInverseImage_comp_stalkFamily_preservesFiniteLimits.{w}
    {X Y : Scheme.{u}} (f : X ⟶ Y) :
    PreservesFiniteLimits
      (smallEtaleInverseImageAbelian.{u, w} f ⋙ smallEtaleCoefficientStalkFamily.{u, w} X) := by
  apply preservesFiniteLimits_of_evaluation
  rintro ⟨x⟩
  change PreservesFiniteLimits
    (smallEtaleInverseImageAbelian.{u, w} f ⋙
      (smallEtaleGeometricPointCommon.{u, w}
        (smallEtaleCanonicalGeometricMorphism X x)).sheafFiber
        (A := AddCommGrpCat.{max u w}))
  exact preservesFiniteLimits_of_natIso
    (smallEtaleInverseImageStalkIso.{u, w} f
      (smallEtaleCanonicalGeometricMorphism X x)).symm

/-- Inverse image of abelian sheaves on the small étale site preserves
finite limits, as detected by the geometric stalks. -/
instance smallEtaleInverseImageAbelian_preservesFiniteLimits.{w}
    {X Y : Scheme.{u}} (f : X ⟶ Y) :
    PreservesFiniteLimits (smallEtaleInverseImageAbelian.{u, w} f) := by
  have : ReflectsFiniteLimits (smallEtaleCoefficientStalkFamily.{u, w} X) :=
    reflectsFiniteLimits_of_reflectsIsomorphisms (smallEtaleCoefficientStalkFamily.{u, w} X)
  exact preservesFiniteLimits_of_reflects_of_preserves
    (smallEtaleInverseImageAbelian.{u, w} f) (smallEtaleCoefficientStalkFamily.{u, w} X)

/-- For `f : X ⟶ Y`, inverse image of abelian sheaves with coefficients
in `AddCommGrpCat.{max u w}` preserves finite limits and finite colimits. -/
theorem smallEtaleInverseImageAbelian_exact.{w} {X Y : Scheme.{u}} (f : X ⟶ Y) :
    exactFunctor
      (Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w})
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w})
      (smallEtaleInverseImageAbelian.{u, w} f) :=
  (exactFunctor_iff _).2 ⟨inferInstance, inferInstance⟩

end AlgebraicGeometry.Scheme.DerivedSections
