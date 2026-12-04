/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleBaseChange
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleCoefficientSections
public import MathlibExt.CategoryTheory.Sites.PullbackConstantComparison
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Coseparator
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Inverse image of abelian sheaves on small étale sites

The limit-preserving direct image has a left adjoint by the native special
adjoint functor theorem. The Grothendieck sheaf category supplies completeness,
smallness and a coseparator at the coefficient universe `max u w`. This
construction does not require a larger-universe Kan extension of every
presheaf. The actual adjunction then gives its constant-sheaf comparison and
the induced map on global sections.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.DerivedSections

/-- Direct image of abelian sheaves along a scheme morphism, at the common
coefficient universe. -/
def smallEtaleDirectImageAbelian.{w} {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w} ⥤
      Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w} :=
  (smallEtaleBaseChange f).sheafPushforwardContinuous AddCommGrpCat.{max u w}
    Y.smallEtaleTopology X.smallEtaleTopology

/-- Direct image preserves limits because its underlying presheaf functor is
precomposition and the sheaf-to-presheaf functor reflects limits. -/
instance smallEtaleDirectImageAbelian_preservesLimits.{w} {X Y : Scheme.{u}} (f : X ⟶ Y) :
    PreservesLimitsOfSize.{max u w, max u w} (smallEtaleDirectImageAbelian.{u, w} f) := by
  let R := smallEtaleDirectImageAbelian.{u, w} f
  let U := sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{max u w}
  letI : PreservesLimitsOfSize.{max u w, max u w} (R ⋙ U) :=
    preservesLimits_of_natIso
      ((smallEtaleBaseChange f).sheafPushforwardContinuousCompSheafToPresheafIso
        AddCommGrpCat.{max u w} Y.smallEtaleTopology X.smallEtaleTopology).symm
  exact preservesLimits_of_reflects_of_preserves R U

/-- Inverse image exists at the same coefficient universe, by the native
special adjoint functor theorem applied to the Grothendieck sheaf category. -/
instance smallEtaleDirectImageAbelian_isRightAdjoint.{w} {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (smallEtaleDirectImageAbelian.{u, w} f).IsRightAdjoint := by
  let C := Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w}
  let D := Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}
  letI : LocallySmall.{max u w} C := inferInstance
  letI : LocallySmall.{max u w} D := inferInstance
  letI : HasLimitsOfSize.{max u w, max u w} D := inferInstance
  letI : WellPowered.{max u w} D := inferInstance
  letI : HasCoseparator D := inferInstance
  exact isRightAdjoint_of_preservesLimits_of_isCoseparating
    (isCoseparator_coseparator D) (smallEtaleDirectImageAbelian.{u, w} f)

/-- The chosen inverse image is the native left adjoint of the actual
small-étale direct image. -/
def smallEtaleInverseImageAbelian.{w} {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w} ⥤
      Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w} :=
  (smallEtaleDirectImageAbelian.{u, w} f).leftAdjoint

/-- The actual inverse-image/direct-image adjunction. -/
def smallEtaleInverseImageAbelianAdj.{w} {X Y : Scheme.{u}} (f : X ⟶ Y) :
    smallEtaleInverseImageAbelian.{u, w} f ⊣ smallEtaleDirectImageAbelian.{u, w} f :=
  Adjunction.ofIsRightAdjoint (smallEtaleDirectImageAbelian.{u, w} f)

instance smallEtaleInverseImageAbelian_isLeftAdjoint.{w} {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (smallEtaleInverseImageAbelian.{u, w} f).IsLeftAdjoint :=
  (smallEtaleInverseImageAbelianAdj.{u, w} f).isLeftAdjoint

instance smallEtaleInverseImageAbelian_preservesFiniteColimits.{w}
    {X Y : Scheme.{u}} (f : X ⟶ Y) :
    PreservesFiniteColimits (smallEtaleInverseImageAbelian.{u, w} f) := inferInstance

instance smallEtaleInverseImageAbelian_additive.{w} {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (smallEtaleInverseImageAbelian.{u, w} f).Additive := by
  apply preservesFiniteColimits_le_additiveFunctor
    (Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w})
    (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w})
    (smallEtaleInverseImageAbelian.{u, w} f)
  exact (ObjectProperty.preservesFiniteColimits_iff _).2 inferInstance

/-- Inverse image carries constant sheaves to constant sheaves, using the
actual identity étale terminal object and the native adjunction comparison. -/
def smallEtaleInverseImageConstantIso.{w} {X Y : Scheme.{u}} (f : X ⟶ Y) :
    constantSheaf Y.smallEtaleTopology AddCommGrpCat.{max u w} ⋙
        smallEtaleInverseImageAbelian.{u, w} f ≅
      constantSheaf X.smallEtaleTopology AddCommGrpCat.{max u w} :=
  Functor.sheafPullbackConstantIso (smallEtaleBaseChange f) AddCommGrpCat.{max u w}
    Y.smallEtaleTopology X.smallEtaleTopology (smallEtaleInverseImageAbelian.{u, w} f)
    (smallEtaleInverseImageAbelianAdj.{u, w} f)
    (MorphismProperty.Over.mkIdTerminal (@AlgebraicGeometry.Etale.{u}) Y)

/-- The raw restriction map on global sections induced by the actual
inverse-image adjunction and its constant-sheaf comparison. -/
def smallEtaleGlobalSectionsPullback.{w} {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Sheaf.Γ Y.smallEtaleTopology AddCommGrpCat.{max u w} ⟶
      smallEtaleInverseImageAbelian.{u, w} f ⋙
        Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w} :=
  Functor.sheafPullbackGlobalSectionsMap (smallEtaleBaseChange f) AddCommGrpCat.{max u w}
    Y.smallEtaleTopology X.smallEtaleTopology (smallEtaleInverseImageAbelian.{u, w} f)
    (smallEtaleInverseImageAbelianAdj.{u, w} f)
    (MorphismProperty.Over.mkIdTerminal (@AlgebraicGeometry.Etale.{u}) Y)

end AlgebraicGeometry.Scheme.DerivedSections
