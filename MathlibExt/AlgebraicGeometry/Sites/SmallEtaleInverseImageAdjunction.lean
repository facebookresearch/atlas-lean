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
public import Mathlib.CategoryTheory.Sites.Pullback

/-!
# Inverse image of abelian sheaves on small étale sites

The limit-preserving direct image has a left adjoint by the special
adjoint functor theorem. The Grothendieck sheaf category supplies completeness,
smallness and a coseparator at the coefficient universe `max u w`. This
construction does not require a larger-universe Kan extension of every
presheaf. The adjunction then gives its constant-sheaf comparison and
the induced map on global sections.

## References

* The Stacks Project, Section 59.36, Tags 03PZ, 03Q0 and 03Q1.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.DerivedSections

/-- For `f : X ⟶ Y`, direct image sends abelian sheaves on the small
étale site of `X` to abelian sheaves on the small étale site of `Y`. -/
abbrev smallEtaleDirectImageAbelian.{w} {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w} ⥤
      Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w} :=
  (smallEtaleBaseChange f).sheafPushforwardContinuous AddCommGrpCat.{max u w}
    Y.smallEtaleTopology X.smallEtaleTopology

/-- For `f : X ⟶ Y`, direct image of `AddCommGrpCat.{max u w}`-valued sheaves
preserves limits indexed by categories whose objects and morphisms lie
in universe `max u w`. -/
instance smallEtaleDirectImageAbelian_preservesLimits.{w} {X Y : Scheme.{u}} (f : X ⟶ Y) :
    PreservesLimitsOfSize.{max u w, max u w} (smallEtaleDirectImageAbelian.{u, w} f) := by
  let R := smallEtaleDirectImageAbelian.{u, w} f
  let U := sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{max u w}
  letI : PreservesLimitsOfSize.{max u w, max u w} (R ⋙ U) :=
    preservesLimits_of_natIso
      ((smallEtaleBaseChange f).sheafPushforwardContinuousCompSheafToPresheafIso
        AddCommGrpCat.{max u w} Y.smallEtaleTopology X.smallEtaleTopology).symm
  exact preservesLimits_of_reflects_of_preserves R U

/-- Direct image of abelian sheaves along `f : X ⟶ Y` has a left adjoint
at coefficient universe `max u w`. -/
instance smallEtaleDirectImageAbelian_isRightAdjoint.{w} {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ((smallEtaleBaseChange f).sheafPushforwardContinuous AddCommGrpCat.{max u w}
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint := by
  let C := Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w}
  let D := Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}
  letI : LocallySmall.{max u w} C := inferInstance
  letI : LocallySmall.{max u w} D := inferInstance
  letI : HasLimitsOfSize.{max u w, max u w} D := inferInstance
  letI : WellPowered.{max u w} D := inferInstance
  letI : HasCoseparator D := inferInstance
  exact isRightAdjoint_of_preservesLimits_of_isCoseparating
    (isCoseparator_coseparator D) (smallEtaleDirectImageAbelian.{u, w} f)

/-- The inverse-image functor on abelian sheaves is the left adjoint
of direct image along `f : X ⟶ Y`. -/
abbrev smallEtaleInverseImageAbelian.{w} {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w} ⥤
      Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w} :=
  (smallEtaleBaseChange f).sheafPullback AddCommGrpCat.{max u w}
    Y.smallEtaleTopology X.smallEtaleTopology

/-- Inverse image along `f : X ⟶ Y` is left adjoint to direct image
on abelian sheaves with coefficients in universe `max u w`. -/
abbrev smallEtaleInverseImageAbelianAdj.{w} {X Y : Scheme.{u}} (f : X ⟶ Y) :
    smallEtaleInverseImageAbelian.{u, w} f ⊣ smallEtaleDirectImageAbelian.{u, w} f :=
  (smallEtaleBaseChange f).sheafAdjunctionContinuous AddCommGrpCat.{max u w}
    Y.smallEtaleTopology X.smallEtaleTopology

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

/-- Inverse image sends the constant sheaf associated to an abelian
group on `Y` to the constant sheaf associated to that group on `X`. -/
def smallEtaleInverseImageConstantIso.{w} {X Y : Scheme.{u}} (f : X ⟶ Y) :
    constantSheaf Y.smallEtaleTopology AddCommGrpCat.{max u w} ⋙
        smallEtaleInverseImageAbelian.{u, w} f ≅
      constantSheaf X.smallEtaleTopology AddCommGrpCat.{max u w} :=
  Functor.sheafPullbackConstantIso (smallEtaleBaseChange f) AddCommGrpCat.{max u w}
    Y.smallEtaleTopology X.smallEtaleTopology (smallEtaleInverseImageAbelian.{u, w} f)
    (smallEtaleInverseImageAbelianAdj.{u, w} f)
    (MorphismProperty.Over.mkIdTerminal (@AlgebraicGeometry.Etale.{u}) Y)

/-- For an abelian sheaf `F` on `Y`, the inverse-image adjunction induces
a natural restriction map `Γ(Y, F) ⟶ Γ(X, f⁻¹F)`. -/
def smallEtaleGlobalSectionsPullback.{w} {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Sheaf.Γ Y.smallEtaleTopology AddCommGrpCat.{max u w} ⟶
      smallEtaleInverseImageAbelian.{u, w} f ⋙
        Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w} :=
  Functor.sheafPullbackGlobalSectionsMap (smallEtaleBaseChange f) AddCommGrpCat.{max u w}
    Y.smallEtaleTopology X.smallEtaleTopology (smallEtaleInverseImageAbelian.{u, w} f)
    (smallEtaleInverseImageAbelianAdj.{u, w} f)
    (MorphismProperty.Over.mkIdTerminal (@AlgebraicGeometry.Etale.{u}) Y)

end AlgebraicGeometry.Scheme.DerivedSections
