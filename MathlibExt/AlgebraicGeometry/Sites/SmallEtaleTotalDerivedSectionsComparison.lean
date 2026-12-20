/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: Toskua

The existence and total-unit specialization follows the mathematical construction in
AxiomMath/Stacks, commit ea58435651f8d008abd1b5ec5e534e75a56957bb,
StacksFrontier/AlgebraicGeometry/EtaleCohomology/SmallEtaleDerivedGlobalSectionsExistence.lean
and StacksFrontier/AlgebraicGeometry/EtaleCohomology/DerivedEtale.lean.
The general K-injective and universal-unit proofs are imported, not copied here.
Source reference portions are licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleCoefficientSections
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusUnboundedComparison
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift

/-!
# Total derived sections on the full small étale abelian-sheaf category

The actual category is `Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}`. Its
existing Grothendieck structure supplies the genuine functorial K-injective factory.
Pointwise derivation therefore exists on the whole homotopy category, and the native
total right-derived functor has its actual universal unit. No lower bound or finite
cohomological dimension is required to define that total functor.

The native bounded-below functor agrees with its restriction by the imported generic
unit-preserving comparison. This file does not supply a cross-scheme pullback square,
an ordinary cohomological-dimension estimate, or an unbounded triangulated descent
certificate. In particular, strict cochain complexes are not used as a pretriangulated
category in any assertion below.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u w vSh vAb

namespace AlgebraicGeometry.Scheme.DerivedSections

variable (X : Scheme.{u})
  [HasDerivedCategory.{vSh}
    (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w})]
  [HasDerivedCategory.{vAb} AddCommGrpCat.{max u w}]

/-- Pointwise total derivation is earned from the actual Grothendieck-category factory. -/
instance smallEtaleTotalSectionsHasPointwiseRightDerivedFunctor :
    ((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasPointwiseRightDerivedFunctor
      (HomotopyCategory.quasiIso
        (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) (ComplexShape.up ℤ)) :=
  Functor.hasPointwiseRightDerivedFunctor_of_isGrothendieckAbelian _

/-- The full unbounded derived functor exists without a supplied derivation datum. -/
instance smallEtaleTotalSectionsHasRightDerivedFunctor :
    ((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso
        (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) (ComplexShape.up ℤ)) :=
  Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor _ _

/-- The actual unbounded total derived global-sections functor on the original site. -/
abbrev smallEtaleTotalDerivedSections :
    DerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) ⥤
      DerivedCategory AddCommGrpCat.{max u w} :=
  ((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).mapHomotopyCategory
    (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
      DerivedCategory.Qh
      (HomotopyCategory.quasiIso
        (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) (ComplexShape.up ℤ))

/-- The genuine universal unit starts on the whole homotopy category of sheaf complexes. -/
abbrev smallEtaleTotalDerivedSectionsUnit :
    (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ smallEtaleTotalDerivedSections.{u, w, vSh, vAb} X :=
  ((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).mapHomotopyCategory
    (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
      DerivedCategory.Qh
      (HomotopyCategory.quasiIso
        (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) (ComplexShape.up ℤ))

/-- The unit is the unit of a native right-derived universal property. -/
instance smallEtaleTotalDerivedSectionsIsRightDerivedFunctor :
    (smallEtaleTotalDerivedSections.{u, w, vSh, vAb} X).IsRightDerivedFunctor
      (smallEtaleTotalDerivedSectionsUnit.{u, w, vSh, vAb} X)
      (HomotopyCategory.quasiIso
        (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) (ComplexShape.up ℤ)) := by
  dsimp only [smallEtaleTotalDerivedSections, smallEtaleTotalDerivedSectionsUnit]
  infer_instance

/-- The native total functor commutes with integer shifts using its real universal unit. -/
instance smallEtaleTotalDerivedSectionsCommShift :
    (smallEtaleTotalDerivedSections.{u, w, vSh, vAb} X).CommShift ℤ := by
  dsimp only [smallEtaleTotalDerivedSections]
  infer_instance

/-- The actual total unit is shift compatible for that canonical shift structure. -/
instance smallEtaleTotalDerivedSectionsUnitCommShift :
    NatTrans.CommShift (smallEtaleTotalDerivedSectionsUnit.{u, w, vSh, vAb} X) ℤ := by
  dsimp only [smallEtaleTotalDerivedSectionsUnit]
  infer_instance

/-- Computation on an actual K-injective sheaf complex follows from pointwise derivation. -/
theorem smallEtaleTotalDerivedSectionsUnit_isIso
    (I : CochainComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) ℤ)
    [I.IsKInjective] :
    IsIso ((smallEtaleTotalDerivedSectionsUnit.{u, w, vSh, vAb} X).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) :=
  Functor.isIso_rightDerivedUnit_app_of_isKInjective
    ((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).mapHomotopyCategory
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) DerivedCategory.Qh
      (smallEtaleTotalDerivedSections.{u, w, vSh, vAb} X)
      (smallEtaleTotalDerivedSectionsUnit.{u, w, vSh, vAb} X) I

/-- Including the native bounded-below derived sections agrees with the actual total functor. -/
def smallEtaleDerivedSectionsPlusTotalIso :
    (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.ι ≅
      DerivedCategory.Plus.ι ⋙ smallEtaleTotalDerivedSections.{u, w, vSh, vAb} X :=
  (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).rightDerivedFunctorPlusTotalIso

/-- The bounded comparison respects the literal universal unit on the same homotopy complex. -/
@[reassoc]
theorem smallEtaleDerivedSectionsPlusTotalIso_unit
    (K : HomotopyCategory.Plus
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w})) :
    (DerivedCategory.Plus.ι (C := AddCommGrpCat.{max u w})).map
        ((Functor.rightDerivedFunctorPlusUnith
          (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w})).app K) ≫
      (smallEtaleDerivedSectionsPlusTotalIso.{u, w, vSh, vAb} X).hom.app
        (DerivedCategory.Plus.Qh.obj K) =
      (smallEtaleTotalDerivedSectionsUnit.{u, w, vSh, vAb} X).app
        ((HomotopyCategory.Plus.ι _).obj K) :=
  Functor.rightDerivedFunctorPlusTotalIso_unit_app
    (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}) K

/-- Actual maps of bounded derived sheaf complexes commute with the same comparison. -/
@[reassoc]
theorem smallEtaleDerivedSectionsPlusTotalIso_naturality
    {K L : DerivedCategory.Plus
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w})} (f : K ⟶ L) :
    ((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.ι).map f ≫
      (smallEtaleDerivedSectionsPlusTotalIso.{u, w, vSh, vAb} X).hom.app L =
    (smallEtaleDerivedSectionsPlusTotalIso.{u, w, vSh, vAb} X).hom.app K ≫
      (DerivedCategory.Plus.ι ⋙ smallEtaleTotalDerivedSections.{u, w, vSh, vAb} X).map f :=
  (smallEtaleDerivedSectionsPlusTotalIso.{u, w, vSh, vAb} X).hom.naturality f

/-- The same bounded-to-total comparison transports each actual integer cohomology functor. -/
def smallEtaleDerivedSectionsPlusTotalHomologyIso (n : ℤ) :
    (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{max u w} n ≅
      DerivedCategory.Plus.ι ⋙ smallEtaleTotalDerivedSections.{u, w, vSh, vAb} X ⋙
        DerivedCategory.homologyFunctor AddCommGrpCat.{max u w} n :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (smallEtaleDerivedSectionsPlusTotalIso.{u, w, vSh, vAb} X)
      (DerivedCategory.homologyFunctor AddCommGrpCat.{max u w} n) ≪≫
    Functor.associator _ _ _

end AlgebraicGeometry.Scheme.DerivedSections
