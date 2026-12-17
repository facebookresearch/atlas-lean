/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Sites.BoundedTotalDerivedSections
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedCochainHomotopyComparison

/-!
# The original cochain unit of total derived global sections

On an essentially small site with Grothendieck abelian coefficients, the
actual global-sections functor has total right-derived models along both
cochain and homotopy localization. Their canonical natural isomorphism
preserves the original termwise sections unit through the native
cochain-to-homotopy localization comparisons.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SmallSiteDerivedSections

universe uC vC uA vA wS wA

variable {C : Type uC} [Category.{vC} C] (J : GrothendieckTopology C)
  (A : Type uA) [Category.{vA} A] [Abelian A]
  [EssentiallySmall.{vA} C] [IsGrothendieckAbelian.{vA} A]
  [HasSheafify ((equivSmallModel.{vA} C).inverse.inducedTopology J) A]
  [HasDerivedCategory.{wS} (Sheaf J A)] [HasDerivedCategory.{wA} A]

/-- Total derived sections of the original termwise cochain functor. -/
abbrev cochainTotalDerivedSections : DerivedCategory (Sheaf J A) ⥤ DerivedCategory A :=
  (globalSections J A).rightDerivedFunctorCochain

/-- The original native cochain-localization universal unit on every integer complex. -/
abbrev cochainTermwiseToTotal :
    (globalSections J A).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ cochainTotalDerivedSections J A :=
  (globalSections J A).rightDerivedFunctorCochainUnit

/-- The two actual all-complex total derived-section functors are naturally isomorphic. -/
def cochainTotalDerivedSectionsIso :
    cochainTotalDerivedSections J A ≅ totalDerivedSections J A :=
  (globalSections J A).rightDerivedFunctorCochainHomotopyIso

/-- The comparison preserves the native cochain unit and the actual homotopy unit. -/
theorem cochainTotalDerivedSectionsIso_unit :
    cochainTermwiseToTotal J A ≫
        Functor.whiskerLeft DerivedCategory.Q (cochainTotalDerivedSectionsIso J A).hom =
      (globalSections J A).cochainUnitOfHomotopy (totalDerivedSections J A)
        (((globalSections J A).mapHomotopyCategory (.up ℤ) ⋙
          DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
          (HomotopyCategory.quasiIso (Sheaf J A) (.up ℤ))) :=
  (globalSections J A).rightDerivedFunctorCochainHomotopyIso_unit

/-- The unit law uses the same four native factors at each original cochain complex. -/
theorem cochainTotalDerivedSectionsIso_unit_app (K : CochainComplex (Sheaf J A) ℤ) :
    (cochainTermwiseToTotal J A).app K ≫
        (cochainTotalDerivedSectionsIso J A).hom.app (DerivedCategory.Q.obj K) =
      ((globalSections J A).cochainUnitOfHomotopy (totalDerivedSections J A)
        (((globalSections J A).mapHomotopyCategory (.up ℤ) ⋙
          DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
          (HomotopyCategory.quasiIso (Sheaf J A) (.up ℤ)))).app K := by
  simpa only [NatTrans.comp_app, Functor.whiskerLeft_app] using
    congr_app (cochainTotalDerivedSectionsIso_unit J A) K

/-- On an original bounded-below complex, the comparison recovers the existing sections unit. -/
theorem cochainTotalDerivedSectionsIso_bounded_unit (K : CochainComplex.Plus (Sheaf J A)) :
    (cochainTermwiseToTotal J A).app K.obj ≫
        (cochainTotalDerivedSectionsIso J A).hom.app (DerivedCategory.Q.obj K.obj) =
      (termwiseToTotal J A).app K := by
  rw [cochainTotalDerivedSectionsIso_unit_app, Functor.cochainUnitOfHomotopy_app]
  simpa only [termwiseToTotal] using
    ((globalSections J A).rightDerivedFunctorPlusToUnbounded_cochain_unit
      (exists_quasiIso_isKInjective J A) (totalDerivedSections J A)
      (((globalSections J A).mapHomotopyCategory (.up ℤ) ⋙
        DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso (Sheaf J A) (.up ℤ))) K).symm

/-- Original derived input morphisms commute with the same unit-preserving comparison. -/
theorem cochainTotalDerivedSectionsIso_naturality
    {X Y : DerivedCategory (Sheaf J A)} (f : X ⟶ Y) :
    (cochainTotalDerivedSections J A).map f ≫ (cochainTotalDerivedSectionsIso J A).hom.app Y =
      (cochainTotalDerivedSectionsIso J A).hom.app X ≫ (totalDerivedSections J A).map f :=
  (cochainTotalDerivedSectionsIso J A).hom.naturality f

end CategoryTheory.SmallSiteDerivedSections
