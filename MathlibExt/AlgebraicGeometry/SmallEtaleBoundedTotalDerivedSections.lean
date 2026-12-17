/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Sites.BoundedTotalDerivedSections

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusUnboundedComparison

/-!
# Bounded-below and total derived sections on the small étale site

Let `X` be a scheme. Abelian sheaves on its small étale site form a
Grothendieck abelian category, so every cochain complex admits a quasi-isomorphism
to a K-injective complex. Global sections is the right adjoint
of the constant-sheaf functor and is additive.

The bounded-below functor `R⁺Γ` and the total right derived functor `RΓ` therefore
have the canonical comparison on the whole bounded-below derived category. It
retains the termwise global-sections unit and gives cohomology comparisons in every
integer degree. None of these definitions replace a complex by a single sheaf.

Coefficients lie in `AddCommGrpCat.{max (u + 1) v}`; this contains the universe of
objects of `X.Etale`. The sizes of the two derived categories remain independent.
No cohomological-dimension, product-exactness, or preservation-of-quasi-isomorphisms
hypothesis is imposed on global sections.

Restriction along a morphism of schemes requires the derived natural
transformation obtained from exact inverse image and the original sections unit.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

universe u v wS wA

namespace MathlibExt.AlgebraicGeometry

/-- The original category of abelian sheaves on the small étale site. -/
abbrev SmallEtaleAbSheaves (X : Scheme.{u}) :=
  Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}

instance smallEtaleAb_hasSheafify (X : Scheme.{u}) :
    HasSheafify X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v} := by
  infer_instance

/-- Abelian sheaves on the small étale site form a Grothendieck category. -/
instance smallEtaleAb_isGrothendieck (X : Scheme.{u}) :
    IsGrothendieckAbelian.{max (u + 1) v} (SmallEtaleAbSheaves.{u, v} X) := by
  have : EssentiallySmall.{max (u + 1) v} X.Etale := inferInstance
  exact SmallSiteDerivedSections.sheaves_isGrothendieck X.smallEtaleTopology
    AddCommGrpCat.{max (u + 1) v}

/-- Global sections are right adjoint to the constant-sheaf functor. -/
abbrev smallEtaleGlobalSections (X : Scheme.{u}) :
    SmallEtaleAbSheaves.{u, v} X ⥤ AddCommGrpCat.{max (u + 1) v} :=
  SmallSiteDerivedSections.globalSections X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}

instance smallEtaleGlobalSections_additive (X : Scheme.{u}) :
    (smallEtaleGlobalSections.{u, v} X).Additive :=
  SmallSiteDerivedSections.globalSections_additive X.smallEtaleTopology
    AddCommGrpCat.{max (u + 1) v}

/-- K-injective resolutions exist for every complex of abelian étale sheaves. -/
theorem smallEtaleAb_exists_quasiIso_isKInjective (X : Scheme.{u})
    (K : CochainComplex (SmallEtaleAbSheaves.{u, v} X) ℤ) :
    ∃ (I : CochainComplex (SmallEtaleAbSheaves.{u, v} X) ℤ)
      (q : K ⟶ I), I.IsKInjective ∧ QuasiIso q :=
  SmallSiteDerivedSections.exists_quasiIso_isKInjective X.smallEtaleTopology
    AddCommGrpCat.{max (u + 1) v} K

variable (X : Scheme.{u})
variable [HasDerivedCategory.{wS} (SmallEtaleAbSheaves.{u, v} X)]
variable [HasDerivedCategory.{wA} AddCommGrpCat.{max (u + 1) v}]

/-- Bounded-below derived global sections of complexes of étale sheaves. -/
abbrev smallEtaleDerivedSectionsPlus :
    DerivedCategory.Plus (SmallEtaleAbSheaves.{u, v} X) ⥤
      DerivedCategory.Plus AddCommGrpCat.{max (u + 1) v} :=
  SmallSiteDerivedSections.derivedSectionsPlus X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}

/-- Total derived global sections, constructed by the universal right-derived functor. -/
abbrev smallEtaleTotalDerivedSections :
    DerivedCategory (SmallEtaleAbSheaves.{u, v} X) ⥤
      DerivedCategory AddCommGrpCat.{max (u + 1) v} :=
  SmallSiteDerivedSections.totalDerivedSections X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}

/-- The canonical whole-complex comparison of `R⁺Γ` and total `RΓ`. -/
def smallEtaleDerivedSectionsPlusTotalIso :
    smallEtaleDerivedSectionsPlus.{u, v, wS, wA} X ⋙ DerivedCategory.Plus.ι ≅
      DerivedCategory.Plus.ι ⋙ smallEtaleTotalDerivedSections.{u, v, wS, wA} X :=
  SmallSiteDerivedSections.derivedSectionsPlusTotalIso X.smallEtaleTopology
    AddCommGrpCat.{max (u + 1) v}

/-- The termwise sections unit into total derived sections on bounded-below cochains. -/
def smallEtaleTermwiseToTotal :
    ((smallEtaleGlobalSections.{u, v} X).mapCochainComplexPlus ⋙
        DerivedCategory.Plus.Q) ⋙ DerivedCategory.Plus.ι ⟶
      DerivedCategory.Plus.Q ⋙
        (DerivedCategory.Plus.ι ⋙ smallEtaleTotalDerivedSections.{u, v, wS, wA} X) :=
  SmallSiteDerivedSections.termwiseToTotal X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}

/-- The comparison retains the original bounded-below cochain unit. -/
theorem smallEtaleTermwiseToTotal_app
    (K : CochainComplex.Plus (SmallEtaleAbSheaves.{u, v} X)) :
    (smallEtaleTermwiseToTotal.{u, v, wS, wA} X).app K =
      (DerivedCategory.Plus.ι (C := AddCommGrpCat.{max (u + 1) v})).map
          ((smallEtaleGlobalSections.{u, v} X).rightDerivedFunctorPlusUnit.app K) ≫
        (smallEtaleDerivedSectionsPlusTotalIso.{u, v, wS, wA} X).hom.app
          (DerivedCategory.Plus.Q.obj K) :=
  SmallSiteDerivedSections.termwiseToTotal_app X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v} K

/-- Maps of bounded-below complexes commute with the termwise unit. -/
@[reassoc]
theorem smallEtaleTermwiseToTotal_naturality
    {K L : CochainComplex.Plus (SmallEtaleAbSheaves.{u, v} X)} (f : K ⟶ L) :
    (((smallEtaleGlobalSections.{u, v} X).mapCochainComplexPlus ⋙
        DerivedCategory.Plus.Q) ⋙ DerivedCategory.Plus.ι).map f ≫
        (smallEtaleTermwiseToTotal.{u, v, wS, wA} X).app L =
      (smallEtaleTermwiseToTotal.{u, v, wS, wA} X).app K ≫
        (DerivedCategory.Plus.Q ⋙
          (DerivedCategory.Plus.ι ⋙ smallEtaleTotalDerivedSections.{u, v, wS, wA} X)).map f :=
  (smallEtaleTermwiseToTotal.{u, v, wS, wA} X).naturality f

/-- The same termwise unit is the total-derived unit in localization coordinates. -/
theorem smallEtaleTermwiseToTotal_cochain_unit
    (K : CochainComplex.Plus (SmallEtaleAbSheaves.{u, v} X)) :
    (smallEtaleTermwiseToTotal.{u, v, wS, wA} X).app K =
      (DerivedCategory.quotientCompQhIso AddCommGrpCat.{max (u + 1) v}).inv.app
          (((smallEtaleGlobalSections.{u, v} X).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K.obj) ≫
        DerivedCategory.Qh.map
          (((smallEtaleGlobalSections.{u, v} X).mapHomotopyCategoryFactors
            (ComplexShape.up ℤ)).inv.app K.obj) ≫
        (((smallEtaleGlobalSections.{u, v} X).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
          (HomotopyCategory.quasiIso (SmallEtaleAbSheaves.{u, v} X) (ComplexShape.up ℤ))).app
          ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K.obj) ≫
        (smallEtaleTotalDerivedSections.{u, v, wS, wA} X).map
          ((DerivedCategory.quotientCompQhIso (SmallEtaleAbSheaves.{u, v} X)).hom.app K.obj) :=
  SmallSiteDerivedSections.termwiseToTotal_cochain_unit X.smallEtaleTopology
    AddCommGrpCat.{max (u + 1) v} K

/-- Bounded-below étale hypercohomology in an arbitrary integer degree. -/
abbrev smallEtaleHypercohomologyPlus (n : ℤ) :
    DerivedCategory.Plus (SmallEtaleAbSheaves.{u, v} X) ⥤
      AddCommGrpCat.{max (u + 1) v} :=
  SmallSiteDerivedSections.hypercohomologyPlus X.smallEtaleTopology
    AddCommGrpCat.{max (u + 1) v} n

/-- The same cohomology read from total derived global sections. -/
abbrev smallEtaleHypercohomologyTotal (n : ℤ) :
    DerivedCategory.Plus (SmallEtaleAbSheaves.{u, v} X) ⥤
      AddCommGrpCat.{max (u + 1) v} :=
  SmallSiteDerivedSections.hypercohomologyTotal X.smallEtaleTopology
    AddCommGrpCat.{max (u + 1) v} n

/-- The two whole-complex hypercohomology readers agree naturally. -/
def smallEtaleHypercohomologyComparison (n : ℤ) :
    smallEtaleHypercohomologyPlus.{u, v, wS, wA} X n ≅
      smallEtaleHypercohomologyTotal.{u, v, wS, wA} X n :=
  SmallSiteDerivedSections.hypercohomologyComparison X.smallEtaleTopology
    AddCommGrpCat.{max (u + 1) v} n

/-- The comparison commutes with maps of bounded-below derived complexes. -/
@[reassoc]
theorem smallEtaleHypercohomologyComparison_naturality (n : ℤ)
    {K L : DerivedCategory.Plus (SmallEtaleAbSheaves.{u, v} X)} (f : K ⟶ L) :
    (smallEtaleHypercohomologyPlus.{u, v, wS, wA} X n).map f ≫
        (smallEtaleHypercohomologyComparison.{u, v, wS, wA} X n).hom.app L =
      (smallEtaleHypercohomologyComparison.{u, v, wS, wA} X n).hom.app K ≫
        (smallEtaleHypercohomologyTotal.{u, v, wS, wA} X n).map f :=
  (smallEtaleHypercohomologyComparison.{u, v, wS, wA} X n).hom.naturality f

/-- The original termwise global-sections cohomology maps into total hypercohomology. -/
def smallEtaleTermwiseCohomologyUnit
    (K : CochainComplex.Plus (SmallEtaleAbSheaves.{u, v} X)) (n : ℤ) :
    (((smallEtaleGlobalSections.{u, v} X).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K.obj).homology n ⟶
      (smallEtaleHypercohomologyTotal.{u, v, wS, wA} X n).obj
        (DerivedCategory.Plus.Q.obj K) :=
  SmallSiteDerivedSections.termwiseCohomologyUnit X.smallEtaleTopology
    AddCommGrpCat.{max (u + 1) v} K n

/-- Maps of the original complexes preserve the termwise cohomology-unit readout. -/
@[reassoc]
theorem smallEtaleTermwiseCohomologyUnit_naturality
    {K L : CochainComplex.Plus (SmallEtaleAbSheaves.{u, v} X)}
    (f : K ⟶ L) (n : ℤ) :
    HomologicalComplex.homologyMap
        (((smallEtaleGlobalSections.{u, v} X).mapHomologicalComplex
          (ComplexShape.up ℤ)).map f.hom) n ≫
      smallEtaleTermwiseCohomologyUnit.{u, v, wS, wA} X L n =
    smallEtaleTermwiseCohomologyUnit.{u, v, wS, wA} X K n ≫
      (smallEtaleHypercohomologyTotal.{u, v, wS, wA} X n).map
        (DerivedCategory.Plus.Q.map f) :=
  SmallSiteDerivedSections.termwiseCohomologyUnit_naturality X.smallEtaleTopology
    AddCommGrpCat.{max (u + 1) v} f n

end MathlibExt.AlgebraicGeometry
