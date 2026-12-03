/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusDegreeZeroTruncation
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleDerivedSectionsVerticalTruncation

/-!
# The actual degree-zero unit for small étale derived sections

For a connective bounded-below complex of abelian sheaves, the original vertical
degree-zero truncation map identifies derived sections with global sections of
its zeroth cohomology sheaf. Its inverse is the actual derived-unit morphism on
that sheaf followed by the canonical singleton inclusion into the complex.
-/

@[expose] public section

noncomputable section

universe u w vR vAb

open CategoryTheory

namespace AlgebraicGeometry.Scheme.DerivedSections

variable (X : Scheme.{u})
variable [HasDerivedCategory.{vR} (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))]
  [HasDerivedCategory.{vAb} (AddCommGrpCat.{max u w})]

/-- Degree-zero derived sections of a connective complex are actual global sections
of its zeroth cohomology sheaf, through the original vertical map. -/
abbrev smallEtaleDerivedSectionsDegreeZeroIso
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))) [K.IsGE 0] :
    (DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) 0).obj ((Sheaf.Γ
      X.smallEtaleTopology (AddCommGrpCat.{max u w})).rightDerivedFunctorPlus.obj K) ≅
      (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})).obj
        ((DerivedCategory.Plus.homologyFunctor (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u
        w})) 0).obj K) :=
  (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusDegreeZeroIso K

/-- The inverse degree-zero map built from the actual native derived unit. -/
abbrev smallEtaleDerivedSectionsHorizontalUnitZero
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))) [K.IsGE 0] :
    (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})).obj
      ((DerivedCategory.Plus.homologyFunctor (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))
      0).obj K) ⟶
      (DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) 0).obj ((Sheaf.Γ
        X.smallEtaleTopology (AddCommGrpCat.{max u w})).rightDerivedFunctorPlus.obj K) :=
  (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusHorizontalUnitZero
    K

/-- The degree-zero comparison retains the actual native unit as its inverse. -/
theorem smallEtaleDerivedSectionsDegreeZeroIso_inv
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))) [K.IsGE 0] :
    (smallEtaleDerivedSectionsDegreeZeroIso.{u, w} X K).inv =
      smallEtaleDerivedSectionsHorizontalUnitZero.{u, w} X K :=
  (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusDegreeZeroIso_inv
    K

/-- The actual-unit inverse is natural on connective derived sheaf complexes. -/
@[reassoc]
theorem smallEtaleDerivedSectionsHorizontalUnitZero_naturality
    {K L : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))} [K.IsGE 0]
      [L.IsGE 0] (f : K ⟶ L) :
    (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})).map
      ((DerivedCategory.Plus.homologyFunctor (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))
      0).map f) ≫
        smallEtaleDerivedSectionsHorizontalUnitZero.{u, w} X L =
      smallEtaleDerivedSectionsHorizontalUnitZero.{u, w} X K ≫
        (DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) 0).map ((Sheaf.Γ
          X.smallEtaleTopology (AddCommGrpCat.{max u w})).rightDerivedFunctorPlus.map f) :=
  (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u
    w})).rightDerivedFunctorPlusHorizontalUnitZero_naturality f

end AlgebraicGeometry.Scheme.DerivedSections
