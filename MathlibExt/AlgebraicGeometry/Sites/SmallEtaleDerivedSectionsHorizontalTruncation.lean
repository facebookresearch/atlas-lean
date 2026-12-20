/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua, OpenAI Codex

module

public import
  MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusHorizontalTruncation
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleDerivedSectionsVerticalTruncation

/-!
# The connective horizontal map for small étale derived sections

For a connective bounded-below complex of abelian sheaves on the small étale site,
the actual degree-zero upper truncation includes in the complex. Applying derived
global sections and the ordinary singleton comparison gives the horizontal map in
every nonnegative cohomological degree, naturally in the complex.
-/

@[expose] public section

noncomputable section

universe u w vR vAb

open CategoryTheory

namespace AlgebraicGeometry.Scheme.DerivedSections

variable (X : Scheme.{u})
variable [HasDerivedCategory.{vR} (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))]
  [HasDerivedCategory.{vAb} (AddCommGrpCat.{max u w})]

/-- The actual connective horizontal morphism
`RⁿΓ(H⁰K) ⟶ Hⁿ(R⁺Γ(K))` on full abelian small étale sheaf coefficients. -/
abbrev smallEtaleDerivedSectionsHorizontalEdge (n : ℕ) (K : DerivedCategory.Plus (Sheaf
  X.smallEtaleTopology (AddCommGrpCat.{max u w}))) [K.IsGE 0] :
    ((Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})).rightDerived n).obj
      ((DerivedCategory.Plus.homologyFunctor (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))
      0).obj K) ⟶
      (DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) (n : ℤ)).obj ((Sheaf.Γ
        X.smallEtaleTopology (AddCommGrpCat.{max u w})).rightDerivedFunctorPlus.obj K) :=
  (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusHorizontalEdge n K

/-- Naturality of the actual horizontal morphism on connective derived sheaf complexes. -/
@[reassoc]
theorem smallEtaleDerivedSectionsHorizontalEdge_naturality (n : ℕ)
    {K L : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))} [K.IsGE 0]
      [L.IsGE 0] (f : K ⟶ L) :
    ((Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})).rightDerived n).map
      ((DerivedCategory.Plus.homologyFunctor (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))
      0).map f) ≫
        smallEtaleDerivedSectionsHorizontalEdge.{u, w} X n L =
      smallEtaleDerivedSectionsHorizontalEdge.{u, w} X n K ≫
        (DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) (n : ℤ)).map ((Sheaf.Γ
          X.smallEtaleTopology (AddCommGrpCat.{max u w})).rightDerivedFunctorPlus.map f) :=
  (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u
    w})).rightDerivedFunctorPlusHorizontalEdge_naturality n f

end AlgebraicGeometry.Scheme.DerivedSections
