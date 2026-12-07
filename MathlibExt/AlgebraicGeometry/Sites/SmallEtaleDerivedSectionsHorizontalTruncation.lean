/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusHorizontalTruncation
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleDerivedSectionsVerticalTruncation

/-!
# The connective horizontal map for small étale derived sections

For a connective bounded-below complex of abelian sheaves on the small étale site,
the actual degree-zero upper truncation includes in the complex. Applying derived
global sections and the ordinary singleton comparison gives the horizontal map in
every nonnegative cohomological degree, naturally in the complex.
-/

@[expose] public noncomputable section

universe u w vR vAb

open CategoryTheory

namespace AlgebraicGeometry.Scheme.DerivedSections

variable (X : Scheme.{u})
local notation "Ab" => AddCommGrpCat.{max u w}
local notation "Sh" => Sheaf X.smallEtaleTopology Ab
local notation "Γ" => Sheaf.Γ X.smallEtaleTopology Ab
variable [HasDerivedCategory.{vR} Sh] [HasDerivedCategory.{vAb} Ab]

/-- The actual connective horizontal morphism
`RⁿΓ(H⁰K) ⟶ Hⁿ(R⁺Γ(K))` on full abelian small étale sheaf coefficients. -/
abbrev smallEtaleDerivedSectionsHorizontalEdge (n : ℕ) (K : DerivedCategory.Plus Sh) [K.IsGE 0] :
    (Γ.rightDerived n).obj ((DerivedCategory.Plus.homologyFunctor Sh 0).obj K) ⟶
      (DerivedCategory.Plus.homologyFunctor Ab (n : ℤ)).obj (Γ.rightDerivedFunctorPlus.obj K) :=
  Γ.rightDerivedFunctorPlusHorizontalEdge n K

/-- Naturality of the actual horizontal morphism on connective derived sheaf complexes. -/
@[reassoc]
theorem smallEtaleDerivedSectionsHorizontalEdge_naturality (n : ℕ)
    {K L : DerivedCategory.Plus Sh} [K.IsGE 0] [L.IsGE 0] (f : K ⟶ L) :
    (Γ.rightDerived n).map ((DerivedCategory.Plus.homologyFunctor Sh 0).map f) ≫
        smallEtaleDerivedSectionsHorizontalEdge.{u, w} X n L =
      smallEtaleDerivedSectionsHorizontalEdge.{u, w} X n K ≫
        (DerivedCategory.Plus.homologyFunctor Ab (n : ℤ)).map (Γ.rightDerivedFunctorPlus.map f) :=
  Γ.rightDerivedFunctorPlusHorizontalEdge_naturality n f

end AlgebraicGeometry.Scheme.DerivedSections
