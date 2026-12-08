/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalRightDerivedFiniteWindow
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleFiniteCanonicalAmplitude

/-!
# The actual canonical RΓ finite window

On the stated abelian-sheaf category, an explicit uniform ordinary
right-derived Γ vanishing bound above d gives the finite window [n-d,n]
for Hⁿ(RΓK), with K unbounded in both directions. The hypothesis concerns
every coefficient sheaf; no geometric dimension estimate or convergence
statement is supplied by this construction.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u w vR vAb

namespace AlgebraicGeometry.Scheme.DerivedSections

variable (X : Scheme.{u})
local notation "Ab" => AddCommGrpCat.{max u w}
local notation "Sh" => Sheaf X.smallEtaleTopology Ab
local notation "Γ" => Sheaf.Γ X.smallEtaleTopology Ab
local notation "RΓ" => HomotopyCategory.KInjectiveResolution.totalRightDerived Sh
  (Γ.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
variable [HasDerivedCategory.{vR} Sh] [HasDerivedCategory.{vAb} Ab]

/-- The explicit uniform-CD hypothesis earns the actual canonical RΓ finite window. -/
def smallEtaleCanonicalFiniteWindowIso
    (d : ℕ) (hΓ : Γ.RightDerivedVanishingAbove d) (n : ℤ) (K : DerivedCategory Sh) :
    (DerivedCategory.homologyFunctor Ab n).obj (RΓ.obj K) ≅
      (DerivedCategory.homologyFunctor Ab n).obj
        (RΓ.obj ((DerivedCategory.FiniteWindow.window (n - d) n).obj K)) :=
  Γ.canonicalTotalFiniteWindowIso d hΓ n K

/-- The finite-window isomorphism uses the actual native RΓ projection/inclusion cospan. -/
@[reassoc]
theorem smallEtaleCanonicalFiniteWindowIso_cospan
    (d : ℕ) (hΓ : Γ.RightDerivedVanishingAbove d) (n : ℤ) (K : DerivedCategory Sh) :
    (smallEtaleCanonicalFiniteWindowIso.{u, w} X d hΓ n K).hom ≫
      DerivedCategory.FiniteWindow.upperMap RΓ n (n - d) n K =
        DerivedCategory.FiniteWindow.lowerMap RΓ n (n - d) K :=
  Γ.canonicalTotalFiniteWindowIso_cospan d hΓ n K

/-- Full-derived sheaf morphisms, including roofs, retain the same finite-window comparison. -/
@[reassoc]
theorem smallEtaleCanonicalFiniteWindowIso_naturality
    (d : ℕ) (hΓ : Γ.RightDerivedVanishingAbove d) (n : ℤ)
    {K L : DerivedCategory Sh} (f : K ⟶ L) :
    (DerivedCategory.homologyFunctor Ab n).map (RΓ.map f) ≫
        (smallEtaleCanonicalFiniteWindowIso.{u, w} X d hΓ n L).hom =
      (smallEtaleCanonicalFiniteWindowIso.{u, w} X d hΓ n K).hom ≫
        (DerivedCategory.homologyFunctor Ab n).map
          (RΓ.map ((DerivedCategory.FiniteWindow.window (n - d) n).map f)) :=
  Γ.canonicalTotalFiniteWindowIso_naturality d hΓ n f

end AlgebraicGeometry.Scheme.DerivedSections
