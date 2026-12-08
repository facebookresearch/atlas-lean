/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleCanonicalFiniteWindow
public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalFiniteWindowBoundTransport

/-!
# Shift and uniform-CD transport for actual canonical RΓ windows

An explicit uniform ordinary Γ-dimension estimate gives a finite window
in an otherwise arbitrary derived abelian sheaf. Shifting by s translates
the input interval to [n+s-d,n+s]. Refining the dimension estimate uses
the actual native lower projection between the two windows. No geometric
dimension estimate, coefficient model agreement, or convergence premise
is invented.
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

/-- The original shifted input is computed through the translated interval of K. -/
def smallEtaleShiftedFiniteWindowIso
    (d : ℕ) (hΓ : Γ.RightDerivedVanishingAbove d) (s n : ℤ) (K : DerivedCategory Sh) :
    (DerivedCategory.homologyFunctor Ab n).obj (RΓ.obj (K⟦s⟧)) ≅
      (DerivedCategory.homologyFunctor Ab (n + s)).obj
        (RΓ.obj ((DerivedCategory.FiniteWindow.window (n + s - d) (n + s)).obj K)) :=
  Γ.canonicalTotalShiftedFiniteWindowIso d hΓ s n K

@[reassoc]
theorem smallEtaleShiftedFiniteWindowIso_naturality
    (d : ℕ) (hΓ : Γ.RightDerivedVanishingAbove d) (s n : ℤ)
    {K L : DerivedCategory Sh} (f : K ⟶ L) :
    (DerivedCategory.homologyFunctor Ab n).map
      (RΓ.map ((shiftFunctor (DerivedCategory Sh) s).map f)) ≫
        (smallEtaleShiftedFiniteWindowIso.{u, w} X d hΓ s n L).hom =
      (smallEtaleShiftedFiniteWindowIso.{u, w} X d hΓ s n K).hom ≫
        (DerivedCategory.homologyFunctor Ab (n + s)).map
          (RΓ.map ((DerivedCategory.FiniteWindow.window (n + s - d) (n + s)).map f)) :=
  Γ.canonicalTotalShiftedFiniteWindowIso_naturality d hΓ s n f

/-- A weaker dimension estimate gives a larger window for the same actual RΓ value. -/
theorem smallEtaleFiniteWindowIso_dimension_mono
    (d₀ d₁ : ℕ) (hd : d₀ ≤ d₁) (hΓ : Γ.RightDerivedVanishingAbove d₀)
    (n : ℤ) (K : DerivedCategory Sh) :
    (smallEtaleCanonicalFiniteWindowIso.{u, w} X d₁ (hΓ.mono hd) n K).hom ≫
      DerivedCategory.FiniteWindow.lowerIntervalMap RΓ n (n - d₁) (n - d₀) n (by omega) K =
        (smallEtaleCanonicalFiniteWindowIso.{u, w} X d₀ hΓ n K).hom :=
  Γ.canonicalTotalFiniteWindowIso_bound_mono d₀ d₁ hd hΓ n K

/-- Shift by two and degree three use the literal input interval [2,5] under uniform dimension3. -/
def smallEtaleShiftTwoDegreeThreeWindowIso
    (hΓ : Γ.RightDerivedVanishingAbove 3) (K : DerivedCategory Sh) :
    (DerivedCategory.homologyFunctor Ab 3).obj (RΓ.obj (K⟦(2 : ℤ)⟧)) ≅
      (DerivedCategory.homologyFunctor Ab 5).obj
        (RΓ.obj ((DerivedCategory.FiniteWindow.window 2 5).obj K)) := by
  simpa only [show (3 : ℤ) + 2 = 5 by decide, show (5 : ℤ) - (3 : ℕ) = 2 by decide]
    using smallEtaleShiftedFiniteWindowIso.{u, w} X 3 hΓ 2 3 K

end AlgebraicGeometry.Scheme.DerivedSections
