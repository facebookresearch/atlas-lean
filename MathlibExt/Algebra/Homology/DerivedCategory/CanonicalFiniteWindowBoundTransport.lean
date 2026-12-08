/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalRightDerivedFiniteWindow
public import MathlibExt.Algebra.Homology.DerivedCategory.FiniteWindowComparisonCanonicity
public import MathlibExt.Algebra.Homology.DerivedCategory.FiniteCohomologicalWindowShifts

/-!
# Uniform-CD refinement and shifted canonical derived windows

A weaker uniform-CD estimate gives a wider interval for the same actual
canonical right-derived functor. The native lower-truncation projection
from that interval to the sharper one is invertible on Hⁿ and transports
the two canonical comparisons. Actual commutation with shifts computes
RF(K[s]) from [n+s-d,n+s] in K. No derived model or finite-amplitude
theorem is repeated here.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC wC wG uD vD wD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasInjectiveResolutions C] [IsGrothendieckAbelian.{wG} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

local notation "RF" => HomotopyCategory.KInjectiveResolution.totalRightDerived C
  (F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)

/-- A wider uniform-CD window maps to the sharp one by the actual lower projection. -/
theorem canonicalTotalFiniteWindowIso_bound_mono
    (d₀ d₁ : ℕ) (hd : d₀ ≤ d₁) (hF : F.RightDerivedVanishingAbove d₀)
    (n : ℤ) (K : DerivedCategory C) :
    (F.canonicalTotalFiniteWindowIso d₁ (hF.mono hd) n K).hom ≫
        DerivedCategory.FiniteWindow.lowerIntervalMap RF n (n - d₁) (n - d₀) n (by omega) K =
      (F.canonicalTotalFiniteWindowIso d₀ hF n K).hom := by
  letI := F.canonicalTotalStructuralAmplitude d₀ hF
  have hw : (F.canonicalTotalFiniteWindowIso d₁ (hF.mono hd) n K).hom =
      (DerivedCategory.FiniteWindow.comparisonIso RF 0 (d₀ : ℤ) n (n - d₁) n
        (by omega) (by omega) K).hom :=
    DerivedCategory.FiniteWindow.comparisonIso_eq_of_cospan RF 0 (d₀ : ℤ) n (n - d₁) n
      (by omega) (by omega) K _ (F.canonicalTotalFiniteWindowIso_cospan d₁ (hF.mono hd) n K)
  rw [hw]
  exact DerivedCategory.FiniteWindow.comparisonIso_lower_interval RF n (n - d₁) (n - d₀) n
    (by omega) K 0 (d₀ : ℤ) (by omega) (by omega) (by omega)

/-- The actual refinement map is invertible, earned using the stronger uniform-CD bound. -/
theorem canonicalTotalFiniteWindow_bound_map_isIso
    (d₀ d₁ : ℕ) (hd : d₀ ≤ d₁) (hF : F.RightDerivedVanishingAbove d₀)
    (n : ℤ) (K : DerivedCategory C) :
    IsIso (DerivedCategory.FiniteWindow.lowerIntervalMap RF n (n - d₁) (n - d₀) n (by omega) K) :=
  IsIso.of_isIso_fac_left (F.canonicalTotalFiniteWindowIso_bound_mono d₀ d₁ hd hF n K)

/-- Native shift commutation gives the translated finite window of the original input. -/
def canonicalTotalShiftedFiniteWindowIso
    (d : ℕ) (hF : F.RightDerivedVanishingAbove d) (s n : ℤ) (K : DerivedCategory C) :
    (DerivedCategory.homologyFunctor D n).obj (RF.obj (K⟦s⟧)) ≅
      (DerivedCategory.homologyFunctor D (n + s)).obj
        (RF.obj ((DerivedCategory.FiniteWindow.window (n + s - d) (n + s)).obj K)) := by
  letI := F.canonicalTotalStructuralAmplitude d hF
  simpa only [sub_zero] using DerivedCategory.FiniteWindow.inputShiftWindowIso RF 0 (d : ℤ) s n K

/-- Shifted canonical derived windows retain every actual input morphism. -/
@[reassoc]
theorem canonicalTotalShiftedFiniteWindowIso_naturality
    (d : ℕ) (hF : F.RightDerivedVanishingAbove d) (s n : ℤ)
    {K L : DerivedCategory C} (f : K ⟶ L) :
    (DerivedCategory.homologyFunctor D n).map
        (RF.map ((shiftFunctor (DerivedCategory C) s).map f)) ≫
          (F.canonicalTotalShiftedFiniteWindowIso d hF s n L).hom =
      (F.canonicalTotalShiftedFiniteWindowIso d hF s n K).hom ≫
        (DerivedCategory.homologyFunctor D (n + s)).map
          (RF.map ((DerivedCategory.FiniteWindow.window (n + s - d) (n + s)).map f)) := by
  letI := F.canonicalTotalStructuralAmplitude d hF
  simpa only [sub_zero] using
    DerivedCategory.FiniteWindow.inputShiftWindowIso_naturality RF 0 (d : ℤ) s n f

end CategoryTheory.Functor
