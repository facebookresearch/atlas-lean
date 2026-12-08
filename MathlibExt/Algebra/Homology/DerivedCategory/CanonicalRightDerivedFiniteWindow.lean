/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.FiniteCohomologicalWindowComposition
public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalFiniteCohomologicalAmplitude
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusTotalComparison
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusLeftTExact

/-!
# The finite window for the actual canonical total right-derived functor

The retained bounded-below right-derived functor preserves IsGE. Its
actual Plus-to-total isomorphism transfers this lower bound to every
full-derived object with that bound. Uniform ordinary derived vanishing
above d gives the existing sharp upper amplitude d, including inputs
unbounded below. These two proved bounds earn structural amplitude [0,d]
and the actual cohomological window [n-d,n].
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

/-- The actual bounded-to-total comparison earns lower t-exactness on the full derived category. -/
theorem canonicalTotalRightDerived_isGE (K : DerivedCategory C) (a : ℤ) [K.IsGE a] :
    (RF.obj K).IsGE a := by
  let X : DerivedCategory.Plus C := ⟨K, ⟨a, inferInstance⟩⟩
  letI : X.IsGE a := by
    rw [← DerivedCategory.Plus.isGE_ι_obj_iff]
    change K.IsGE a
    infer_instance
  letI := F.rightDerivedFunctorPlus_obj_isGE X a
  have h : ((F.rightDerivedFunctorPlus.obj X).obj).IsGE a := by
    rw [DerivedCategory.Plus.isGE_ι_obj_iff]
    infer_instance
  letI := h
  exact DerivedCategory.TStructure.t.isGE_of_iso ((F.rightDerivedFunctorPlusTotalIso).app X) a

/-- Both sides of the structural amplitude are earned from the actual existing derived functors. -/
def canonicalTotalStructuralAmplitude (d : ℕ) (hF : F.RightDerivedVanishingAbove d) :
    DerivedCategory.StructuralAmplitude RF 0 (d : ℤ) where
  isGE_obj K a := by simpa using F.canonicalTotalRightDerived_isGE K a
  isLE_obj K b := F.canonicalTotalRightDerived_isLE K b d hF

/-- No bound on K is needed to compute Hⁿ(RF K) from the finite native window. -/
def canonicalTotalFiniteWindowIso
    (d : ℕ) (hF : F.RightDerivedVanishingAbove d) (n : ℤ) (K : DerivedCategory C) :
    (DerivedCategory.homologyFunctor D n).obj (RF.obj K) ≅
      (DerivedCategory.homologyFunctor D n).obj
        (RF.obj ((DerivedCategory.FiniteWindow.window (n - d) n).obj K)) := by
  letI := F.canonicalTotalStructuralAmplitude d hF
  exact DerivedCategory.FiniteWindow.comparisonIso RF 0 (d : ℤ) n (n - d) n
    (by omega) (by omega) K

/-- The specialization retains the original lower projection and upper inclusion. -/
@[reassoc]
theorem canonicalTotalFiniteWindowIso_cospan
    (d : ℕ) (hF : F.RightDerivedVanishingAbove d) (n : ℤ) (K : DerivedCategory C) :
    (F.canonicalTotalFiniteWindowIso d hF n K).hom ≫
      DerivedCategory.FiniteWindow.upperMap RF n (n - d) n K =
        DerivedCategory.FiniteWindow.lowerMap RF n (n - d) K := by
  letI := F.canonicalTotalStructuralAmplitude d hF
  exact DerivedCategory.FiniteWindow.comparisonIso_cospan RF 0 (d : ℤ) n (n - d) n
    (by omega) (by omega) K

/-- Actual derived input maps are retained in the specialized window comparison. -/
@[reassoc]
theorem canonicalTotalFiniteWindowIso_naturality
    (d : ℕ) (hF : F.RightDerivedVanishingAbove d) (n : ℤ)
    {K L : DerivedCategory C} (f : K ⟶ L) :
    (DerivedCategory.homologyFunctor D n).map (RF.map f) ≫
        (F.canonicalTotalFiniteWindowIso d hF n L).hom =
      (F.canonicalTotalFiniteWindowIso d hF n K).hom ≫
        (DerivedCategory.homologyFunctor D n).map
          (RF.map ((DerivedCategory.FiniteWindow.window (n - d) n).map f)) := by
  letI := F.canonicalTotalStructuralAmplitude d hF
  exact DerivedCategory.FiniteWindow.comparisonIso_naturality RF 0 (d : ℤ) n (n - d) n
    (by omega) (by omega) f

end CategoryTheory.Functor
