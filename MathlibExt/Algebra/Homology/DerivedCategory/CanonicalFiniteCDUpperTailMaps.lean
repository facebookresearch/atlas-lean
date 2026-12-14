/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalShiftedUpperTailModels
public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalFiniteCohomologicalAmplitude

/-!
# Finite cohomological dimension on actual upper-tail maps

The existing finite-CD theorem applies to the actual native upper truncation
of the shifted derived input. It earns the upper amplitude `b+d` without any
lower bound on the original object. The same bound makes the actual derived
tail maps, inclusions, units and model cohomology vanish in each strict degree
above `b+d`.

The map and unit computations use the same actual functorial K-injective
factory and canonical comparison as the model owner. No vanishing conclusion
or outcome isomorphism is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wG wC uD vD wD

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  [IsGrothendieckAbelian.{wG} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

local notation "H" => DerivedCategory.homologyFunctor D
local notation "Fc" => F.mapHomologicalComplex (.up ℤ)

/-- Native truncation earns the input bound, and the existing finite-CD factory earns b+d. -/
theorem canonicalShiftedUpperTail_isLE
    (A : DerivedCategory C) (s b : ℤ) (d : ℕ) (hF : F.RightDerivedVanishingAbove d) :
    ((canonicalShiftedUpperTailFunctor F s b).obj A).IsLE (b + (d : ℤ)) := by
  let T := (CochainComplex.shiftedUpperDerivedTruncationFunctor (C := C) s b).obj A
  letI : T.IsLE b := CochainComplex.shiftedUpperDerivedTruncationFunctor_obj_isLE A s b
  exact F.canonicalTotalRightDerived_isLE T b d hF

/-- The same literal shifted upper-tail object has zero cohomology in every strict upper degree. -/
theorem canonicalShiftedUpperTail_isZero_above
    (A : DerivedCategory C) (s b : ℤ) (d : ℕ) (hF : F.RightDerivedVanishingAbove d)
    (n : ℤ) (hn : b + (d : ℤ) < n) :
    IsZero ((H n).obj ((canonicalShiftedUpperTailFunctor F s b).obj A)) := by
  letI := canonicalShiftedUpperTail_isLE F A s b d hF
  exact ((canonicalShiftedUpperTailFunctor F s b).obj A).
    isZero_of_isLE (b + (d : ℤ)) n hn

/-- The actual induced derived map vanishes because its actual target is above the earned bound. -/
theorem canonicalShiftedUpperTail_map_zero_above
    {A B : DerivedCategory C} (f : A ⟶ B) (s b : ℤ) (d : ℕ)
    (hF : F.RightDerivedVanishingAbove d) (n : ℤ) (hn : b + (d : ℤ) < n) :
    (H n).map ((canonicalShiftedUpperTailFunctor F s b).map f) = 0 :=
  (canonicalShiftedUpperTail_isZero_above F B s b d hF n hn).eq_of_tgt _ _

/-- The actual tail inclusion vanishes in a strict upper degree because its source vanishes. -/
theorem canonicalShiftedUpperTail_inclusion_zero_above
    (A : DerivedCategory C) (s b : ℤ) (d : ℕ) (hF : F.RightDerivedVanishingAbove d)
    (n : ℤ) (hn : b + (d : ℤ) < n) :
    (H n).map (canonicalShiftedUpperTailInclusion F A s b) = 0 :=
  (canonicalShiftedUpperTail_isZero_above F A s b d hF n hn).eq_of_src _ _

/-- The actual canonical coefficient unit vanishes into that same earned zero target. -/
theorem canonicalShiftedUpperTailCohomologyUnit_zero_above
    (A : CochainComplex C ℤ) (s b : ℤ) (d : ℕ) (hF : F.RightDerivedVanishingAbove d)
    (n : ℤ) (hn : b + (d : ℤ) < n) :
    canonicalShiftedUpperTailCohomologyUnit F A s b n = 0 :=
  (canonicalShiftedUpperTail_isZero_above F (DerivedCategory.Q.obj A)
    s b d hF n hn).eq_of_tgt _ _

/-- The same actual factory model has zero coefficient cohomology, by its computed reader. -/
theorem canonicalShiftedUpperTailModel_isZero_above
    (κ : CochainComplex.FunctorialKInjectiveResolution C)
    (A : CochainComplex C ℤ) (s b : ℤ) (d : ℕ) (hF : F.RightDerivedVanishingAbove d)
    (n : ℤ) (hn : b + (d : ℤ) < n) :
    IsZero ((Fc.obj (shiftedUpperTailModel κ A s b)).homology n) :=
  (canonicalShiftedUpperTail_isZero_above F (DerivedCategory.Q.obj A) s b d hF n hn).
    of_iso (canonicalShiftedUpperTailModelCohomologyIso F κ A s b n)

/-- The actual coefficient image of a factory lift vanishes in that same strict degree. -/
theorem canonicalShiftedUpperTailModelMap_zero_above
    (κ : CochainComplex.FunctorialKInjectiveResolution C)
    {A B : CochainComplex C ℤ} (f : A ⟶ B) (s b : ℤ) (d : ℕ)
    (hF : F.RightDerivedVanishingAbove d) (n : ℤ) (hn : b + (d : ℤ) < n) :
    HomologicalComplex.homologyMap (Fc.map (shiftedUpperTailModelMap κ f s b)) n = 0 :=
  (canonicalShiftedUpperTailModel_isZero_above F κ B s b d hF n hn).eq_of_tgt _ _

/-- The coefficient map of the actual tail-to-shifted-model inclusion has zero source. -/
theorem canonicalShiftedUpperTailModelInclusion_zero_above
    (κ : CochainComplex.FunctorialKInjectiveResolution C)
    (A : CochainComplex C ℤ) (s b : ℤ) (d : ℕ) (hF : F.RightDerivedVanishingAbove d)
    (n : ℤ) (hn : b + (d : ℤ) < n) :
    HomologicalComplex.homologyMap (Fc.map (shiftedUpperTailModelInclusion κ A s b)) n = 0 :=
  (canonicalShiftedUpperTailModel_isZero_above F κ A s b d hF n hn).eq_of_src _ _

/-- Dimension at most three gives both strict-degree consequences for shift two then cut minus one. -/
theorem canonicalShiftTwoTruncNegOne_dimensionThree
    (A : DerivedCategory C) (d : ℕ) (hd : d ≤ 3) (hF : F.RightDerivedVanishingAbove d) :
    IsZero ((H 3).obj ((canonicalShiftedUpperTailFunctor F 2 (-1)).obj A)) ∧
      IsZero ((H 4).obj ((canonicalShiftedUpperTailFunctor F 2 (-1)).obj A)) := by
  exact ⟨canonicalShiftedUpperTail_isZero_above F A 2 (-1) 3 (hF.mono hd) 3 (by decide),
    canonicalShiftedUpperTail_isZero_above F A 2 (-1) 3 (hF.mono hd) 4 (by decide)⟩

/-- Dimension at most four gives degree four of the same literal input. -/
theorem canonicalShiftTwoTruncNegOne_dimensionFour
    (A : DerivedCategory C) (d : ℕ) (hd : d ≤ 4) (hF : F.RightDerivedVanishingAbove d) :
    IsZero ((H 4).obj ((canonicalShiftedUpperTailFunctor F 2 (-1)).obj A)) :=
  canonicalShiftedUpperTail_isZero_above F A 2 (-1) 4 (hF.mono hd) 4 (by decide)

end CategoryTheory.Functor
