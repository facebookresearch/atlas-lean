/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalCompositeKInjectiveModelUnits
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Data.ZMod.Basic

/-!
# Concrete objects at the shifted upper-amplitude boundary

Start with the native single object in degree one, shift by two, then form the
literal upper truncation at minus one. Native shift and truncation data earn
the resulting degree-minus-one support. Shifting this same actual tail by
minus d earns support in degree d−1, and native homology charts compute that
group as the original coefficient object.

The modulus-two object therefore gives a concrete nonzero degree-three group
at d=4 and zero degree-three group at d=3. These are native triangulated-shift
boundary objects. They test what the upper-amplitude bound allows; no
geometric Γ nonvanishing or counterexample is asserted.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uD vD wD

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.DerivedCategory

variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]

local notation "t" => TStructure.t (C := D)
local notation "H" => homologyFunctor D

/-- The original native single object has its coefficient in degree one. -/
abbrev shiftedTailBoundaryOriginal (M : D) : DerivedCategory D :=
  (singleFunctor D 1).obj M

/-- Shift first, then take the same literal upper truncation as the finite-CD tail. -/
def shiftedTailBoundaryInput (M : D) : DerivedCategory D :=
  (t.truncLE (-1)).obj ((shiftedTailBoundaryOriginal M)⟦(2 : ℤ)⟧)

theorem shiftedTailBoundaryInput_isLE (M : D) : (shiftedTailBoundaryInput M).IsLE (-1) :=
  t.isLE_truncLE_obj _ (-1) (-1) (by decide)

/-- The lower support comes from the original single object and the actual shift. -/
theorem shiftedTailBoundaryInput_isGE (M : D) : (shiftedTailBoundaryInput M).IsGE (-1) := by
  letI : ((shiftedTailBoundaryOriginal M)⟦(2 : ℤ)⟧).IsGE (-1) :=
    t.isGE_shift (shiftedTailBoundaryOriginal M) 1 2 (-1) (by decide)
  dsimp only [shiftedTailBoundaryInput, Triangulated.TStructure.truncLE]
  infer_instance

/-- The original shifted object already has the native upper bound required by this truncation. -/
def shiftedTailBoundaryInclusionIso (M : D) :
    shiftedTailBoundaryInput M ≅ (shiftedTailBoundaryOriginal M)⟦(2 : ℤ)⟧ := by
  letI : ((shiftedTailBoundaryOriginal M)⟦(2 : ℤ)⟧).IsLE (-1) :=
    t.isLE_shift (shiftedTailBoundaryOriginal M) 1 2 (-1) (by decide)
  letI : IsIso ((t.truncLEι (-1)).app ((shiftedTailBoundaryOriginal M)⟦(2 : ℤ)⟧)) :=
    (t.isLE_iff_isIso_truncLEι_app (-1) _).1 inferInstance
  exact asIso ((t.truncLEι (-1)).app ((shiftedTailBoundaryOriginal M)⟦(2 : ℤ)⟧))

/-- The native triangulated shift which adds d to an upper cohomological bound. -/
abbrev negativeAmplitudeShift (d : ℕ) : DerivedCategory D ⥤ DerivedCategory D :=
  shiftFunctor (DerivedCategory D) (-(d : ℤ))

theorem negativeAmplitudeShift_isLE (A : DerivedCategory D) (b : ℤ) [A.IsLE b] (d : ℕ) :
    ((negativeAmplitudeShift (D := D) d).obj A).IsLE (b + (d : ℤ)) :=
  t.isLE_shift A b (-(d : ℤ)) (b + (d : ℤ)) (by omega)

/-- The same two-step native shifts compose to their earned sum. -/
def negativeAmplitudeShiftCompIso (d₁ d₂ : ℕ) :
    negativeAmplitudeShift (D := D) d₁ ⋙ negativeAmplitudeShift (D := D) d₂ ≅
      negativeAmplitudeShift (D := D) (d₁ + d₂) :=
  (shiftFunctorAdd' (DerivedCategory D) (-(d₁ : ℤ)) (-(d₂ : ℤ))
    (-((d₁ + d₂ : ℕ) : ℤ)) (by omega)).symm

/-- The actual output object at upper-amplitude allowance d. -/
def shiftedTailBoundaryOutput (M : D) (d : ℕ) : DerivedCategory D :=
  (negativeAmplitudeShift (D := D) d).obj (shiftedTailBoundaryInput M)

theorem shiftedTailBoundaryOutput_isLE (M : D) (d : ℕ) :
    (shiftedTailBoundaryOutput M d).IsLE ((d : ℤ) - 1) := by
  letI := shiftedTailBoundaryInput_isLE M
  exact t.isLE_shift (shiftedTailBoundaryInput M) (-1) (-(d : ℤ)) ((d : ℤ) - 1) (by omega)

theorem shiftedTailBoundaryOutput_isGE (M : D) (d : ℕ) :
    (shiftedTailBoundaryOutput M d).IsGE ((d : ℤ) - 1) := by
  letI := shiftedTailBoundaryInput_isGE M
  exact t.isGE_shift (shiftedTailBoundaryInput M) (-1) (-(d : ℤ)) ((d : ℤ) - 1) (by omega)

/-- Native shift, truncation inclusion and single-object homology compute the actual boundary group. -/
def shiftedTailBoundaryCohomologyIso (M : D) (d : ℕ) :
    (H ((d : ℤ) - 1)).obj (shiftedTailBoundaryOutput M d) ≅ M :=
  ((H 0).shiftIso (-(d : ℤ)) ((d : ℤ) - 1) (-1) (by omega)).app
      (shiftedTailBoundaryInput M) ≪≫
    (H (-1)).mapIso (shiftedTailBoundaryInclusionIso M) ≪≫
    ((H 0).shiftIso 2 (-1) 1 (by decide)).app (shiftedTailBoundaryOriginal M) ≪≫
    (singleFunctorCompHomologyFunctorIso D 1).app M

/-- Degree three is strictly above the native d=3 upper bound. -/
theorem shiftedTailBoundary_dimensionThree_H3_zero (M : D) :
    IsZero ((H 3).obj (shiftedTailBoundaryOutput M 3)) := by
  letI := shiftedTailBoundaryOutput_isLE M 3
  exact (shiftedTailBoundaryOutput M 3).isZero_of_isLE 2 3 (by decide)

/-- A nonzero coefficient object gives an actual nonzero degree-three group at d=4. -/
theorem shiftedTailBoundary_dimensionFour_H3_not_zero
    (M : D) (hM : ¬ IsZero M) :
    ¬ IsZero ((H 3).obj (shiftedTailBoundaryOutput M 4)) := by
  intro hz
  exact hM (IsZero.of_iso hz (shiftedTailBoundaryCohomologyIso M 4).symm)

/-- The concrete d=4 output cannot be assigned the stronger d=3 bound. -/
theorem shiftedTailBoundary_dimensionFour_not_isLE_two
    (M : D) (hM : ¬ IsZero M) :
    ¬ (shiftedTailBoundaryOutput M 4).IsLE 2 := by
  intro h
  letI := h
  exact shiftedTailBoundary_dimensionFour_H3_not_zero M hM
    ((shiftedTailBoundaryOutput M 4).isZero_of_isLE 2 3 (by decide))

end CategoryTheory.DerivedCategory

namespace CategoryTheory.DerivedCategory.ModTwoBoundary

universe wB

abbrev M : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 2)

theorem coefficient_not_isZero : ¬ IsZero M := by
  intro h
  have hid : (𝟙 M : M ⟶ M) = 0 := h.eq_of_src _ _
  have hone : (1 : ZMod 2) = 0 := by
    simpa using congrArg (fun f : M ⟶ M => f.hom (1 : ZMod 2)) hid
  exact one_ne_zero hone

variable [HasDerivedCategory.{wB} AddCommGrpCat.{0}]

/-- This actual modulus-two object has the native d=4 bound and a nonzero degree-three group. -/
theorem actual_dimensionFour_boundary :
    (shiftedTailBoundaryOutput M 4).IsLE 3 ∧
      ¬ IsZero ((homologyFunctor AddCommGrpCat.{0} 3).obj (shiftedTailBoundaryOutput M 4)) :=
  ⟨shiftedTailBoundaryOutput_isLE M 4,
    shiftedTailBoundary_dimensionFour_H3_not_zero M coefficient_not_isZero⟩

/-- The same original coefficient and literal shifted truncation give zero degree three at d=3. -/
theorem actual_dimensionThree_boundary :
    IsZero ((homologyFunctor AddCommGrpCat.{0} 3).obj (shiftedTailBoundaryOutput M 3)) :=
  shiftedTailBoundary_dimensionThree_H3_zero M

end CategoryTheory.DerivedCategory.ModTwoBoundary
