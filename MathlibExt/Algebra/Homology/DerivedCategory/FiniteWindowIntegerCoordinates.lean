/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.FiniteCohomologicalWindowComposition
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Tactic.NormNum

/-!
# Integer coordinates on a genuinely unbounded finite-window example

The native zero-differential complex has ℤ in every integer degree. Its
derived object is neither bounded above nor bounded below, and every
cohomology object has a nonzero class with coordinate one. Identity
windows retain the class in degree n. A shift by s instead requires
input degree n+s; shifts ±2 exhibit wrong-window vanishing at opposite
integer thresholds while the correctly selected classes remain nonzero.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DerivedCategory.FiniteWindow.IntegerCoordinates

universe w
local notation "MC" => ModuleCat.{0} ℤ
variable [HasDerivedCategory.{w} MC]

/-- The native complex with an integer module in every degree and every differential zero. -/
def complex : CochainComplex MC ℤ :=
  CochainComplex.of (fun _ => ModuleCat.of ℤ ℤ) (fun _ => 0) (by intro n; simp)

theorem complex_d (i j : ℤ) : complex.d i j = 0 := by
  simp [complex, CochainComplex.of.d]

private def complexHomologyIso (n : ℤ) : complex.homology n ≅ ModuleCat.of ℤ ℤ :=
  (ShortComplex.HomologyData.ofZeros (complex.sc n) (complex_d _ _) (complex_d _ _)).left.homologyIso

def object : DerivedCategory MC := Q.obj complex

/-- Native localization and native zero-differential homology give the actual coordinate chart. -/
def cohomologyIso (n : ℤ) : (homologyFunctor MC n).obj object ≅ ModuleCat.of ℤ ℤ :=
  (homologyFunctorFactors MC n).app complex ≪≫ complexHomologyIso n

def degreeClass (n : ℤ) : (homologyFunctor MC n).obj object := (cohomologyIso n).inv (1 : ℤ)

theorem degreeClass_coordinate (n : ℤ) : (cohomologyIso n).hom (degreeClass n) = (1 : ℤ) :=
  congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f (1 : ℤ)) (cohomologyIso n).inv_hom_id

theorem degreeClass_ne_zero (n : ℤ) : degreeClass n ≠ 0 := by
  intro h
  have hv := congrArg (fun x => (cohomologyIso n).hom x) h
  rw [degreeClass_coordinate, map_zero] at hv
  norm_num at hv

/-- A nonzero class one degree below each proposed lower bound rules that bound out. -/
theorem object_not_isGE (a : ℤ) : ¬ object.IsGE a := by
  intro h
  letI := h
  have hzero := DerivedCategory.isZero_of_isGE object a (a - 1) (by omega)
  letI := ModuleCat.subsingleton_of_isZero hzero
  exact degreeClass_ne_zero (a - 1) (Subsingleton.elim _ _)

/-- A nonzero class one degree above each proposed upper bound rules that bound out. -/
theorem object_not_isLE (b : ℤ) : ¬ object.IsLE b := by
  intro h
  letI := h
  have hzero := DerivedCategory.isZero_of_isLE object b (b + 1) (by omega)
  letI := ModuleCat.subsingleton_of_isZero hzero
  exact degreeClass_ne_zero (b + 1) (Subsingleton.elim _ _)

def identityWindowIso (n : ℤ) : (homologyFunctor MC n).obj object ≅
    (homologyFunctor MC n).obj ((window n n).obj object) := by
  simpa only [sub_zero] using canonicalIso (𝟭 (DerivedCategory MC)) 0 0 n object

def identityWindowClass (n : ℤ) : (homologyFunctor MC n).obj ((window n n).obj object) :=
  (identityWindowIso n).hom (degreeClass n)

theorem identityWindowClass_readback (n : ℤ) :
    (identityWindowIso n).inv (identityWindowClass n) = degreeClass n :=
  congrArg (fun f => f (degreeClass n)) (identityWindowIso n).hom_inv_id

theorem identityWindowClass_ne_zero (n : ℤ) : identityWindowClass n ≠ 0 := by
  intro h
  have hv := congrArg (fun x => (identityWindowIso n).inv x) h
  rw [identityWindowClass_readback, map_zero] at hv
  exact degreeClass_ne_zero n hv

/-- Cutting the upper endpoint one degree too early really kills Hⁿ. -/
theorem identity_wrong_upper_isZero (n : ℤ) :
    IsZero ((homologyFunctor MC n).obj ((window n (n - 1)).obj object)) :=
  DerivedCategory.isZero_of_isLE _ (n - 1) n (by omega)

/-- Cutting the lower endpoint one degree too late also really kills Hⁿ. -/
theorem identity_wrong_lower_isZero (n : ℤ) :
    IsZero ((homologyFunctor MC n).obj ((window (n + 1) (n + 1)).obj object)) :=
  DerivedCategory.isZero_of_isGE _ (n + 1) n (by omega)

/-- The native shift sequence records the actual input degree n+s. -/
def shiftedCohomologyIso (s n : ℤ) :
    (homologyFunctor MC n).obj ((shiftFunctor (DerivedCategory MC) s).obj object) ≅
      ModuleCat.of ℤ ℤ :=
  ((homologyFunctor MC 0).shiftIso s n (n + s) (by omega)).app object ≪≫ cohomologyIso (n + s)

def shiftedClass (s n : ℤ) :
    (homologyFunctor MC n).obj ((shiftFunctor (DerivedCategory MC) s).obj object) :=
  (shiftedCohomologyIso s n).inv (1 : ℤ)

theorem shiftedClass_coordinate (s n : ℤ) :
    (shiftedCohomologyIso s n).hom (shiftedClass s n) = (1 : ℤ) :=
  congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f (1 : ℤ))
    (shiftedCohomologyIso s n).inv_hom_id

theorem shiftedClass_ne_zero (s n : ℤ) : shiftedClass s n ≠ 0 := by
  intro h
  have hv := congrArg (fun x => (shiftedCohomologyIso s n).hom x) h
  rw [shiftedClass_coordinate, map_zero] at hv
  norm_num at hv

/-- Structural shift amplitude selects the correct singleton window [n+s,n+s]. -/
def shiftedWindowIso (s n : ℤ) :
    (homologyFunctor MC n).obj ((shiftFunctor (DerivedCategory MC) s).obj object) ≅
      (homologyFunctor MC n).obj ((shiftFunctor (DerivedCategory MC) s).obj
        ((window (n + s) (n + s)).obj object)) :=
  comparisonIso (shiftFunctor (DerivedCategory MC) s) (-s) (-s) n (n + s) (n + s)
    (by omega) (by omega) object

def shiftedWindowClass (s n : ℤ) := (shiftedWindowIso s n).hom (shiftedClass s n)

theorem shiftedWindowClass_ne_zero (s n : ℤ) : shiftedWindowClass s n ≠ 0 := by
  intro h
  have hv := congrArg (fun x => (shiftedWindowIso s n).inv x) h
  have hr := congrArg (fun f => f (shiftedClass s n)) (shiftedWindowIso s n).hom_inv_id
  change (shiftedWindowIso s n).inv (shiftedWindowClass s n) = shiftedClass s n at hr
  rw [hr, map_zero] at hv
  exact shiftedClass_ne_zero s n hv

/-- For shift +2 and output -1, using input -1 instead of +1 kills the value. -/
theorem shift_two_wrong_window_isZero : IsZero ((homologyFunctor MC (-1)).obj
    ((shiftFunctor (DerivedCategory MC) 2).obj ((window (-1) (-1)).obj object))) := by
  letI := StructuralAmplitude.isLE_obj (shiftFunctor (DerivedCategory MC) 2) (-2) (-2)
    ((window (-1) (-1)).obj object) (-1)
  exact DerivedCategory.isZero_of_isLE _ (-3) (-1) (by decide)

/-- For shift -2 and output +1, using input +1 instead of -1 kills the value. -/
theorem shift_neg_two_wrong_window_isZero : IsZero ((homologyFunctor MC 1).obj
    ((shiftFunctor (DerivedCategory MC) (-2)).obj ((window 1 1).obj object))) := by
  letI := StructuralAmplitude.isGE_obj (shiftFunctor (DerivedCategory MC) (-2)) 2 2
    ((window 1 1).obj object) 1
  exact DerivedCategory.isZero_of_isGE _ 3 1 (by decide)

end DerivedCategory.FiniteWindow.IntegerCoordinates
