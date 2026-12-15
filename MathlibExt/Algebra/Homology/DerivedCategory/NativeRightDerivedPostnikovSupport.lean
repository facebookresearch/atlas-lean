/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikov
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusLeftTExact
import Mathlib.Tactic

/-!
# Support of the native right-derived Postnikov pages

An original lower bound makes every interval with upper end below that
bound zero. For a connective input this gives the first-quadrant row
condition. The other first-quadrant condition follows because a two-sided
interval retains its lower t-bound and the actual right-derived functor
is left t-exact. These are vanishing statements for the original intervals,
not assumptions about a spectral-sequence comparison.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits ComposableArrows
open CategoryTheory.Triangulated.TStructure

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- A native interval below the original input bound has zero derived
homology in every degree. -/
theorem nativeRightDerivedPostnikov_H_isZero_of_upper_le
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a]
    (i j : EInt) (hij : i ≤ j) (hj : j ≤ (a : EInt)) (n : ℤ) :
    IsZero (((nativeRightDerivedPostnikovSpectralObject F X).H n).obj
      (mk₁ (homOfLE hij))) := by
  rw [nativeRightDerivedPostnikovSpectralObject_H_obj]
  exact (DerivedCategory.Plus.homologyFunctor D n).map_isZero
    (F.rightDerivedFunctorPlus.map_isZero
      (nativePostnikovInterval_isZero_of_lower
        (DerivedCategory.Plus.TStructure.t (C := C)) X a i j hj))

/-- The original interval's lower t-bound is preserved by the actual
right-derived functor, so homology below it vanishes. -/
theorem nativeRightDerivedPostnikov_H_isZero_of_degree_lt
    (X : DerivedCategory.Plus C) (i j : EInt) (hij : i ≤ j)
    (n : ℤ) (hi : (n : EInt) < i) :
    IsZero (((nativeRightDerivedPostnikovSpectralObject F X).H n).obj
      (mk₁ (homOfLE hij))) := by
  have hni : ((n+1 : ℤ) : EInt) ≤ i := by
    induction i using WithBotTop.rec with
    | bot => simp at hi
    | coe i =>
      have hni : n < i := by simpa using hi
      simpa using (show n+1 ≤ i from by omega)
    | top => exact le_top
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  let B := nativePostnikovInterval t X i j
  letI : B.IsGE (n+1) :=
    t.isGE_eTruncGE_obj_obj (n+1) i hni ((t.eTruncLT.obj j).obj X)
  rw [nativeRightDerivedPostnikovSpectralObject_H_obj]
  exact F.isZero_rightDerivedFunctorPlus_homology_of_lt B (n+1) n (by omega)

/-- A connective original input earns the native first-quadrant
conditions directly from its actual interval support. -/
instance nativeRightDerivedPostnikov_isFirstQuadrant
    (X : DerivedCategory.Plus C) [X.IsGE 0] :
    (nativeRightDerivedPostnikovSpectralObject F X).IsFirstQuadrant where
  isZero₁ i j hij hj n :=
    nativeRightDerivedPostnikov_H_isZero_of_upper_le F X 0 i j hij hj n
  isZero₂ i j hij n hi :=
    nativeRightDerivedPostnikov_H_isZero_of_degree_lt F X i j hij n hi

/-- The first-quadrant native sequence of a connective original input,
with the same original interval spectral object. -/
abbrev nativeRightDerivedPostnikovSpectralSequenceNat
    (X : DerivedCategory.Plus C) [X.IsGE 0] :=
  (nativeRightDerivedPostnikovSpectralObject F X).E₂SpectralSequenceNat

end CategoryTheory.Functor
