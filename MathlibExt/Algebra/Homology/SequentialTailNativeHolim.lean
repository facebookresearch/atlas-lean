/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialTailDifference
public import MathlibExt.Algebra.Homology.NativeKernelFiber

/-!
# The actual native shifted-cone holim map to a finite tail

The original tail selection square is an actual morphism of the native
product-difference arrows. The existing shifted-cone fiber functor gives
its original holim map. Both native fiber coordinates are exactly the
original product selection maps, including the adjacent-degree component.

Native coordinate extensionality proves naturality for original tower
maps. This file constructs the actual operator map; cofinal invariance
and unit agreement are earned separately from the native Rlim comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialTailNativeHolim

universe u v

variable (k : ℕ) {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  (K : ℕᵒᵖ ⥤ CochainComplex C ℤ)

abbrev tail := SequentialTailDifference.tail k K

def arrow : Arrow.mk (sequentialDifference K) ⟶ Arrow.mk (sequentialDifference (tail k K)) :=
  Arrow.homMk (SequentialTailDifference.selection k K) (SequentialTailDifference.selection k K)
    (SequentialTailDifference.difference_selection k K).symm

/-- The original native fiber map is used without rebuilding a cone,
product or cofinal model. -/
def map : sequentialHomotopyLimit K ⟶ sequentialHomotopyLimit (tail k K) :=
  NativeKernelFiber.map (sequentialDifference K) (sequentialDifference (tail k K)) (arrow k K)

@[reassoc]
theorem map_first (q : ℤ) :
    (map k K).f q ≫ NativeKernelFiber.first (sequentialDifference (tail k K)) q =
      NativeKernelFiber.first (sequentialDifference K) q ≫
        (SequentialTailDifference.selection k K).f q := by
  simpa only [map, arrow, Arrow.homMk_left] using
    NativeKernelFiber.map_first (sequentialDifference K) (sequentialDifference (tail k K)) (arrow k K) q

@[reassoc]
theorem map_second (q : ℤ) :
    (map k K).f q ≫ NativeKernelFiber.second (sequentialDifference (tail k K)) q =
      NativeKernelFiber.second (sequentialDifference K) q ≫
        (SequentialTailDifference.selection k K).f (q - 1) := by
  simpa only [map, arrow, Arrow.homMk_right] using
    NativeKernelFiber.map_second (sequentialDifference K) (sequentialDifference (tail k K)) (arrow k K) q

@[reassoc]
theorem naturality {L : ℕᵒᵖ ⥤ CochainComplex C ℤ} (f : K ⟶ L) :
    sequentialHomotopyLimitMap f ≫ map k L =
      map k K ≫ sequentialHomotopyLimitMap
        (Functor.whiskerLeft (SequentialCofinalIndex.tail k).functor f) := by
  ext q
  apply NativeKernelFiber.ext_to (sequentialDifference (tail k L)) q
  · have h := congrArg (fun g => g.f q) (SequentialTailDifference.selection_naturality k K f)
    simp only [HomologicalComplex.comp_f] at h
    simp only [HomologicalComplex.comp_f, Category.assoc, map_first,
      NativeSequentialHolimCoordinates.map_first, map_first_assoc]
    exact congrArg (fun g => NativeKernelFiber.first (sequentialDifference K) q ≫ g) h
  · have h := congrArg (fun g => g.f (q - 1)) (SequentialTailDifference.selection_naturality k K f)
    simp only [HomologicalComplex.comp_f] at h
    simp only [HomologicalComplex.comp_f, Category.assoc, map_second,
      NativeSequentialHolimCoordinates.map_second, map_second_assoc]
    exact congrArg (fun g => NativeKernelFiber.second (sequentialDifference K) q ≫ g) h

end CochainComplex.SequentialTailNativeHolim
