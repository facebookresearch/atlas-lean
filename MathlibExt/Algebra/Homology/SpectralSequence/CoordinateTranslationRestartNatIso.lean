/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTranslationRestartCoherence
import Mathlib.Tactic

/-! # The actual natural isomorphism of coordinate and finite-restart readouts -/

@[expose] public section
noncomputable section
set_option autoImplicit false

universe u v

namespace CategoryTheory.SpectralSequence

open Category Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]

/-- Restart followed by coordinate readout is the canonical natural infinity comparison. -/
def coordinateTranslateRestartReadoutNatIso
    (w : ℤ → ℤ × ℤ) (r₀ : ℤ) (t p : ℤ × ℤ) (N : ℕ) :
    coordinateTranslateFunctor (C := C) w r₀ t ⋙ nativeInfinityPageFunctor p ≅
      restrictStartFunctor (C := C) (c := fun r => ComplexShape.up' (w r))
        (r₀ := r₀) (r₁ := r₀ + (N : ℤ)) (by omega) ⋙ nativeInfinityPageFunctor (p - t) :=
  NatIso.ofComponents
    (fun E => nativeInfinityRestrictStartIso (coordinateTranslate E t) p N ≪≫
      coordinateTranslateInfinityIso
        (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) t p)
    (fun f => by
      simpa only [Iso.trans_hom, Category.assoc] using
        coordinateTranslateRestartReadout_naturality f t p N)

/-- Coordinate readout followed by restart gives the same canonical natural comparison. -/
def coordinateTranslateThenRestartReadoutNatIso
    (w : ℤ → ℤ × ℤ) (r₀ : ℤ) (t p : ℤ × ℤ) (N : ℕ) :
    coordinateTranslateFunctor (C := C) w r₀ t ⋙ nativeInfinityPageFunctor p ≅
      restrictStartFunctor (C := C) (c := fun r => ComplexShape.up' (w r))
        (r₀ := r₀) (r₁ := r₀ + (N : ℤ)) (by omega) ⋙ nativeInfinityPageFunctor (p - t) :=
  NatIso.ofComponents
    (fun E => coordinateTranslateInfinityIso E t p ≪≫ nativeInfinityRestrictStartIso E (p - t) N)
    (fun f => by
      change nativeInfinityMap (coordinateTranslateMap f t) p ≫
          ((coordinateTranslateInfinityIso _ t p).hom ≫
            (nativeInfinityRestrictStartIso _ (p - t) N).hom) =
        ((coordinateTranslateInfinityIso _ t p).hom ≫
          (nativeInfinityRestrictStartIso _ (p - t) N).hom) ≫ _
      rw [← Category.assoc, coordinateTranslateInfinityIso_naturality, Category.assoc,
        nativeInfinityRestrictStartIso_naturality, ← Category.assoc])

/-- The actual commuting square holds as an equality of the two natural isomorphisms. -/
theorem coordinateTranslateRestartReadoutNatIso_eq
    (w : ℤ → ℤ × ℤ) (r₀ : ℤ) (t p : ℤ × ℤ) (N : ℕ) :
    coordinateTranslateRestartReadoutNatIso (C := C) w r₀ t p N =
      coordinateTranslateThenRestartReadoutNatIso (C := C) w r₀ t p N := by
  apply Iso.ext
  ext E
  exact coordinateTranslate_nativeInfinityRestrictStartIso_hom E t p N

end CategoryTheory.SpectralSequence
