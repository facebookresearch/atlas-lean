/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.TargetTransportIdentity
public import MathlibExt.Algebra.Homology.SpectralSequence.TargetInfinityCoefficientCoherence
public import MathlibExtTest.Homology.NativeInfinityExactForgetModSixTests

/-! # Composed coefficient maps on the original exact-forgetful ZMod-six model

The coefficient-two natural transformation gives exactly the original
nonzero, nonmonic mapped native infinity map. Vertical composition retains
its actual two-fold composition and the original coefficient readout.
No new sequence or coefficient object is introduced.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.SpectralSequence.NativeInfinityTargetCoherenceModSix

open CategoryTheory.SpectralSequence.NativeInfinityModSix
open CategoryTheory.SpectralSequence.NativeInfinityExactForgetModSix

local instance : coefficientForget.Additive where
  map_add {X Y} {f g} := rfl

/-- The original coefficient-two transformation on the actual native forgetful functor. -/
def coefficientTwo : coefficientForget ⟶ coefficientForget := (2 : ℤ) • 𝟙 _

/-- The actual coefficient transformer gives exactly the original mapped native morphism. -/
theorem coefficientTwo_nativeMap :
    Functor.mapSpectralSequenceNatTrans coefficientTwo originalSequence = mappedTwoMap := by
  apply hom_ext
  intro r hr
  apply HomologicalComplex.hom_ext
  intro pq
  change (2 : ℤ) • 𝟙 (coefficientForget.obj (originalComplex.X pq)) =
    coefficientForget.map ((2 : ℤ) • 𝟙 (originalComplex.X pq))
  rw [coefficientForget.map_zsmul, coefficientForget.map_id]

/-- The original coefficient composite has exactly the original two-fold native infinity map. -/
theorem coefficientTwo_comp_infinity :
    nativeInfinityMap
      (Functor.mapSpectralSequenceNatTrans (coefficientTwo ≫ coefficientTwo)
        originalSequence) 0 =
      nativeInfinityMap mappedTwoMap 0 ≫ nativeInfinityMap mappedTwoMap 0 := by
  rw [nativeTargetInfinityCoefficient_comp, coefficientTwo_nativeMap]

/-- The composed native infinity map retains the twice-composed original coefficient readout. -/
theorem coefficientTwo_comp_readout :
    nativeInfinityMap
        (Functor.mapSpectralSequenceNatTrans (coefficientTwo ≫ coefficientTwo)
          originalSequence) 0 ≫ mappedReadout.hom =
      mappedReadout.hom ≫ coefficientForget.map scalarTwo ≫
        coefficientForget.map scalarTwo := by
  rw [coefficientTwo_comp_infinity]
  simp only [Category.assoc]
  rw [mappedTwoMap_readout, ← Category.assoc, mappedTwoMap_readout, Category.assoc]

/-- The original coefficient comparison square also retains the actual two-fold composite. -/
theorem coefficientTwo_comp_square :
    coefficientTwo.app (nativeInfinityPage originalSequence 0) ≫
        coefficientTwo.app (nativeInfinityPage originalSequence 0) ≫
          (nativeTargetInfinityIso coefficientForget originalSequence 0).hom =
      (nativeTargetInfinityIso coefficientForget originalSequence 0).hom ≫
        nativeInfinityMap mappedTwoMap 0 ≫ nativeInfinityMap mappedTwoMap 0 := by
  simpa only [coefficientTwo_nativeMap] using
    nativeTargetInfinityIso_coefficient_comp coefficientTwo coefficientTwo originalSequence 0

/-- This coefficient transformation still has a genuine nonzero original infinity map. -/
theorem coefficientTwo_infinity_ne_zero :
    nativeInfinityMap (Functor.mapSpectralSequenceNatTrans coefficientTwo originalSequence) 0 ≠
      0 := by
  rw [coefficientTwo_nativeMap]
  exact mappedTwoMap_ne_zero

/-- Its genuine nonmonic behavior is retained by the coefficient transformer. -/
theorem coefficientTwo_infinity_not_mono :
    ¬ Mono (nativeInfinityMap
      (Functor.mapSpectralSequenceNatTrans coefficientTwo originalSequence) 0) := by
  rw [coefficientTwo_nativeMap]
  exact mappedTwoMap_not_mono

example :
    nativeInfinityMap (Functor.mapSpectralSequenceNatTrans coefficientTwo originalSequence) 0 ≠
      0 :=
  coefficientTwo_infinity_ne_zero

example :
    ¬ Mono (nativeInfinityMap
      (Functor.mapSpectralSequenceNatTrans coefficientTwo originalSequence) 0) :=
  coefficientTwo_infinity_not_mono

example :
    nativeInfinityMap
      (Functor.mapSpectralSequenceNatTrans (coefficientTwo ≫ coefficientTwo)
        originalSequence) 0 =
      nativeInfinityMap mappedTwoMap 0 ≫ nativeInfinityMap mappedTwoMap 0 :=
  coefficientTwo_comp_infinity

example :
    nativeInfinityMap
        (Functor.mapSpectralSequenceNatTrans (coefficientTwo ≫ coefficientTwo)
          originalSequence) 0 ≫ mappedReadout.hom =
      mappedReadout.hom ≫ coefficientForget.map scalarTwo ≫
        coefficientForget.map scalarTwo :=
  coefficientTwo_comp_readout

end CategoryTheory.SpectralSequence.NativeInfinityTargetCoherenceModSix

