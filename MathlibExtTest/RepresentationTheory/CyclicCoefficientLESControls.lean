/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CyclicSquareCoefficientBoundary
import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicCoefficientLES
import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicConnectingLiftDiagrams
import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicAugmentationLES
import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicLESDiagrams

/-!
# Genuine cyclic coefficient LES controls

The sequences are the actual subtype/quotient sequences over ℤ/16 and ℤ/25.
Odd connecting classes are nonzero, even connecting maps vanish, and actual
noninvertible scalar diagrams retain naturality. The regular augmentation
sequence tests the connecting isomorphism and periodicity with nontrivial action.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits
open Rep.FiniteCyclicGroup Rep.FiniteCyclicGroup.PositiveOrder
open Rep.FiniteCyclicGroup.PositiveOrder.SquareBoundary

namespace CyclicCoefficientLESControls

example (R : Type u) [CommRing R] (n : ℕ) [NeZero n]
    (V : ModuleCat.{u} R) (I : Submodule R V) : (submoduleTrivialSequence n V I).ShortExact :=
  submoduleTrivialShortExact n V I

example : (Sequence 4).ShortExact := shortExact 4
example : (Sequence 5).ShortExact := shortExact 5

example : (4 : Ring 4) ≠ 0 ∧ (4 : Ring 4) * 4 = 0 := by decide
example : (5 : Ring 5) ≠ 0 ∧ (5 : Ring 5) * 5 = 0 := by decide

example (i : ℕ) (hi : Odd i) :
    (groupCohomology.δ (shortExact 4) i (i + 1) rfl).hom (quotientUnitClass 4 i hi) ≠ 0 :=
  connecting_odd_unit_ne_zero 4 (by decide) i hi

example (i : ℕ) (hi : Odd i) :
    (groupCohomology.δ (shortExact 5) i (i + 1) rfl).hom (quotientUnitClass 5 i hi) ≠ 0 :=
  connecting_odd_unit_ne_zero 5 (by decide) i hi

example (i : ℕ) (hi : Odd i) :
    (groupCohomology.δ (shortExact 4) i (i + 1) rfl).hom (quotientUnitClass 4 i hi) =
      trivialEvenClass 4 (ModuleCat.of (Ring 4) (orderIdeal 4)) (i + 1)
        (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hi)) (orderElement 4) :=
  connecting_odd_unit 4 i hi

example (i : ℕ) [NeZero i] (hi : Even i) : groupCohomology.δ (shortExact 4) i (i + 1) rfl = 0 :=
  connecting_even_zero 4 i hi

example (i : ℕ) [NeZero i] (hi : Even i) : groupCohomology.δ (shortExact 5) i (i + 1) rfl = 0 :=
  connecting_even_zero 5 i hi

example : groupCohomology.δ (shortExact 4) 0 1 rfl = 0 := connecting_zero 4
example : groupCohomology.δ (shortExact 5) 0 1 rfl = 0 := connecting_zero 5

-- This middle coefficient map is actual, nonidentity and noninvertible.
example : (scalarDiagram 4 (2 : Ring 4)).τ₂.hom (1 : Ring 4) ≠ 0 := by
  change (2 : Ring 4) * 1 ≠ 0
  decide

example : ¬ Function.Injective (scalarDiagram 4 (2 : Ring 4)).τ₂.hom := by
  intro h
  have hz : (scalarDiagram 4 (2 : Ring 4)).τ₂.hom (8 : Ring 4) =
      (scalarDiagram 4 (2 : Ring 4)).τ₂.hom 0 := by
    change (2 : Ring 4) * 8 = (2 : Ring 4) * 0
    decide
  exact (by decide : (8 : Ring 4) ≠ 0) (h hz)

-- Its quotient action still gives a nonzero actual odd connecting class.
example (i : ℕ) (hi : Odd i) :
    (groupCohomology.δ (shortExact 4) i (i + 1) rfl).hom
      ((groupCohomology.map (MonoidHom.id (Group 4)) (scalarDiagram 4 (2 : Ring 4)).τ₃ i).hom
        (quotientUnitClass 4 i hi)) ≠ 0 := by
  rw [connecting_scalar_unit]
  apply (trivialEvenClass_eq_zero_iff 4 (ModuleCat.of (Ring 4) (orderIdeal 4)) (i + 1)
    (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hi)) (scalarOrderElement 4 (2 : Ring 4))).not.mpr
  rintro ⟨x, hx⟩
  have hz : scalarOrderElement 4 (2 : Ring 4) = 0 := hx.symm.trans (orderIdeal_torsion 4 x)
  exact (by decide : (2 : Ring 4) * 4 ≠ 0) (congrArg Subtype.val hz)

example : (scalarDiagram 5 (5 : Ring 5)).τ₂.hom (1 : Ring 5) ≠ 0 := by
  change (5 : Ring 5) * 1 ≠ 0
  decide

-- A different nonzero middle map annihilates the connecting class through the genuine diagram.
example (i : ℕ) (hi : Odd i) :
    (groupCohomology.δ (shortExact 5) i (i + 1) rfl).hom
      ((groupCohomology.map (MonoidHom.id (Group 5)) (scalarDiagram 5 (5 : Ring 5)).τ₃ i).hom
        (quotientUnitClass 5 i hi)) = 0 := by
  rw [connecting_scalar_unit]
  apply (trivialEvenClass_eq_zero_iff 5 (ModuleCat.of (Ring 5) (orderIdeal 5)) (i + 1)
    (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hi)) (scalarOrderElement 5 (5 : Ring 5))).mpr
  refine ⟨0, ?_⟩
  apply Subtype.ext
  change (0 : Ring 5) = 5 * 5
  decide

example :
    groupCohomology.δ (shortExact 4) 5 6 rfl ≫
        (evenCoefficientPeriodicityIso (generator 4) (generator_generates 4)
          (Sequence 4).X₁ 4 (by decide)).hom =
      (oddCoefficientPeriodicityIso (generator 4) (generator_generates 4)
        (Sequence 4).X₃ 3 (by decide)).hom ≫ groupCohomology.δ (shortExact 4) 3 4 rfl :=
  nativeConnecting_odd_periodicity (generator 4) (generator_generates 4) (shortExact 4) 3 (by decide)

example : (normConnectingLeftSequence (generator 4) (generator_generates 4) (shortExact 4)).Exact :=
  normConnectingLeftSequence_exact _ _ _

example : (differenceConnectingRightSequence (generator 5) (generator_generates 5) (shortExact 5)).Exact :=
  differenceConnectingRightSequence_exact _ _ _

example : (oddCoefficientMiddleSequence (generator 5) (generator_generates 5) (Sequence 5)).Exact :=
  oddCoefficientMiddleSequence_exact _ _ (shortExact 5)

example :
    normConnectingLeftSequence (generator 4) (generator_generates 4) (shortExact 4) ⟶
      normConnectingLeftSequence (generator 4) (generator_generates 4) (shortExact 4) :=
  normConnectingLeftDiagram (generator 4) (generator_generates 4) (scalarDiagram 4 (2 : Ring 4))
    (shortExact 4) (shortExact 4)

-- The regular augmentation middle term carries the actual nontrivial regular action.
example : (augmentationCoefficientSequence (Ring 5) (G := Group 5)).ShortExact :=
  augmentationCoefficientShortExact _

example :
    groupCohomology (Rep.trivial (Ring 5) (Group 5) (Ring 5)) 2 ≅
      groupCohomology (kernel (regularCoefficientAugmentation (Ring 5) (G := Group 5))) 3 :=
  augmentationConnectingIso (Ring 5) (generator 5) (generator_generates 5) 2

example :
    (groupCohomology.δ (augmentationCoefficientShortExact (Ring 5) (G := Group 5)) 2 3 rfl).hom
      (trivialEvenClass 5 (Coefficient 5) 2 (by decide) (1 : Ring 5)) ≠ 0 := by
  let e := augmentationConnectingIso (Ring 5) (generator 5) (generator_generates 5) 2
  have hz : trivialEvenClass 5 (Coefficient 5) 2 (by decide) (1 : Ring 5) ≠ 0 := by
    apply (trivialEvenClass_eq_zero_iff 5 (Coefficient 5) 2 (by decide) (1 : Ring 5)).not.mpr
    decide
  intro h
  apply hz
  apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  simpa only [map_zero] using h

example :
    groupCohomology.δ (augmentationCoefficientShortExact (Ring 5) (G := Group 5)) 4 5 rfl ≫
        (oddCoefficientPeriodicityIso (generator 5) (generator_generates 5)
          (augmentationCoefficientSequence (Ring 5)).X₁ 3 (by decide)).hom =
      (evenCoefficientPeriodicityIso (generator 5) (generator_generates 5)
        (augmentationCoefficientSequence (Ring 5)).X₃ 2 (by decide)).hom ≫
          groupCohomology.δ (augmentationCoefficientShortExact (Ring 5)) 2 3 rfl :=
  nativeConnecting_even_periodicity (generator 5) (generator_generates 5)
    (augmentationCoefficientShortExact (Ring 5)) 2 (by decide)

end CyclicCoefficientLESControls
