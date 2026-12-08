/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.ElementEulerMinimalPrimes
import all MathlibExt.Algebra.Homology.ElementEulerMinimalPrimes

/-! Original unit and unrestricted signed-swap checks for the complete minimal-prime Euler formula. -/

@[expose] public section
noncomputable section

open Module

universe u

namespace MathlibExtTest.Algebra.Homology.ElementEulerMinimalPrimesTests

open Classical in
/-- An original unit has both zero original Euler value and zero complete
minimal-prime sum; no maximal-ideal membership is supplied. -/
theorem original_unit_complete_sum_zero
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (r : R) (hu : IsUnit r) (hdim : Module.supportDim R R ≤ 1)
    (h : Module.ElementEulerFiniteLength R R r) :
    Module.elementEulerCharacteristic R R r h = 0 ∧
      (∑ᶠ p : PrimeSpectrum R, if IsMin p then
        if r ∈ p.asIdeal then 0 else
          ((Module.length (Localization.AtPrime p.asIdeal)
            (LocalizedModule p.asIdeal.primeCompl R)).toNat : ℤ) *
              (Module.length R ((R ⧸ p.asIdeal) ⧸
                (LinearMap.lsmul R (R ⧸ p.asIdeal) r).range)).toNat
        else 0) = 0 := by
  have hz := unitEuler_eq_zero R R r h hu
  have hsum := elementEulerCharacteristic_eq_finsum_minimal_full R r hdim h
  exact ⟨hz, hsum.symm.trans hz⟩

open Classical in
/-- Arbitrary original numerator and denominator swap with the same negative
complete minimal-prime Euler sum, including either unit branch. -/
theorem swapped_arbitrary_original_Euler_sum
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (a b : R) (hdim : Module.supportDim R R ≤ 1)
    (hA : Module.ElementEulerFiniteLength R R a) (hB : Module.ElementEulerFiniteLength R R b) :
    Module.elementEulerCharacteristic R R b hB - Module.elementEulerCharacteristic R R a hA =
      -(∑ᶠ p : PrimeSpectrum R, if IsMin p then
        ((Module.length (Localization.AtPrime p.asIdeal)
          (LocalizedModule p.asIdeal.primeCompl R)).toNat : ℤ) *
            ((if a ∈ p.asIdeal then 0 else
              (Module.length R ((R ⧸ p.asIdeal) ⧸
                (LinearMap.lsmul R (R ⧸ p.asIdeal) a).range)).toNat : ℤ) -
             (if b ∈ p.asIdeal then 0 else
              (Module.length R ((R ⧸ p.asIdeal) ⧸
                (LinearMap.lsmul R (R ⧸ p.asIdeal) b).range)).toNat : ℤ))
        else 0) := by
  have h := elementEulerDifference_eq_finsum_minimal_full R a b hdim hA hB
  simpa only [neg_sub] using congrArg (fun z : ℤ => -z) h

end MathlibExtTest.Algebra.Homology.ElementEulerMinimalPrimesTests
