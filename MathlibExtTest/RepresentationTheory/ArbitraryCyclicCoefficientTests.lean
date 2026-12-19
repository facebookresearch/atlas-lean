/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CyclicModularCoefficientMaps
import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicCoefficientPeriodicity
import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicCoefficientKernelZero
import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicRegularCoefficients
import Mathlib.Tactic.NormNum

/-!
# Arbitrary-order and nonidentity coefficient controls

The degree parameters remain arbitrary. Concrete controls use C₅ over the
ring ℤ/25, whose zero divisors and positive characteristic are retained, and
the composite-order group C₄ with actual ℤ/4 and ℤ/16 coefficients. All maps
are native group-cohomology maps of independently defined coefficient maps.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits
open Rep.FiniteCyclicGroup Rep.FiniteCyclicGroup.PositiveOrder
open scoped MonoidAlgebra

namespace ArbitraryCyclicCoefficientTests

example (R : Type u) [CommRing R] (n : ℕ) [NeZero n] (i : ℕ) :
    Projective ((projectiveResolution R n).complex.X i) :=
  (projectiveResolution R n).projective i

example (R : Type u) [CommRing R] (n : ℕ) [NeZero n] (i : ℕ) :
    (projectiveResolution R n).complex.ExactAt (i + 1) :=
  projectiveResolution_exactAt R n i

example (R : Type u) [CommRing R] (n : ℕ) [NeZero n]
    (V : ModuleCat.{u} R) (d : ℕ) [NeZero d] :
    groupCohomology.map (MonoidHom.id (Group n))
      ((Rep.trivialFunctor R (Group n)).map ((n : ℕ) • 𝟙 V)) d = 0 :=
  trivialCoefficient_scale_order_positive_zero n V d

example (n : ℕ) [NeZero n] (d : ℕ) (hd : Odd d) :
    groupCohomology.map (MonoidHom.id (Group n)) (modularReductionRep n) d = 0 :=
  modularReduction_odd_zero n d hd

example (n : ℕ) [NeZero n] (d : ℕ) [NeZero d] (hd : Even d) :
    groupCohomology.map (MonoidHom.id (Group n)) (modularReductionRep n) d
        (trivialEvenClass n (modularCoefficient (n * n)) d hd (1 : ZMod (n * n))) =
      trivialEvenClass n (modularCoefficient n) d hd (1 : ZMod n) :=
  modularReduction_even_unit n d hd

private abbrev R := ZMod 25
private abbrev V : ModuleCat R := ModuleCat.of R R
private def scaleTwo : V ⟶ V := (2 : ℕ) • 𝟙 V
private def scaleFive : V ⟶ V := (5 : ℕ) • 𝟙 V

private lemma scaleTwo_apply (x : R) : scaleTwo.hom x = (2 : R) * x := by
  simp only [scaleTwo, ModuleCat.hom_nsmul, ModuleCat.hom_id, LinearMap.smul_apply,
    LinearMap.id_apply, nsmul_eq_mul]

private lemma scaleFive_apply (x : R) : scaleFive.hom x = (5 : R) * x := by
  simp only [scaleFive, ModuleCat.hom_nsmul, ModuleCat.hom_id, LinearMap.smul_apply,
    LinearMap.id_apply, nsmul_eq_mul]

-- The coefficient ring has actual zero divisors.
example : (5 : R) ≠ 0 ∧ (5 : R) * 5 = 0 := by decide

-- A nonidentity coefficient map has a nonzero native image in every odd degree.
example (d : ℕ) (hd : Odd d) :
    groupCohomology.map (MonoidHom.id (Group 5)) ((Rep.trivialFunctor R (Group 5)).map scaleTwo) d
      (trivialOddClass 5 V d hd (5 : R) (by decide)) ≠ 0 := by
  rw [trivialOddClass_coefficient]
  apply (trivialOddClass_eq_zero_iff 5 V d hd _ _).not.mpr
  rw [scaleTwo_apply]
  decide

-- The same map retains a nonzero native even class over the same ring.
example (d : ℕ) [NeZero d] (hd : Even d) :
    groupCohomology.map (MonoidHom.id (Group 5)) ((Rep.trivialFunctor R (Group 5)).map scaleTwo) d
      (trivialEvenClass 5 V d hd (1 : R)) ≠ 0 := by
  rw [trivialEvenClass_coefficient]
  apply (trivialEvenClass_eq_zero_iff 5 V d hd _).not.mpr
  rw [scaleTwo_apply]
  decide

-- A nonzero coefficient map can annihilate the native odd class.
example (d : ℕ) (hd : Odd d) :
    groupCohomology.map (MonoidHom.id (Group 5)) ((Rep.trivialFunctor R (Group 5)).map scaleFive) d
      (trivialOddClass 5 V d hd (5 : R) (by decide)) = 0 := by
  rw [trivialOddClass_coefficient]
  apply (trivialOddClass_eq_zero_iff 5 V d hd _ _).mpr
  rw [scaleFive_apply]
  decide

example : scaleFive.hom (1 : R) ≠ 0 := by
  rw [scaleFive_apply]
  decide

example : ¬ Function.Injective scaleFive.hom := by
  intro h
  have hz : scaleFive.hom (5 : R) = scaleFive.hom 0 := by
    rw [scaleFive_apply, scaleFive_apply]
    decide
  exact (by decide : (5 : R) ≠ 0) (h hz)

-- Inclusion between independently formed modular coefficients has nonzero odd image.
example (d : ℕ) (hd : Odd d) :
    groupCohomology.map (MonoidHom.id (Group 5)) (modularInclusionRep 5) d
      (trivialOddClass 5 (modularCoefficient 5) d hd (1 : ZMod 5) (by decide)) ≠ 0 := by
  rw [modularInclusion_odd_unit]
  apply (trivialOddClass_eq_zero_iff 5 (modularCoefficient 25) d hd _ _).not.mpr
  decide

example (d : ℕ) [NeZero d] (hd : Even d) :
    groupCohomology.map (MonoidHom.id (Group 5)) (modularReductionRep 5) d
      (trivialEvenClass 5 (modularCoefficient 25) d hd (1 : ZMod 25)) ≠ 0 := by
  rw [modularReduction_even_unit]
  apply (trivialEvenClass_eq_zero_iff 5 (modularCoefficient 5) d hd _).not.mpr
  decide

-- Composite cyclic order is retained, with the same genuine degree distinction.
example (d : ℕ) (hd : Odd d) :
    groupCohomology.map (MonoidHom.id (Group 4)) (modularReductionRep 4) d = 0 :=
  modularReduction_odd_zero 4 d hd

example (d : ℕ) [NeZero d] (hd : Even d) :
    groupCohomology.map (MonoidHom.id (Group 4)) (modularReductionRep 4) d
      (trivialEvenClass 4 (modularCoefficient 16) d hd (1 : ZMod 16)) ≠ 0 := by
  rw [modularReduction_even_unit]
  apply (trivialEvenClass_eq_zero_iff 4 (modularCoefficient 4) d hd _).not.mpr
  decide

example (A : Rep ℤ (Group 5)) (d : ℕ) (hd : Odd d) :
    groupCohomology A (d + 2) ≅ groupCohomology A d :=
  oddCoefficientPeriodicityIso (generator 5) (generator_generates 5) A d hd

example (A : Rep ℤ (Group 4)) (d : ℕ) [NeZero d] (hd : Even d) :
    groupCohomology A (d + 2) ≅ groupCohomology A d :=
  evenCoefficientPeriodicityIso (generator 4) (generator_generates 4) A d hd

example (A : Rep ℤ (Group 5)) :
    groupCohomology A 0 ≅ evenCoefficientCycles (generator 5) A :=
  zerothCoefficientKernelIso (generator 5) (generator_generates 5) A

-- The action on the regular coefficient module actually moves its free generator.
example :
    (Rep.leftRegular R (Group 5)).ρ (generator 5) (.single 1 (1 : R)) =
      (.single (generator 5) (1 : R) : R[Group 5]) := by
  simp [Rep.leftRegular, Representation.leftRegular, Representation.ofMulAction]

example : generator 5 ≠ (1 : Group 5) := by decide

example (d : ℕ) [NeZero d] :
    groupCohomology.map (MonoidHom.id (Group 5))
      ((5 : ℕ) • 𝟙 (Rep.leftRegular R (Group 5))) d = 0 :=
  regularCoefficient_map_positive_zero R (generator 5) (generator_generates 5)
    (Rep.leftRegular R (Group 5)) _ d

end ArbitraryCyclicCoefficientTests
