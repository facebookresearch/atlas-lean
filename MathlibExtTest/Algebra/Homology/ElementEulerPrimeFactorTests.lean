/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

import MathlibExt.Algebra.Homology.ElementEulerMinimalPrimes
import MathlibExt.Algebra.Homology.ElementEulerLocalDomainProjection
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.Data.Rat.Defs

/-!
# Prime Euler factors with genuine rational coefficient classes

Multiplication by zero on ℚ has nonzero kernel and cokernel and finite length1. The general
prime-filtration construction supplies its decomposition, rather than an assumed factor
list. Its minimal prime occurs, every prime quotient contributes Euler value0 and has
localized length1, and the complete minimal-prime sum agrees with the actual invariant.
The coefficient class1 remains nonzero while multiplication kills it. A second actual
model uses the nonzero parameter X in ℚ⟦X⟧: its maximal ideal has height1, the quotient
has length1, and its Euler invariant is1. The general local-domain rank and generic-length
formulas are instantiated with the earned support, regularity and finite-length data.
-/

noncomputable section

open scoped Classical

open Module
open scoped BigOperators

namespace ElementEulerPrimeFactorTests

private theorem lengthFinite : Module.length ℚ ℚ ≠ ⊤ := by
  rw [Module.length_eq_one]
  simp

private abbrev h : ElementEulerFiniteLength ℚ ℚ 0 :=
  ElementEulerFiniteLength.of_module_length ℚ ℚ 0 lengthFinite

private def d : ElementEulerPrimeDecomposition ℚ ℚ 0 :=
  Classical.choice (exists_elementEulerPrimeDecomposition ℚ ℚ 0 h.cokernel_ne_top)

private abbrev q : PrimeSpectrum ℚ := ⊥

private theorem dimensionBound : Module.supportDim ℚ ℚ ≤ 1 := by
  rw [Module.supportDim_self_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]
  exact zero_le_one

private theorem lsmul_zero : LinearMap.lsmul ℚ ℚ 0 = 0 := by
  apply LinearMap.ext
  intro x
  exact zero_smul ℚ x

example : (1 : ℚ) ≠ 0 := by decide

example : LinearMap.lsmul ℚ ℚ 0 (1 : ℚ) = 0 := by
  change (0 : ℚ) * 1 = 0
  exact zero_mul _

example : elementEulerCharacteristic ℚ ℚ 0 h = 0 :=
  elementEulerCharacteristic_eq_zero_of_lsmul_eq_zero ℚ ℚ 0 lsmul_zero h

example : Nonempty (ElementEulerPrimeDecomposition ℚ ℚ 0) :=
  exists_elementEulerPrimeDecomposition ℚ ℚ 0 h.cokernel_ne_top

example : ∃ f ∈ d.factors, f.prime = q :=
  d.exists_factor_prime_eq_of_isMin ℚ q (by
    intro p hp
    exact bot_le)

example (f : ElementEulerPrimeFactor ℚ 0) : f.value = 0 := by
  have hf := f.value_eq_ite ℚ
  have hz : (0 : ℚ) ∈ f.prime.asIdeal := f.prime.asIdeal.zero_mem
  simpa only [ite_eq_left hz, Nat.cast_zero] using hf

example (f : ElementEulerPrimeFactor ℚ 0) : f.localLengthAt ℚ f.prime = 1 :=
  f.localLengthAt_eq_one ℚ

example : Module.length (Localization.AtPrime q.asIdeal)
    (LocalizedModule q.asIdeal.primeCompl ℚ) =
      (d.factors.countP (fun f => decide (f.prime = q)) : ℕ) := by
  have h := d.localized_length_eq_countP_of_minimal ℚ q
    (fun p _ _ => Subsingleton.elim _ _)
  simpa only using h

example : elementEulerCharacteristic ℚ ℚ 0 d.finiteLength =
    ∑ f ∈ d.factors.toFinset,
      ((Module.length (Localization.AtPrime f.prime.asIdeal)
        (LocalizedModule f.prime.asIdeal.primeCompl ℚ)).toNat : ℤ) * f.value :=
  d.eq_sum_localizedLength_mul ℚ (fun f _ _ p _ _ => Subsingleton.elim _ _)

example : elementEulerCharacteristic ℚ ℚ 0 h =
    ∑ᶠ p : PrimeSpectrum ℚ, if IsMin p then
      if (0 : ℚ) ∈ p.asIdeal then 0 else
        ((Module.length (Localization.AtPrime p.asIdeal)
          (LocalizedModule p.asIdeal.primeCompl ℚ)).toNat : ℤ) *
          (Module.length ℚ ((ℚ ⧸ p.asIdeal) ⧸
            (LinearMap.lsmul ℚ (ℚ ⧸ p.asIdeal) 0).range)).toNat
      else 0 :=
  elementEulerCharacteristic_eq_finsum_minimal_full ℚ 0 dimensionBound h

end ElementEulerPrimeFactorTests

namespace ElementEulerPowerSeriesParameterTests

private abbrev R := PowerSeries ℚ
private abbrev x : R := PowerSeries.X
private abbrev m : Ideal R := IsLocalRing.maximalIdeal R

private theorem x_nonzero : x ≠ 0 := PowerSeries.X_ne_zero

private theorem x_mem : x ∈ m := by
  change (PowerSeries.X : PowerSeries ℚ) ∈ IsLocalRing.maximalIdeal (PowerSeries ℚ)
  rw [PowerSeries.maximalIdeal_eq_span_X]
  exact Ideal.subset_span (by simp)

private theorem ring_dimension : ringKrullDim R = 1 :=
  IsPrincipalIdealRing.ringKrullDim_eq_one R (IsDiscreteValuationRing.not_isField R)

private theorem range_eq_maximal : (LinearMap.lsmul R R x).range = (m : Submodule R R) := by
  change (LinearMap.lsmul R R x).range =
    (IsLocalRing.maximalIdeal (PowerSeries ℚ) : Submodule R R)
  rw [PowerSeries.maximalIdeal_eq_span_X]
  ext y
  rw [LinearMap.mem_range, Ideal.mem_span_singleton]
  change (∃ z : R, x * z = y) ↔ x ∣ y
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, hz.symm⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, hz.symm⟩

private theorem cokernel_length : Module.length R (R ⧸ (LinearMap.lsmul R R x).range) = 1 := by
  rw [range_eq_maximal]
  let : IsSimpleModule R (R ⧸ (m : Submodule R R)) := by
    rw [isSimpleModule_iff_isCoatom, ← Ideal.isMaximal_def]
    infer_instance
  exact Module.length_eq_one R _

private theorem multiplication_injective : Function.Injective (LinearMap.lsmul R R x) :=
  LinearMap.lsmul_injective x_nonzero

private theorem kernel_zero : (LinearMap.lsmul R R x).ker = ⊥ :=
  LinearMap.ker_eq_bot.mpr multiplication_injective

private abbrev finiteMultiplication : Module.ElementEulerFiniteLength R R x where
  kernel_ne_top := by rw [kernel_zero, Module.length_bot]; simp
  cokernel_ne_top := by rw [cokernel_length]; simp

private theorem euler_one : Module.elementEulerCharacteristic R R x finiteMultiplication = 1 := by
  unfold Module.elementEulerCharacteristic
  rw [cokernel_length, kernel_zero, Module.length_bot]
  simp

example : x ≠ 0 := x_nonzero

example : x ∈ IsLocalRing.maximalIdeal R := x_mem

example : ringKrullDim R = 1 := ring_dimension

example : m.height = 1 :=
  IsPrincipalIdealRing.height_eq_one_of_isMaximal m (IsDiscreteValuationRing.not_isField R)

example : Function.Injective (LinearMap.lsmul R R x) := multiplication_injective

example : Module.length R (R ⧸ (LinearMap.lsmul R R x).range) = 1 := cokernel_length

example : Module.elementEulerCharacteristic R R x finiteMultiplication = 1 := euler_one

example : Module.elementEulerCharacteristic R R x finiteMultiplication ≠ 0 := by
  rw [euler_one]
  decide

example : Module.elementEulerCharacteristic R R x finiteMultiplication =
    (Module.finrank R R : ℤ) *
      ((Module.length R (R ⧸ (LinearMap.lsmul R R x).range)).toNat : ℤ) :=
  Module.elementEulerCharacteristic_eq_finrank_mul_of_localDomain R R x x_mem x_nonzero
    ring_dimension.le finiteMultiplication

example : (Module.length R (R ⧸ (LinearMap.lsmul R R x).range)).toNat =
    (Module.length (Localization.AtPrime (⊥ : PrimeSpectrum R).asIdeal)
      (LocalizedModule (⊥ : PrimeSpectrum R).asIdeal.primeCompl R)).toNat *
        (Module.length R (R ⧸ (LinearMap.lsmul R R x).range)).toNat :=
  Module.length_lsmul_cokernel_toNat_eq_genericLength_mul_of_localDomain R R x x_mem x_nonzero
    ring_dimension.le multiplication_injective finiteMultiplication.cokernel_ne_top

example : LinearMap.lsmul R R x (1 : R) = x := by
  change x * 1 = x
  exact mul_one x

end ElementEulerPowerSeriesParameterTests
