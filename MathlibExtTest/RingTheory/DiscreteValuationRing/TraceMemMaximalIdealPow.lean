/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.DiscreteValuationRing.TraceMemMaximalIdealPow

open IsLocalRing
open scoped nonZeroDivisors

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

section Fields

variable (A K L B : Type*) [CommRing A] [CommRing B] [Field K] [Field L]
  [Algebra A B] [Algebra K L] [Algebra A K] [Algebra A L] [Algebra B L]
  [IsScalarTower A B L] [IsScalarTower A K L] [IsDomain A] [IsDomain B] [IsFractionRing A K]
  [IsFractionRing B L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [IsIntegralClosure B A L] [IsDiscreteValuationRing A] [IsDiscreteValuationRing B]
  [Module.IsTorsionFree A B]

example (m : ℕ) (hm : differentIdeal A B = maximalIdeal B ^ m) {n : ℕ} {x : B}
    (hx : x ∈ maximalIdeal B ^ n) :
    Algebra.trace K L (algebraMap B L x) ∈
      (((maximalIdeal A ^ ((m + n) / (maximalIdeal B).ramificationIdx A) : Ideal A) :
        FractionalIdeal A⁰ K) : Submodule A K) :=
  IsDiscreteValuationRing.trace_algebraMap_mem_coe_maximalIdeal_pow A K L B m hm hx

end Fields

variable (A B : Type*) [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
  [IsDiscreteValuationRing A] [IsDiscreteValuationRing B] [Algebra A B]
  [Module.IsTorsionFree A B] [Module.Finite A B]
  [Algebra.IsSeparable (FractionRing A) (FractionRing B)]

example (m : ℕ) (hm : differentIdeal A B = maximalIdeal B ^ m) {n : ℕ} {x : B}
    (hx : x ∈ maximalIdeal B ^ n) :
    Algebra.intTrace A B x ∈ maximalIdeal A ^ ((m + n) / (maximalIdeal B).ramificationIdx A) :=
  IsDiscreteValuationRing.intTrace_mem_maximalIdeal_pow A B m hm hx

example [Module.Free A B] (m : ℕ) (hm : differentIdeal A B = maximalIdeal B ^ m) {n : ℕ}
    {x : B} (hx : x ∈ maximalIdeal B ^ n) :
    Algebra.trace A B x ∈ maximalIdeal A ^ ((m + n) / (maximalIdeal B).ramificationIdx A) :=
  IsDiscreteValuationRing.trace_mem_maximalIdeal_pow A B m hm hx

/-- The case `n = 0`: the integral trace of every element of `B` lies in
`𝔪_A ^ (m / e)`. -/
example (m : ℕ) (hm : differentIdeal A B = maximalIdeal B ^ m) (x : B) :
    Algebra.intTrace A B x ∈ maximalIdeal A ^ (m / (maximalIdeal B).ramificationIdx A) := by
  have hx : x ∈ maximalIdeal B ^ 0 := by
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  simpa using IsDiscreteValuationRing.intTrace_mem_maximalIdeal_pow A B m hm hx
