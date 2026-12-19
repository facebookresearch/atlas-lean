/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Module.TwoLocalPrimaryTorsion
public import MathlibExt.RepresentationTheory.Continuous.TwoLocalRationalization

/-!
# Two-primary coefficient objects of rationalization

For a discrete two-local representation, the torsion subobject and the
cokernel of rationalization are two-primary as additive groups. Each
element is killed by an integer power of two. These are the two
coefficient objects occurring in the rationalization exact sequences.
-/

@[expose] public section

universe v w

namespace TopRep.TwoLocalRationalization

attribute [local instance] twoPrime_isPrime rationalAlgebra rationalFaithful rationalFractionRing
  discreteCoefficientSpace discreteCoefficientTopology

local instance : IsLocalization.AtPrime S IsLocalization.TwoLocal.primeTwo := by
  change IsLocalization.AtPrime S twoPrime
  infer_instance

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : TopRep.{w} S G) [DiscreteTopology M]

/-- Every element of the rationalization torsion subobject is killed by an integer power of two. -/
theorem torsionObject_two_power_zsmul
    (x : FractionRationalization.torsionObject (K := ℚ) M) :
    ∃ n : ℕ, (2 ^ n : ℤ) • x = 0 :=
  ((Module.TwoLocal.isTorsion_iff_two_power_zsmul
    (A := S) (M := FractionRationalization.torsionObject (K := ℚ) M)).1
      (FractionRationalization.torsionObject_isTorsion (K := ℚ) M)) x

/-- Every element of the rationalization cokernel is killed by an integer power of two. -/
theorem cokernelObject_two_power_zsmul
    (x : FractionRationalization.cokernelObject (K := ℚ) M) :
    ∃ n : ℕ, (2 ^ n : ℤ) • x = 0 :=
  ((Module.TwoLocal.isTorsion_iff_two_power_zsmul
    (A := S) (M := FractionRationalization.cokernelObject (K := ℚ) M)).1
      (FractionRationalization.cokernelObject_isTorsion (K := ℚ) M)) x

end TopRep.TwoLocalRationalization
