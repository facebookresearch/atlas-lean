/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Continuous.FractionRationalizationExact
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.Data.Nat.Prime.Int

/-!
# Two-local rationalization

The localization of `ℤ` at `(2)` embeds into `ℚ`. This map gives its fraction-ring
structure, so the equivariant rationalization exact sequences apply to
`ℚ ⊗[ℤ_(2)] M`. The coefficient ring and coefficient representations carry
discrete topologies.
-/

@[expose] public noncomputable section

open CategoryTheory

universe v w

namespace TopRep.TwoLocalRationalization

/-- The integer prime ideal `(2)`. -/
abbrev twoPrime : Ideal ℤ := Ideal.span {(2 : ℤ)}

local instance twoPrime_isPrime : twoPrime.IsPrime :=
  Ideal.isPrime_span_singleton_of_prime Int.prime_two

/-- The discrete ring of two-local integers. -/
abbrev S := Localization.AtPrime twoPrime

/-- Localization denominators map to nonzero rationals. -/
theorem denominator_isUnit (s : twoPrime.primeCompl) : IsUnit ((s : ℤ) : ℚ) := by
  have hs : (s : ℤ) ≠ 0 := fun h => s.property (h ▸ twoPrime.zero_mem)
  exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hs)

/-- The localization map into the rational numbers. -/
def toRational : S →+* ℚ :=
  IsLocalization.lift (g := Int.castRingHom ℚ) denominator_isUnit

/-- The localization map extends the integer inclusion. -/
theorem toRational_algebraMap (n : ℤ) :
    toRational (algebraMap ℤ S n) = (n : ℚ) :=
  IsLocalization.lift_eq denominator_isUnit n

/-- The localization map is injective. -/
theorem toRational_injective : Function.Injective toRational := by
  have hS : Function.Injective (algebraMap ℤ S) :=
    (faithfulSMul_iff_algebraMap_injective ℤ S).mp inferInstance
  apply (IsLocalization.injective_iff_map_algebraMap_eq twoPrime.primeCompl toRational).mpr
  intro x y
  rw [toRational_algebraMap, toRational_algebraMap]
  constructor
  · intro h
    exact congrArg (Int.castRingHom ℚ) (hS h)
  · intro h
    exact congrArg (algebraMap ℤ S) (Int.cast_inj.mp h)

local instance rationalAlgebra : Algebra S ℚ := toRational.toAlgebra

local instance rationalFaithful : FaithfulSMul S ℚ :=
  (faithfulSMul_iff_algebraMap_injective S ℚ).mpr toRational_injective

/-- The rational numbers are a fraction ring of the two-local integers. -/
local instance rationalFractionRing : IsFractionRing S ℚ := by
  apply IsFractionRing.of_field
  intro q
  refine ⟨algebraMap ℤ S q.num, algebraMap ℤ S (q.den : ℤ), ?_⟩
  change q = toRational (algebraMap ℤ S q.num) / toRational (algebraMap ℤ S (q.den : ℤ))
  simpa only [toRational_algebraMap, Int.cast_natCast] using (Rat.num_div_den q).symm

local instance discreteCoefficientSpace : TopologicalSpace S := ⊥
local instance discreteCoefficientTopology : DiscreteTopology S := ⟨rfl⟩

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : TopRep.{w} S G) [DiscreteTopology M]
  (hM : ∀ m : M, IsOpen {g : G | M.ρ g m = m})

/-- The continuous torsion exact sequence over the two-local integers. -/
theorem torsionSequence_contShortExact :
    ContShortExact (FractionRationalization.torsionSequence (K := ℚ) M) :=
  FractionRationalization.torsionSequence_contShortExact (K := ℚ) M hM

/-- The continuous rationalization exact sequence over the two-local integers. -/
theorem rationalSequence_contShortExact :
    ContShortExact (FractionRationalization.rationalSequence (K := ℚ) M) :=
  FractionRationalization.rationalSequence_contShortExact (K := ℚ) M hM

end TopRep.TwoLocalRationalization
