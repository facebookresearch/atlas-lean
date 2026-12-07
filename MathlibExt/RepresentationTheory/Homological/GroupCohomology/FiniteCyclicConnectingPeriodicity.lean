/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicConnectingQuotients
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicCoefficientPeriodicity
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicRegularCoefficients

/-!
# Connecting homomorphisms and positive cyclic periodicity

The coefficient lift formula computes the same connecting class in every
degree of a fixed positive parity. The class projections are surjective, so
the connecting homomorphisms commute with the two-degree periodicity
isomorphisms. A regular middle coefficient has vanishing positive cohomology
and consequently gives connecting isomorphisms for dimension shifting.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace Rep.FiniteCyclicGroup

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
variable (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g)
variable {X : ShortComplex (Rep k G)}

/-- Odd-to-even connecting maps commute with the two-degree periodicity isomorphisms. -/
@[reassoc]
lemma nativeConnecting_odd_periodicity (hX : X.ShortExact) (i : ℕ) (hi : Odd i) :
    groupCohomology.δ hX (i + 2) (i + 3) rfl ≫
      (evenCoefficientPeriodicityIso g hg X.X₁ (i + 1)
        (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hi))).hom =
      (oddCoefficientPeriodicityIso g hg X.X₃ i hi).hom ≫
        groupCohomology.δ hX i (i + 1) rfl := by
  have hi2 : Odd (i + 2) := hi.add_even (by decide)
  apply (cancel_epi (oddClassProjection g hg X.X₃ (i + 2) hi2)).1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨y, a, hy, ha⟩ := normConnectingLift_exists g hX z
  change (evenCoefficientPeriodicityIso g hg X.X₁ (i + 1)
      (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hi))).hom.hom
        ((groupCohomology.δ hX (i + 2) (i + 3) rfl).hom
          ((oddClassProjection g hg X.X₃ (i + 2) hi2).hom z)) =
    (groupCohomology.δ hX i (i + 1) rfl).hom
      ((oddCoefficientPeriodicityIso g hg X.X₃ i hi).hom.hom
        ((oddClassProjection g hg X.X₃ (i + 2) hi2).hom z))
  rw [nativeConnecting_odd_class g hg hX (i + 2) hi2 z y hy a ha,
    evenCoefficientPeriodicity_class, oddCoefficientPeriodicity_class,
    nativeConnecting_odd_class g hg hX i hi z y hy a ha]

/-- Positive even-to-odd connecting maps commute with two-degree periodicity. -/
@[reassoc]
lemma nativeConnecting_even_periodicity (hX : X.ShortExact)
    (i : ℕ) [NeZero i] (hi : Even i) :
    groupCohomology.δ hX (i + 2) (i + 3) rfl ≫
      (oddCoefficientPeriodicityIso g hg X.X₁ (i + 1)
        (Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hi))).hom =
      (evenCoefficientPeriodicityIso g hg X.X₃ i hi).hom ≫
        groupCohomology.δ hX i (i + 1) rfl := by
  have hi2 : Even (i + 2) := hi.add (by decide)
  apply (cancel_epi (evenClassProjection g hg X.X₃ (i + 2) hi2)).1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨y, a, hy, ha⟩ := differenceConnectingLift_exists g hX z
  change (oddCoefficientPeriodicityIso g hg X.X₁ (i + 1)
      (Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hi))).hom.hom
        ((groupCohomology.δ hX (i + 2) (i + 3) rfl).hom
          ((evenClassProjection g hg X.X₃ (i + 2) hi2).hom z)) =
    (groupCohomology.δ hX i (i + 1) rfl).hom
      ((evenCoefficientPeriodicityIso g hg X.X₃ i hi).hom.hom
        ((evenClassProjection g hg X.X₃ (i + 2) hi2).hom z))
  rw [nativeConnecting_even_class g hg hX (i + 2) hi2 z y hy a ha,
    oddCoefficientPeriodicity_class, evenCoefficientPeriodicity_class,
    nativeConnecting_even_class g hg hX i hi z y hy a ha]

/-- A regular middle coefficient makes positive connecting homomorphisms isomorphisms. -/
lemma nativeConnecting_regularMiddle_isIso (hX : X.ShortExact)
    (hMiddle : X.X₂ = Rep.leftRegular k G) (i : ℕ) [NeZero i] :
    IsIso (groupCohomology.δ hX i (i + 1) rfl) := by
  apply groupCohomology.isIso_δ_of_isZero hX i
  · simpa only [hMiddle] using isZero_regularCoefficient_positive k g hg i
  · simpa only [hMiddle] using isZero_regularCoefficient_positive k g hg (i + 1)

end Rep.FiniteCyclicGroup
