/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Continuous.TwoLocalRationalization
public import MathlibExt.RepresentationTheory.Homological.ContCohomology.FractionRationalizationDimensionShift

/-!
# Two-local cohomological dimension shifting

The rationalization exact sequences over the two-local integers give a
positive-degree connecting isomorphism. Bounds on the torsion and cokernel
cohomology imply a bound on the cohomology of the coefficient representation.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopRep

universe v w

namespace TopRep.TwoLocalRationalization

attribute [local instance] twoPrime_isPrime rationalAlgebra rationalFaithful rationalFractionRing
  discreteCoefficientSpace discreteCoefficientTopology

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [ZeroDimensionalSpace G]
  (M : TopRep.{w} S G) [DiscreteTopology M]
  (hM : ∀ m : M, IsOpen {g : G | M.ρ g m = m})

/-- The connecting map from cokernel cohomology to quotient cohomology is an isomorphism. -/
def connectingDimensionShiftIso (n : ℕ) (hn : 0 < n) :
    (continuousCohomology n (FractionRationalization.cokernelObject (K := ℚ) M)).toModuleCat ≅
      (continuousCohomology (n + 1) (FractionRationalization.quotientObject (K := ℚ) M)).toModuleCat :=
  FractionRationalization.cokernelToQuotientDimensionShiftIso (K := ℚ) M hM n hn

/-- Bounds on the two torsion coefficient objects give a two-local cohomology bound. -/
theorem continuousCohomology_isZero_of_torsion_bounds (c : ℕ)
    (hTor : ∀ q : ℕ, c < q → IsZero
      (continuousCohomology q (FractionRationalization.torsionObject (K := ℚ) M)).toModuleCat)
    (hCoker : ∀ q : ℕ, c < q → IsZero
      (continuousCohomology q (FractionRationalization.cokernelObject (K := ℚ) M)).toModuleCat)
    (q : ℕ) (hq : c + 1 < q) : IsZero (continuousCohomology q M).toModuleCat :=
  FractionRationalization.continuousCohomology_isZero_of_torsion_bounds
    (K := ℚ) M hM c hTor hCoker q hq

end TopRep.TwoLocalRationalization
