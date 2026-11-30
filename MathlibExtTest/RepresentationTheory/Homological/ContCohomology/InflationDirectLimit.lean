/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.RepresentationTheory.Homological.ContCohomology.InflationDirectLimit

/-! Tests for `MathlibExt.RepresentationTheory.Homological.ContCohomology.InflationDirectLimit`. -/

open CategoryTheory

namespace MathlibExtTest.InflationDirectLimit

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (A : TopRep k G)

-- The cochain-level transitions compose with inflation.
example {U V : Subgroup G} [U.Normal] [V.Normal] (h : V ≤ U) :
    ContinuousCohomology.inflationCochainsTransition A h ≫
        ContinuousCohomology.inflationCochains V A =
      ContinuousCohomology.inflationCochains U A :=
  ContinuousCohomology.inflationCochainsTransition_comp_inflationCochains A h

-- For a profinite-type group and a discrete module, `Hⁿ(G, A)` is the direct limit.
example [CompactSpace G] [ZeroDimensionalSpace G] [DiscreteTopology A]
    (hA : ∀ a : A, IsOpen {g : G | A.ρ g a = a}) (n : ℕ) :
    Function.Bijective (ContinuousCohomology.directLimitInflation A n) :=
  (ContinuousCohomology.bijective_directLimitInflation A hA).2.1 n

-- In particular every class is inflated from a finite level.
example [CompactSpace G] [ZeroDimensionalSpace G] [DiscreteTopology A]
    (hA : ∀ a : A, IsOpen {g : G | A.ρ g a = a}) (n : ℕ) (c : continuousCohomology n A) :
    ∃ w, ContinuousCohomology.directLimitInflation A n w = c :=
  ((ContinuousCohomology.bijective_directLimitInflation A hA).2.1 n).2 c

end MathlibExtTest.InflationDirectLimit
