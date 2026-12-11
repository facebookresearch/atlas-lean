/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.RepresentationTheory.Homological.ContCohomology.LocallyConstantCochains

/-! Tests for `MathlibExt.RepresentationTheory.Homological.ContCohomology.LocallyConstantCochains`.
-/

open CategoryTheory

namespace MathlibExtTest.LocallyConstantCochains

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (A : TopRep k G)

-- On cohomology, the inflation cochain map is inflation.
example (H : Subgroup G) [H.Normal] (n : ℕ) :
    HomologicalComplex.homologyMap (ContinuousCohomology.inflationCochains H A) n =
      ContinuousCohomology.inflation H A n :=
  ContinuousCohomology.homologyMap_inflationCochains H A n

-- Inflation is injective on cochains.
example (H : Subgroup G) [H.Normal] (n : ℕ) :
    Function.Injective ((ContinuousCohomology.inflationCochains H A).f n).hom :=
  ContinuousCohomology.inflationCochains_injective H A n

-- For a profinite-type `G` and a discrete `G`-module, every cochain comes from a finite level.
example [CompactSpace G] [ZeroDimensionalSpace G] [DiscreteTopology A]
    (hA : ∀ a : A, IsOpen {g : G | A.ρ g a = a}) (n : ℕ) (x : A.homogeneousCochains.X n) :
    ∃ U : OpenNormalSubgroup G, ∃ y,
      ((ContinuousCohomology.inflationCochains U.toSubgroup A).f n).hom y = x :=
  ContinuousCohomology.exists_inflationCochains_eq A hA n x

end MathlibExtTest.LocallyConstantCochains
