/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.ContCohomology.DiscreteGroupComparison

open CategoryTheory TopRep

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [Group G]
  [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]

#check @TopRep.homogeneousCochainsIso
#check @ContinuousCohomology.discreteIso

/-- The continuous cohomology of a discrete group in degree `n`, as group cohomology. -/
noncomputable example (X : TopRep.{u, u, u} k G) (n : ℕ) :
    (forget₂ (TopModuleCat k) (ModuleCat k)).obj (continuousCohomology n X) ≅
      groupCohomology X.toRep n :=
  ContinuousCohomology.discreteIso X n
