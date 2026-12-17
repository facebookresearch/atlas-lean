/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.ContCohomology.DiscreteGroupDelta

open CategoryTheory TopRep

#check @TopRep.toRepFunctor
#check @TopRep.ContShortExact.shortExact_map_toRepFunctor
#check @ContinuousCohomology.δ_comp_discreteIso_hom

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [DiscreteTopology G] [IsTopologicalGroup G]

/-- The forgetful functor keeps the carrier and the action. -/
example (X : TopRep.{u, u, u} k G) (g : G) (x : X) : ((toRepFunctor k G).obj X).ρ g x = X.ρ g x :=
  rfl

/-- In degree `0`, the connecting map `H⁰ → H¹` is Mathlib's `groupCohomology.δ` under
`discreteIso`; no local compactness hypothesis is needed for a discrete group. -/
example {S : ShortComplex (TopRep.{u, u, u} k G)} (hS : ContShortExact S) :
    ContinuousCohomology.δ hS 0 1 rfl ≫ (ContinuousCohomology.discreteIso S.X₁ 1).hom =
      (ContinuousCohomology.discreteIso S.X₃ 0).hom ≫
        groupCohomology.δ hS.shortExact_map_toRepFunctor 0 1 rfl :=
  ContinuousCohomology.δ_comp_discreteIso_hom hS 0 1 rfl
