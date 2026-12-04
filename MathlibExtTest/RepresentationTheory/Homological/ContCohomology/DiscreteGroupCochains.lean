/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.ContCohomology.DiscreteGroupCochains

open TopRep

universe u

variable {k G : Type u} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- The underlying representation has the same carrier and action as `X`. -/
example (X : TopRep.{u, u, u} k G) (g : G) (x : X) : X.toRep.ρ g x = X.ρ g x := rfl

variable [DiscreteTopology G]

#check @TopRep.homogeneousCochainsLinearEquiv

/-- The degree-`n` homogeneous cochains of a discrete group, as functions `G^n → X`. -/
example (X : TopRep.{u, u, u} k G) (n : ℕ) (f : (Fin n → G) → X) :
    homogeneousCochainsLinearEquiv X n ((homogeneousCochainsLinearEquiv X n).symm f) = f :=
  (homogeneousCochainsLinearEquiv X n).apply_symm_apply f
