/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.ContCohomology.H1Iso

open ContinuousCohomology

#check @ContinuousCohomology.h1Equiv
#check @ContinuousCohomology.h1Equiv_π_apply

-- The class of a homogeneous `1`-cocycle goes to the class of its restriction to `1`.
example {k G : Type} [Ring k] [Group G] [TopologicalSpace k] [TopologicalSpace G]
    [IsTopologicalGroup G] (X : TopRep k G)
    (h : Continuous fun p : G × X ↦ X.ρ p.1 p.2) (z : cocycles X 1) :
    h1Equiv h ((π X 1).hom z) =
      Submodule.Quotient.mk (oneCocyclesMap X
        ⟨((TopRep.homogeneousCochains X).iCycles 1).hom z, iCycles_mem_ker X z⟩) :=
  h1Equiv_π_apply h z
