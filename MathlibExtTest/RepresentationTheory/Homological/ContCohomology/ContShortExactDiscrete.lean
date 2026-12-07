/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RepresentationTheory.Homological.ContCohomology.ContShortExactDiscrete

/-!
# Short exact sequences of discrete topological representations

`TopRep.ContShortExact.of_discrete` applies to the identity followed by the zero map to the zero
representation, over the trivial representation on a discrete ring `k`, and then the short
exactness theorem for continuous cochains applies for compact groups.
-/

namespace MathlibExtTest.ContShortExactDiscrete

open CategoryTheory Topology TopRep ContinuousCohomology

variable {k G : Type} [Ring k] [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

-- The trivial representation of `G` on `k`.
abbrev trivialRep : TopRep k G := TopRep.of (ContRepresentation.trivial k G k)

-- The zero representation.
abbrev zeroRep : TopRep k G := TopRep.of (ContRepresentation.trivial k G PUnit)

-- The short complex `k ⟶ k ⟶ 0` given by the identity and the zero map.
abbrev idZero : ShortComplex (TopRep k G) :=
  ShortComplex.mk (𝟙 (trivialRep : TopRep k G)) (0 : trivialRep ⟶ (zeroRep : TopRep k G))
    (by simp)

-- The hypotheses of `of_discrete` hold for `idZero`: every point is fixed by all of `G`.
theorem idZero_contShortExact : ContShortExact (idZero : ShortComplex (TopRep k G)) :=
  ContShortExact.of_discrete (fun _ _ h ↦ h) (fun y _ ↦ ⟨y, rfl⟩) (fun _ ↦ ⟨0, rfl⟩)
    (fun _ ↦ by simp)

-- The forgotten cochain complexes of `idZero` form a short exact sequence, for compact `G`.
example [CompactSpace G] :
    ((idZero : ShortComplex (TopRep k G)).map (cochainsModuleCatFunctor k G)).ShortExact :=
  map_cochainsModuleCatFunctor_shortExact idZero_contShortExact

end MathlibExtTest.ContShortExactDiscrete
