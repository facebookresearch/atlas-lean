/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RepresentationTheory.Homological.ContCohomology.ShortExact

/-!
# Short exact sequences of continuous cochains

`TopRep.ContShortExact` is satisfiable (the identity followed by the zero map to the zero
representation, over the trivial representation on `k`), the cochain functor acts by Mathlib's
`cochainsMap`, and the short exactness theorem applies for compact groups.
-/

namespace MathlibExtTest.ContShortExact

open CategoryTheory Topology TopRep ContinuousCohomology

variable {k G : Type} [Ring k] [TopologicalSpace k] [IsTopologicalRing k] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]

/-- The trivial representation of `G` on `k`. -/
abbrev trivialRep : TopRep k G := TopRep.of (ContRepresentation.trivial k G k)

/-- The zero representation. -/
abbrev zeroRep : TopRep k G := TopRep.of (ContRepresentation.trivial k G PUnit)

/-- The short complex `k ⟶ k ⟶ 0` given by the identity and the zero map. -/
abbrev idZero : ShortComplex (TopRep k G) :=
  ShortComplex.mk (𝟙 (trivialRep : TopRep k G)) (0 : trivialRep ⟶ (zeroRep : TopRep k G))
    (by simp)

omit [IsTopologicalGroup G] in
theorem idZero_contShortExact : ContShortExact (idZero : ShortComplex (TopRep k G)) where
  isEmbedding_f := IsEmbedding.id
  exact y _ := ⟨y, rfl⟩
  exists_section := ⟨ContinuousMap.const _ 0, fun _ ↦ rfl⟩
  continuous_smul := continuous_snd

-- The functor acts on morphisms by Mathlib's `cochainsMap` along the identity.
example {X Y : TopRep k G} (f : X ⟶ Y) :
    (homogeneousCochainsFunctor k G).map f = cochainsMap (.id G) f := rfl

-- The forgotten cochain complexes of `idZero` form a short exact sequence, for compact `G`.
example [CompactSpace G] :
    ((idZero : ShortComplex (TopRep k G)).map (cochainsModuleCatFunctor k G)).ShortExact :=
  map_cochainsModuleCatFunctor_shortExact idZero_contShortExact

end MathlibExtTest.ContShortExact
