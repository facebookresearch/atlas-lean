/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RepresentationTheory.Homological.ContCohomology.CoindTopology

/-!
# Topology of iterated coinduction

The joint-continuity hypothesis is satisfiable (trivial actions), local compactness is found for
compact groups, and the resolution statements are probed at level `2` and at the identity.
-/

namespace MathlibExtTest.CoindTopology

open CategoryTheory Topology TopRep ContinuousCohomology

variable {k G : Type} [Ring k] [TopologicalSpace k] [IsTopologicalRing k] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]

/-- The trivial representation of `G` on `k`. -/
abbrev trivialRep : TopRep k G := TopRep.of (ContRepresentation.trivial k G k)

-- The trivial action is jointly continuous.
omit [IsTopologicalGroup G] in
theorem trivialRep_continuous :
    Continuous fun p : G × (trivialRep : TopRep k G) ↦ (trivialRep : TopRep k G).ρ p.1 p.2 :=
  continuous_snd

-- Joint continuity passes to `C(G, k)` for a compact group (locally compact by instance).
example [CompactSpace G] :
    Continuous fun p : G × (trivialRep : TopRep k G).coind₁ ↦
      (trivialRep : TopRep k G).coind₁.ρ p.1 p.2 :=
  continuous_coind₁_smul trivialRep_continuous

-- ... and to the second term of the resolution, for a locally compact group.
example [LocallyCompactSpace G] :
    Continuous fun p : G × resolutionX (trivialRep : TopRep k G) 2 ↦
      (resolutionX (trivialRep : TopRep k G) 2).ρ p.1 p.2 :=
  continuous_resolutionX_smul trivialRep_continuous 2

-- The resolution statements at the identity morphism, at level `2`.
example (X : TopRep k G) : IsEmbedding (resolutionMap (.id G) (𝟙 X) 2) :=
  isEmbedding_resolutionMap (𝟙 X) IsEmbedding.id 2

example (X : TopRep k G) :
    ∃ s' : C(resolutionX X 2, resolutionX X 2), ∀ x, resolutionMap (.id G) (𝟙 X) 2 (s' x) = x :=
  exists_section_resolutionMap (𝟙 X) (ContinuousMap.id X) (fun _ ↦ rfl) 2

-- Exactness of `X —id→ X —0→ X` at the middle term passes to level `2`.
example (X : TopRep k G) (y : resolutionX X 2) :
    resolutionMap (.id G) (0 : X ⟶ X) 2 y = 0 ↔ y ∈ Set.range (resolutionMap (.id G) (𝟙 X) 2) :=
  resolutionMap_eq_zero_iff (𝟙 X) 0 IsEmbedding.id (fun y ↦ ⟨fun _ ↦ ⟨y, rfl⟩, fun _ ↦ rfl⟩) 2 y

end MathlibExtTest.CoindTopology
