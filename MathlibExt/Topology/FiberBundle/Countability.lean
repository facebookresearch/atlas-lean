/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.FiberBundle.Basic

/-!
# Total spaces of fiber bundles are second countable

The total space of a fiber bundle is second countable when the base `B` and the model fiber `F`
are second countable. Countably many base sets of local trivializations cover `B`; over each one
the total space is an open set homeomorphic to a subspace of `B × F`, which is second countable,
and a space covered by countably many open second-countable sets is second countable. In
particular the tangent bundle of a second-countable manifold modelled on a second-countable
model vector space is second countable.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Proposition 3.18 (the second countability of the tangent bundle, proved here
  for all fiber bundles).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

namespace FiberBundle

variable {B : Type*} {F : Type*} {E : B → Type*}
variable [TopologicalSpace B] [TopologicalSpace F]
variable [TopologicalSpace (Bundle.TotalSpace F E)]
variable [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
variable [SecondCountableTopology B] [SecondCountableTopology F]

/-- The total space of a fiber bundle over a second-countable base with second-countable model
fiber is second countable. -/
instance secondCountableTopology_totalSpace :
    SecondCountableTopology (Bundle.TotalSpace F E) := by
  -- Countably many trivializations cover the base.
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun b : B ↦ (trivializationAt F E b).baseSet)
    (fun b ↦ (trivializationAt F E b).open_baseSet)
  have : Countable T := hTc.to_subtype
  -- The source of each trivialization is homeomorphic to its target in `B × F`.
  have (i : T) : SecondCountableTopology (trivializationAt F E (i : B)).source :=
    (trivializationAt F E (i : B)).toOpenPartialHomeomorph.toHomeomorphSourceTarget
      |>.isEmbedding.isInducing.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := fun i : T ↦ (trivializationAt F E (i : B)).source)
    (fun i ↦ (trivializationAt F E (i : B)).open_source) ?_
  refine Set.eq_univ_of_forall fun z ↦ ?_
  have hz : z.proj ∈ ⋃ i ∈ T, (trivializationAt F E i).baseSet := by
    rw [hT]
    exact Set.mem_iUnion.2 ⟨z.proj, FiberBundle.mem_baseSet_trivializationAt' z.proj⟩
  obtain ⟨i, hiT, hzi⟩ := Set.mem_iUnion₂.1 hz
  exact Set.mem_iUnion.2 ⟨⟨i, hiT⟩, (trivializationAt F E i).mem_source.2 hzi⟩

end FiberBundle
