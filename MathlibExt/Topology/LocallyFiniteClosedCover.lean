/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.LocallyFinite

/-!
# Locally finite closed covers by embedded spaces determine the topology

Let `φ i : Xᵢ → X` be embeddings with closed images forming a locally finite cover of `X`. Then
a set `S ⊆ X` is closed if and only if every preimage `φ i ⁻¹' S` is closed: each `S ∩ range (φ i)`
is then closed, and a locally finite union of closed sets is closed.

## Main results

* `Topology.isClosed_iff_forall_isClosed_preimage_of_locallyFinite`
-/

@[expose] public section

open Topology

namespace Topology

/-- If the `φ i` are embeddings whose closed ranges form a locally finite cover of `X`, then `S`
is closed if and only if `φ i ⁻¹' S` is closed for every `i`. -/
theorem isClosed_iff_forall_isClosed_preimage_of_locallyFinite
    {X : Type*} [TopologicalSpace X] {ι : Type*} {Xᵢ : ι → Type*}
    [(i : ι) → TopologicalSpace (Xᵢ i)]
    (φ : ∀ i, Xᵢ i → X)
    (hemb : ∀ i, IsEmbedding (φ i))
    (hcov : ⋃ i, Set.range (φ i) = Set.univ)
    (hclosed : ∀ i, IsClosed (Set.range (φ i)))
    (hlf : LocallyFinite fun i => Set.range (φ i)) :
    ∀ S : Set X, IsClosed S ↔ ∀ i, IsClosed ((φ i) ⁻¹' S) := by
  intro S
  constructor
  · intro hS i
    exact hS.preimage (hemb i).continuous
  · intro hpre
    have hce : ∀ i, IsClosedEmbedding (φ i) := fun i =>
      { toIsEmbedding := hemb i, isClosed_range := hclosed i }
    have hcl : ∀ i, IsClosed (S ∩ Set.range (φ i)) := by
      intro i
      have h1 := (hce i).isClosedMap _ (hpre i)
      rwa [Set.image_preimage_eq_inter_range] at h1
    have hunion : S = ⋃ i, (S ∩ Set.range (φ i)) := by
      rw [← Set.inter_iUnion, hcov, Set.inter_univ]
    rw [hunion]
    exact (hlf.subset (fun i => Set.inter_subset_right)).isClosed_iUnion hcl

end Topology
