/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraph

/-!
# Assembling edge-indexed multigraphs on disjoint vertex sets

A component can be embedded in a larger vertex set without adding incidences. A dependent sum
then combines a family of components with distinct vertex and edge identities, preserving their
degrees before connector edges are added.
-/

@[expose] public section

namespace SimpleGraph.EdgeIndexedMultigraph

variable {V W E : Type*} (M : EdgeIndexedMultigraph V E)

/-- **Extend an edge-indexed multigraph along a vertex embedding.**
Move a multigraph into a larger vertex type along an embedding, keeping its edge identities.

Source: introduced here. -/
def extendVertices (f : V ↪ W) : EdgeIndexedMultigraph W E where
  ends e := Sym2.map f (M.ends e)
  loopless e w h := by
    obtain ⟨⟨u, v⟩, he⟩ := Sym2.mk_surjective (M.ends e)
    change s(u, v) = M.ends e at he
    rw [← he, Sym2.map_mk] at h
    rcases Sym2.eq_iff.mp h with hs | hs
    all_goals
      have huv := f.injective (hs.1.trans hs.2.symm)
      subst v
      exact M.loopless e u he.symm

/- A vertex in the larger type is incident to an edge exactly when it is the image of an
incident vertex in the original graph. -/
theorem extendVertices_inc_iff (f : V ↪ W) (w : W) (e : E) :
    (M.extendVertices f).Inc w e ↔ ∃ v, M.Inc v e ∧ f v = w := by
  change w ∈ Sym2.map f (M.ends e) ↔ _
  rw [Sym2.mem_map]
  rfl

@[simp]
theorem extendVertices_inc_apply (f : V ↪ W) (v : V) (e : E) :
    (M.extendVertices f).Inc (f v) e ↔ M.Inc v e := by
  rw [M.extendVertices_inc_iff]
  constructor
  · rintro ⟨u, hu, huv⟩
    rwa [f.injective huv] at hu
  · exact fun h => ⟨v, h, rfl⟩

/- Embedding the vertex type preserves degrees at the embedded vertices. -/
@[simp]
theorem extendVertices_degree_apply (f : V ↪ W) (v : V) :
    (M.extendVertices f).degree (f v) = M.degree v := by
  rw [degree_eq_ncard_inc, degree_eq_ncard_inc]
  have h : {e | (M.extendVertices f).Inc (f v) e} = {e | M.Inc v e} :=
    Set.ext fun e => M.extendVertices_inc_apply f v e
  rw [h]

/- A vertex outside the embedded component has degree zero. -/
theorem extendVertices_degree_outside (f : V ↪ W) {w : W} (hw : w ∉ Set.range f) :
    (M.extendVertices f).degree w = 0 := by
  have h : {e | (M.extendVertices f).Inc w e} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    fun e he => by
      obtain ⟨v, -, hv⟩ := (M.extendVertices_inc_iff f w e).mp he
      exact hw ⟨v, hv⟩
  rw [degree_eq_ncard_inc, h, Set.ncard_empty]

variable {ι : Type*} {Vertices Edges : ι → Type*}

/- The inclusion of one component into a dependent sum of vertex types. -/
def componentEmbedding (i : ι) : Vertices i ↪ Σ j, Vertices j :=
  ⟨Sigma.mk i, fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩

/-- **Disjoint union of a dependent family of edge-indexed multigraphs.**
The disjoint union of a family of multigraphs with potentially different vertex types.

Source: introduced here. -/
def sigmaUnion (components : ∀ i, EdgeIndexedMultigraph (Vertices i) (Edges i)) :
    EdgeIndexedMultigraph (Σ i, Vertices i) (Σ i, Edges i) where
  ends e := ((components e.1).extendVertices (componentEmbedding e.1)).ends e.2
  loopless e := ((components e.1).extendVertices (componentEmbedding e.1)).loopless e.2

/- An edge incident to a vertex of the disjoint union belongs to the same component. -/
theorem sigmaUnion_index_eq_of_inc (components : ∀ i, EdgeIndexedMultigraph (Vertices i) (Edges i))
    {v : Σ i, Vertices i} {e : Σ i, Edges i} (h : (sigmaUnion components).Inc v e) :
    e.1 = v.1 := by
  change ((components e.1).extendVertices (componentEmbedding e.1)).Inc v e.2 at h
  obtain ⟨w, -, hw⟩ := ((components e.1).extendVertices_inc_iff (componentEmbedding e.1) v e.2).mp h
  exact congrArg Sigma.fst hw

@[simp]
theorem sigmaUnion_inc_mk (components : ∀ i, EdgeIndexedMultigraph (Vertices i) (Edges i))
    (i : ι) (v : Vertices i) (e : Edges i) :
    (sigmaUnion components).Inc ⟨i, v⟩ ⟨i, e⟩ ↔ (components i).Inc v e :=
  (components i).extendVertices_inc_apply (componentEmbedding i) v e

/- Degrees in a disjoint union are the degrees in the corresponding component. -/
theorem sigmaUnion_degree_mk (components : ∀ i, EdgeIndexedMultigraph (Vertices i) (Edges i))
    (i : ι) (v : Vertices i) : (sigmaUnion components).degree ⟨i, v⟩ = (components i).degree v := by
  rw [degree_eq_ncard_inc, degree_eq_ncard_inc]
  have h : {e : Σ i, Edges i | (sigmaUnion components).Inc ⟨i, v⟩ e} =
      Sigma.mk i '' {e | (components i).Inc v e} := by
    ext e
    constructor
    · intro he
      obtain ⟨j, e⟩ := e
      have hj : j = i := sigmaUnion_index_eq_of_inc components he
      subst j
      exact ⟨e, (sigmaUnion_inc_mk components i v e).mp he, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact (sigmaUnion_inc_mk components i v e).mpr he
  rw [h]
  exact Set.ncard_image_of_injective _ (componentEmbedding (Vertices := Edges) i).injective

end SimpleGraph.EdgeIndexedMultigraph
