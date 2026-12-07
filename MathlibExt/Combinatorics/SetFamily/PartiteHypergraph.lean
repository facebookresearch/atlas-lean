/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/RyserOddExtensions.lean`, lines 13–42
(`openai/math` at `3344da59991ed94f9ba711217b29c1d760badfa6`).
Original copyright notice: none stated in the source file.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
Adapted portion: vertex covers, matching size, and the condition on the parts of each edge.
-/

module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Find
public import MathlibExt.Combinatorics.SetFamily.UniformHypergraph

/-! # Matchings, vertex covers, and labelled parts of finite hypergraphs -/

namespace SetFamily

variable {V I : Type*}

/-- Each edge contains exactly one vertex of each label under the part map `part`. -/
@[expose] public def IsPartiteUniform (H : Finset (Finset V)) (part : V → I) : Prop :=
  ∀ e ∈ H, ∀ i : I, ∃! v : V, v ∈ e ∧ part v = i

variable [DecidableEq V]

/-- A vertex cover meets every edge in the family. -/
@[expose] public def IsVertexCover (H : Finset (Finset V)) (C : Finset V) : Prop :=
  ∀ e ∈ H, (C ∩ e).Nonempty

/-- The largest number of edges in a pairwise disjoint subfamily of `H`. -/
@[expose] public noncomputable def matchingNumber (H : Finset (Finset V)) : ℕ := by
  classical
  exact (H.powerset.filter fun F : Finset (Finset V) =>
    (↑F : Set (Finset V)).Pairwise Disjoint).sup Finset.card

/-- The minimum size of a vertex cover of `H`, or `0` if no vertex cover exists. -/
@[expose] public noncomputable def vertexCoverNumber (H : Finset (Finset V)) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, ∃ C, IsVertexCover H C ∧ C.card = k then Nat.find h else 0

/-- A nonempty intersecting family has matching number one. -/
public theorem matchingNumber_eq_one_of_nonempty_intersecting {H : Finset (Finset V)}
    (hne : H.Nonempty) (hi : IsIntersecting H) : matchingNumber H = 1 := by
  classical
  unfold matchingNumber
  apply le_antisymm
  · apply Finset.sup_le
    intro F hF
    obtain ⟨hsub, hpair⟩ := Finset.mem_filter.1 hF
    have hFH : F ⊆ H := Finset.mem_powerset.1 hsub
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    by_contra hne'
    obtain ⟨x, hx⟩ := hi a (hFH ha) b (hFH hb) hne'
    exact Finset.disjoint_left.1 (hpair ha hb hne') (Finset.mem_inter.1 hx).1
      (Finset.mem_inter.1 hx).2
  · obtain ⟨e, he⟩ := hne
    have hsingle : ({e} : Finset (Finset V)) ∈
        H.powerset.filter (fun F : Finset (Finset V) =>
          (↑F : Set (Finset V)).Pairwise Disjoint) := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.singleton_subset_iff.2 he), ?_⟩
      simp
    simpa using (Finset.le_sup (f := Finset.card) hsingle)

/-- A cover of minimum cardinality realizes the vertex cover number. -/
public theorem vertexCoverNumber_eq_card_of_minimal {H : Finset (Finset V)} {C : Finset V}
    (hC : IsVertexCover H C) (hmin : ∀ D, IsVertexCover H D → C.card ≤ D.card) :
    vertexCoverNumber H = C.card := by
  classical
  have hex : ∃ k : ℕ, ∃ D, IsVertexCover H D ∧ D.card = k := ⟨C.card, C, hC, rfl⟩
  unfold vertexCoverNumber
  rw [dite_eq_left hex]
  refine le_antisymm (Nat.find_min' hex ⟨C, hC, rfl⟩) ?_
  obtain ⟨D, hD, hr⟩ := Nat.find_spec hex
  rw [← hr]
  exact hmin D hD

end SetFamily
