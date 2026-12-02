/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.SchottkyTreeAction

/-!
# Free group actions on graphs

For a group acting by automorphisms of an undirected simple graph, freeness means that only the
identity can fix a vertex or an unordered edge. This is stronger than freeness on vertices: an
element can reverse a dart (swap the endpoints of its edge) without fixing either endpoint.

## References

* Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022
  (version of July 29, 2022), [Definition 3.1.8](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf).
-/

@[expose] public section

namespace MetaMathlibExt

open CerednikDrinfeld.Mumford

variable {G V : Type*} [Group G] [MulAction G V] {X : SimpleGraph V}

/-- **Free action of a group on a graph.** For the action of a group $G$ on an undirected simple
graph $X$ by graph automorphisms, freeness means that each vertex stabilizer is trivial and an
element fixing any unordered edge is the identity. The unordered edge is represented by the
edge of a dart, so swapping its endpoints also counts as fixing the edge. See Löh,
Definition 3.1.8. -/
def IsFreeGraphAction (G : Type*) [Group G] (X : SimpleGraph V) [MulAction G V]
    [GraphAction G X] : Prop :=
  (∀ v : V, MulAction.stabilizer G v = ⊥) ∧
    ∀ (g : G) (d : X.Dart), (g • d).edge = d.edge → g = 1

/-- **Freeness on vertices and absence of inversions.** An action by graph automorphisms is free
on the graph exactly when it is cancellative on vertices (free as a set action) and no group
 element sends a dart to its reverse. -/
theorem isFreeGraphAction_iff [GraphAction G X] : IsFreeGraphAction G X ↔
    IsCancelSMul G V ∧ ∀ (g : G) (d : X.Dart), g • d ≠ d.symm := by
  constructor
  · rintro ⟨hvertex, hedge⟩
    refine ⟨isCancelSMul_iff_stabilizer_eq_bot.mpr hvertex, ?_⟩
    intro g d h
    have hg : g = 1 := hedge g d (by rw [h, SimpleGraph.Dart.edge_symm])
    exact d.symm_ne (by simpa only [hg, one_smul] using h.symm)
  · rintro ⟨hvertex, hinv⟩
    refine ⟨isCancelSMul_iff_stabilizer_eq_bot.mp hvertex, ?_⟩
    intro g d he
    rcases (SimpleGraph.dart_edge_eq_iff _ _).mp he with hfix | hflip
    · apply IsCancelSMul.eq_one_of_smul (x := d.fst)
      simpa only [smul_dart_fst] using congrArg (fun z : X.Dart => z.fst) hfix
    · exact (hinv g d hflip).elim

end MetaMathlibExt
