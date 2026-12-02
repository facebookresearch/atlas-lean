/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Free group actions on graphs

For an action on the vertices of an undirected simple graph, freeness means that the action is by
graph automorphisms and only the identity can fix a vertex or an unordered edge. This is stronger
than freeness on vertices: an element can swap the endpoints of an edge without fixing either one.

## References

* Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022
  (version of July 29, 2022), [Definition 3.1.8](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf).
-/

@[expose] public section

namespace MetaMathlibExt

variable {G V : Type*} [Group G] [MulAction G V] {X : SimpleGraph V}

/-- **Free action of a group on a graph.** An action of a group $G$ on the vertices of an
undirected simple graph $X$ is free on $X$ if each group element preserves and reflects adjacency,
each vertex stabilizer is trivial, and an element fixing any unordered edge is the identity.
In particular, swapping the endpoints of an edge is not allowed. See Löh, Definition 3.1.8. -/
def IsFreeGraphAction (G : Type*) [Group G] (X : SimpleGraph V) [MulAction G V] : Prop :=
  (∀ (g : G) (u v : V), X.Adj (g • u) (g • v) ↔ X.Adj u v) ∧
    (∀ v : V, MulAction.stabilizer G v = ⊥) ∧
    ∀ (g : G) ⦃u v : V⦄, X.Adj u v → Sym2.map (g • ·) s(u, v) = s(u, v) → g = 1

/-- **Freeness on vertices and absence of inversions.** A group action on the vertices of a
simple graph is free on the graph exactly when it acts by graph automorphisms, is cancellative on
vertices (free as a set action), and never swaps the endpoints of an edge. -/
theorem isFreeGraphAction_iff : IsFreeGraphAction G X ↔
    (∀ (g : G) (u v : V), X.Adj (g • u) (g • v) ↔ X.Adj u v) ∧ IsCancelSMul G V ∧
      ∀ (g : G) ⦃u v : V⦄, X.Adj u v → g • u = v → g • v ≠ u := by
  constructor
  · rintro ⟨hadj, hvertex, hedge⟩
    refine ⟨hadj, isCancelSMul_iff_stabilizer_eq_bot.mpr hvertex, ?_⟩
    intro g u v huv hgu hgv
    have hg := hedge g huv (by rw [Sym2.map_mk, Sym2.eq_iff]; exact Or.inr ⟨hgu, hgv⟩)
    exact huv.ne (by simpa [hg] using hgu)
  · rintro ⟨hadj, hvertex, hinv⟩
    refine ⟨hadj, isCancelSMul_iff_stabilizer_eq_bot.mp hvertex, ?_⟩
    intro g u v huv he
    rw [Sym2.map_mk, Sym2.eq_iff] at he
    exact he.elim (fun h => IsCancelSMul.eq_one_of_smul h.1) (fun h => (hinv g huv h.1 h.2).elim)

end MetaMathlibExt
