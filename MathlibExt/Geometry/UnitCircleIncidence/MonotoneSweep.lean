/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.SzemerediTrotter.CrossingLemma

/-!
# A planar edge bound for drawings by `x`-monotone arcs

A drawing of a graph whose vertices have distinct abscissae and whose edges are graphs of
continuous functions over the interval between the abscissae of their endpoints has, in each
crossing-free subdrawing, at most three times as many edges as vertices.

## Main result

* `UnitCircleIncidence.monotone_edge_bound`
-/

@[expose] public section

namespace MathlibExt.Geometry.UnitCircleIncidence

open Set Function MathlibExt.Geometry.SzemerediTrotter

/-- **Planar edge bound for `x`-monotone drawings.** Let `D` be a drawing of `G` whose vertices have
pairwise distinct abscissae (`hx`) and in which every edge, oriented from its left endpoint `u` to
its right endpoint `v`, is drawn as the graph `{(x, φ x) | (D.vertexMap u).1 ≤ x ≤ (D.vertexMap v).1}`
of a function `φ` continuous on that interval (`hmono`). If `E` is a set of edges of `G` (`hsub`)
whose endpoints all lie in `t` (`hends`) and no crossing of `D` has both of its edges in `E`
(`hfree`), then `E` has at most `3 * |t|` elements. -/
theorem monotone_edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : GraphDrawing G)
    (hx : Injective fun v => (D.vertexMap v).1)
    (hmono : ∀ u v : V, ∀ h : G.Adj u v, (D.vertexMap u).1 < (D.vertexMap v).1 →
      ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc (D.vertexMap u).1 (D.vertexMap v).1) ∧
        range (D.edgeArc h).toFun =
          (fun x => (x, φ x)) '' Icc (D.vertexMap u).1 (D.vertexMap v).1)
    (t : Finset V) (E : Finset (Sym2 V))
    (hsub : E ⊆ G.edgeFinset) (hends : ∀ e ∈ E, e.toFinset ⊆ t)
    (hfree : ∀ x ∈ D.crossings,
      CrossingDeletion.firstEdge x ∉ E ∨ CrossingDeletion.secondEdge x ∉ E) :
    E.card ≤ 3 * t.card := by
  sorry

end MathlibExt.Geometry.UnitCircleIncidence
