/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraph

/-!
# The incidence line multigraph

`EdgeIndexedMultigraph.lineGraph` remembers whether two edges meet. Here the shared vertex is
part of the new edge's identity, so the two incidences of parallel edges remain distinguishable.
The unordered pair in that identity avoids choosing an order on the original edges.
-/

namespace SimpleGraph.EdgeIndexedMultigraph

/-- **Line multigraph with one edge per shared endpoint.** The vertices of $L(M)$ are the edges
of the loopless multigraph $M$. For distinct edges $e$ and $f$, each vertex incident with both
specifies one edge of $L(M)$ joining $e$ to $f$. Thus parallel edges of $M$ are joined twice
in $L(M)$, and $L(M)$ has no loops.

Sources:
- O. V. Borodin, A. V. Kostochka and D. R. Woodall, *On kernel-perfect orientations of line
  graphs*, [§1, p. 46, paragraph before Theorem 1](https://kostochk.web.illinois.edu/docs/2000/dm1998BorWoo.pdf#page=2),
  specify two line edges when the original edges have two common ends. Here a line edge is
  an unordered pair of distinct edges together with a common endpoint, giving one edge for
  a single common endpoint and none for disjoint edges. Looplessness is proved here.
- J. McDonald, *On Galvin orientations of line graphs and list-edge-colouring*,
  §1, p. 2, before Lemma 1. -/
@[expose] public def lineMultigraph {V E : Type*} (M : EdgeIndexedMultigraph V E) :
    EdgeIndexedMultigraph E {p : Sym2 E × V // ¬p.1.IsDiag ∧ ∀ e ∈ p.1, M.Inc p.2 e} where
  ends p := p.val.1
  loopless p _ he := p.property.1 (he ▸ Sym2.mk_isDiag_iff.mpr rfl)

end SimpleGraph.EdgeIndexedMultigraph
