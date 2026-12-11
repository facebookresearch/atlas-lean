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

Source: J. McDonald, *On Galvin orientations of line graphs and list-edge-colouring*,
[§1, p. 2, before Lemma 1](https://arxiv.org/pdf/1508.01820v1#page=2).
McDonald gives the shared-end multiplicities: two for parallel edges, one for adjacent
nonparallel edges, and zero otherwise. The representation by an unordered pair and a shared
endpoint is defined here; looplessness for this representation on arbitrary vertex and edge
types is not stated in the source and is proved here. -/
@[expose] public def lineMultigraph {V E : Type*} (M : EdgeIndexedMultigraph V E) :
    EdgeIndexedMultigraph E {p : Sym2 E × V // ¬p.1.IsDiag ∧ ∀ e ∈ p.1, M.Inc p.2 e} where
  ends p := p.val.1
  loopless p _ he := p.property.1 (he ▸ Sym2.mk_isDiag_iff.mpr rfl)

end SimpleGraph.EdgeIndexedMultigraph
