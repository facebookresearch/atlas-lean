/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Circular flow numbers of (2t + 1)-graphs (Open Problem Garden 59997)

Open Problem Garden, Circular flow numbers of `r`-graphs (E. Steffen): a `(2t + 1)`-regular graph
`G` is a `(2t + 1)`-graph if `|∂_G(X)| ≥ 2t + 1` for every `X ⊆ V(G)` with `|X|` odd. Conjecture:
for every integer `t > 1`, every `(2t + 1)`-graph `G` has circular flow number `F_c(G) ≤ 2 + 2/t`.

This module re-exports the proved statement from
`MathlibExt.GraphTheory.CircularFlowOddRegularGraphsOpenGardenProblem59997`, along with its other
imports `Batteries.Util.ProofWanted` and
`MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraph`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraph
public import MathlibExt.GraphTheory.CircularFlowOddRegularGraphsOpenGardenProblem59997

/-!
Source: Open Problem Garden, Circular flow numbers of r-graphs (node 59997; E. Steffen),
http://www.openproblemgarden.org/op/circular_flow_numbers_of_r_graphs. UnsolvedMath record
UM-00003136 (`OPG-59997`), dataset ulamai/UnsolvedMath v1.8.0.

Graphs are finite, loopless and may have parallel edges, as in Steffen's and Mattiolo-Steffen's
papers (`r`-graphs are multigraphs); they are MathlibExt `EdgeIndexedMultigraph`s on finite vertex
and edge types. A nowhere-zero `r`-flow is the source's: an orientation (the head of each edge) and
real values `φ` with `1 ≤ |φ(e)| ≤ r - 1` and equal in- and out-sums at every vertex. `F_c(G)` is
the infimum of the `r` admitting one; the conjecture is read as: this set is nonempty and its
infimum is at most `2 + 2/t`. `∂_G(X)` is the set of edges with exactly one end in `X`.
-/
