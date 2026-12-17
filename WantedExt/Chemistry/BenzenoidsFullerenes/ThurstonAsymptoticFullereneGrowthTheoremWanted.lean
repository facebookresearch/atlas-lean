/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Domains.Chemistry.BenzenoidsFullerenes.FullereneModels

/-!
# Thurston's growth bound for fullerenes

The number of fullerenes with at most $n$ vertices, counted up to graph isomorphism, is at most
a constant times $n^{10}$.

## References

W. P. Thurston, *Shapes of polyhedra and triangulations of the sphere*, Geometry & Topology
Monographs 1 (1998), 511–549, https://doi.org/10.2140/gtm.1998.1.511, read as
arXiv:math/9801088v2.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Chemistry.BenzenoidsFullerenes

open Domains.Chemistry.BenzenoidsFullerenes

/-- Thurston's growth bound: there is a constant $C > 0$ such that $N(n) \le C n^{10}$ for every
$n \ge 20$, where $N(n)$ is the number of isomorphism classes of fullerene graphs with at most $n$
vertices.

Source: W. P. Thurston, *Shapes of polyhedra and triangulations of the sphere*, Geometry & Topology
Monographs 1 (1998), 511–549 (§6, p. 538), https://doi.org/10.2140/gtm.1998.1.511, read as
arXiv:math/9801088v2, which proves that there are $O(n^{10})$ triangulations of the sphere with at
most $2n$ triangles and at most six triangles at each vertex. The source does not state the bound
for fullerene graphs; it follows here from the source's bound, using that the dual of a fullerene
graph with $m$ vertices is a triangulation of the sphere with $m$ triangles, twelve vertices of
degree $5$ and all other vertices of degree $6$ (F. Kardoš, D. Král', J. Miškuf and J.-S. Sereni,
*Fullerene graphs have exponentially many perfect matchings*, Journal of Mathematical Chemistry 46
(2009), 443–447, https://doi.org/10.1007/s10910-008-9471-7, read as arXiv:0801.1438v2, §2, p. 3),
and that the faces of a $3$-connected planar graph are determined by the graph (B. Grünbaum and
T. S. Motzkin, *The Number of Hexagons and the Simplicity of Geodesics on Certain Polyhedra*,
Canadian Journal of Mathematics 15 (1963), 744–751, §1, p. 745,
https://doi.org/10.4153/cjm-1963-071-3). -/
public theorem_wanted thurston_fullerene_count :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 20 ≤ n → (fullereneCountUpTo n : ℝ) ≤ C * (n : ℝ) ^ 10

end WantedExt.Chemistry.BenzenoidsFullerenes
