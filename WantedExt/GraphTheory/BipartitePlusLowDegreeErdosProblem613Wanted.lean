/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Bipartite plus low-degree decompositions (Erdős Problem 613)

Erdős Problem 613: let `n ≥ 3` and `G` be a graph with `C(2n+1, 2) - C(n, 2) - 1` edges. Must `G` be
the union of a bipartite graph and a graph with maximum degree less than `n`?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import MathlibExt.GraphTheory.BipartitePlusLowDegreeErdosProblem613

@[expose] public section

namespace MathlibExt.GraphTheory.BipartitePlusLowDegreeErdosProblem613Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #613, https://www.erdosproblems.com/613 (status
DISPROVED (LEAN)). UnsolvedMath record UM-30006951 (`EP-613`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Graphs are finite, on `Fin m` for any `m`; the union is `G = B ⊔ D` with `B.IsBipartite` and every
vertex of degree less than `n` in `D`. Equivalently the problem asks whether `r̂(K_{1,n}, 𝓕) =
C(2n+1, 2) - C(n, 2)` for the size Ramsey number of the star `K_{1,n}` versus the family `𝓕` of odd
cycles. Compared with the formal-conjectures statement `ErdosProblems/613.lean` (equivalent; no code
imported).
-/

end MathlibExt.GraphTheory.BipartitePlusLowDegreeErdosProblem613Wanted
