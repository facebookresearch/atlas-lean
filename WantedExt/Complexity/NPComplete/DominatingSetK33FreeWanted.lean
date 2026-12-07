/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# DOMINATING SET for K₃,₃-free graphs is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT2] DOMINATING SET, comment:
remains NP-complete for planar graphs with maximum vertex degree 3;
D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6 (1985),
434-451, doi:10.1016/0196-6774(85)90012-4, Table 1 (row "K3,3-free", column DOMINATING SET);
C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva, "Revising Johnson's table for the
21st century", Discrete Applied Mathematics 323 (2022), 184-200,
doi:10.1016/j.dam.2021.05.021, Table 1 (row K3,3-FREE*, column DOM SET: "N [GJ]").
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DominatingSetK33FreeDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetK33Free

open MetaMathlibExt.Complexity.NPComplete.DominatingSet
  (DominatingSetInstance Graph DominatingSetFeasible)

/-!
# DOMINATING SET for K₃,₃-free graphs is NP-complete

INSTANCE: a graph `G = (V, E)` with no subgraph homeomorphic to `K₃,₃`, and a positive integer
`K ≤ |V|`. QUESTION: is there a dominating set of size `K` or less for `G`, i.e., a subset
`V' ⊆ V` with `|V'| ≤ K` such that for all `u ∈ V - V'` there is a `v ∈ V'` for which
`{u, v} ∈ E`?

This is the restriction of DOMINATING SET (`CSLibExt.Complexity.NPComplete.DominatingSetDefs`,
[GT2]) to the class that Johnson's 1985 table calls "K3,3-free" and de Figueiredo et al. call
K3,3-FREE*: "the class of graphs that contain no subgraphs homeomorphic to K3,3; in other words,
the class of graphs that do not contain K3,3 as a topological minor". The instance, the graph,
the parent well-formedness condition (a simple edge list) and the question are that module's; the
restriction and the bound `0 < K ≤ |V|` ([GT2]) are added to `WellFormed`. Every planar graph is
K3,3-free (Kuratowski), so the class contains the planar graphs of maximum degree 3, on which
[GT2] records the problem NP-complete; de Figueiredo et al. derive the K3,3-free entries from the
planar ones in this way.

Since `K₃,₃` has no vertex of degree 2, a graph is homeomorphic to `K₃,₃` exactly when it is a
subdivision of `K₃,₃`. `HasK33Subdivision G` says that `G` contains one: six distinct branch
vertices `a₀, a₁, a₂, b₀, b₁, b₂` and, for all `i, j`, a path from `aᵢ` to `bⱼ`, where two
different paths share no vertex other than a common endpoint (a vertex on two different paths is
an endpoint of each, hence a branch vertex they share).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **DOMINATING SET belongs to NP for K₃,₃-free graphs.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem_wanted dominatingSetK33Free_mem_NP :
    dominatingSetK33FreeDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to DOMINATING SET for K₃,₃-free graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT2], comment; Johnson (1985),
Table 1; de Figueiredo, de Melo, Sasaki and Silva (2022), Table 1. -/
public theorem_wanted satDec_polyManyOneRed_dominatingSetK33Free :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dominatingSetK33FreeDec

end MetaMathlibExt.Complexity.NPComplete.DominatingSetK33Free
