/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# TOPOLOGICAL BANDWIDTH is NP-complete

Source:
F. S. Makedon, C. H. Papadimitriou and I. H. Sudborough, "Topological bandwidth", SIAM Journal
on Algebraic and Discrete Methods 6 (1985), 418-444, doi:10.1137/0606044 (conference version:
CAAP '83, Lecture Notes in Computer Science (1983), 317-331, doi:10.1007/3-540-12727-5_19);
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT40] BANDWIDTH (the underlying measure).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import WantedExt.Complexity.NPComplete.BandwidthWanted

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TopologicalBandwidth

open MetaMathlibExt.Complexity.NPComplete.Bandwidth (BandwidthInstance)

/-!
# TOPOLOGICAL BANDWIDTH is NP-complete

INSTANCE: a finite simple undirected graph `G = (V, E)` and a positive integer `K`.
QUESTION: is the topological bandwidth of `G` at most `K`, that is, is there a graph `G'`
obtained from `G` by subdividing some of its edges with some number (possibly zero) of
degree-two vertices whose bandwidth is at most `K`?

Makedon, Papadimitriou and Sudborough define the topological bandwidth `tb(G)` as the minimum
bandwidth of all graphs obtained from `G` by subdividing some of `G`'s edges with some number
(possibly zero) of degree-two vertices (the homeomorphic images of `G`), and prove that the
Topological Bandwidth problem is NP-complete, even for graphs of maximum degree three.

The subdivided graph is built explicitly (`subdivide`): for subdivision counts `s` (one per
edge, in edge-list order), the `k`-th edge `(a, b)` with `s[k] = m` is replaced by the path
`a, v₁, …, vₘ, b` through `m` fresh vertices, numbered consecutively after the original `n`
vertices and the fresh vertices of the earlier edges (`m = 0` keeps the edge `(a, b)`). The
bandwidth of the subdivided graph is the BANDWIDTH predicate of `BandwidthWanted`, reused
unchanged: a bijective labelling of the vertices by `0, …, n' - 1` in which the endpoints of
every edge get labels at most `K` apart.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- The edges of the subdivided graph: starting with fresh vertex `next`, the edge `(a, b)` with
subdivision count `m` becomes the path `a, next, …, next + m - 1, b` (its consecutive pairs);
the remaining edges continue with fresh vertex `next + m`. -/
def subdivideEdges : ℕ → List (ℕ × ℕ) → List ℕ → List (ℕ × ℕ)
  | next, e :: es, m :: ms =>
      List.zip (e.1 :: List.range' next m) (List.range' next m ++ [e.2]) ++
        subdivideEdges (next + m) es ms
  | _, _, _ => []

/-- The graph obtained by subdividing the `k`-th edge with `s[k]` new degree-two vertices,
as a BANDWIDTH instance with the same bound `K`: `n + Σ s` vertices, the fresh vertices
numbered from `n` on. -/
def subdivide (i : BandwidthInstance) (s : List ℕ) : BandwidthInstance :=
  (i.1 + s.sum, subdivideEdges i.1 i.2.1 s, i.2.2)

/-- Well-formedness of an instance: a well-formed BANDWIDTH instance (a simple graph given by
an edge list on `Fin n`) with `0 < K`. -/
def WellFormed (i : BandwidthInstance) : Prop :=
  Bandwidth.WellFormed i ∧ 0 < i.2.2

/-- Some subdivision of the graph (one count per edge) has bandwidth at most `K`. -/
def TopologicalBandwidthFeasible (i : BandwidthInstance) : Prop :=
  ∃ s : List ℕ, s.length = i.2.1.length ∧ Bandwidth.BandwidthFeasible (subdivide i s)

open Classical in
/-- TOPOLOGICAL BANDWIDTH as a decision problem over bitstrings. -/
noncomputable def topologicalBandwidthDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := BandwidthInstance) x with
  | some i => decide (WellFormed i ∧ TopologicalBandwidthFeasible i)
  | none => false

/-- **TOPOLOGICAL BANDWIDTH belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted topologicalBandwidth_mem_NP :
    topologicalBandwidthDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to TOPOLOGICAL BANDWIDTH.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Makedon, Papadimitriou and Sudborough (1985). -/
public theorem_wanted satDec_polyManyOneRed_topologicalBandwidth :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec topologicalBandwidthDec

end MetaMathlibExt.Complexity.NPComplete.TopologicalBandwidth
