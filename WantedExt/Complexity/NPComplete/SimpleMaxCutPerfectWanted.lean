/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SIMPLE MAX CUT for perfect graphs is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND16] MAX CUT (comment: SIMPLE MAX
CUT, all weights 1);
H. L. Bodlaender and K. Jansen, "On the complexity of the maximum cut problem", Nordic Journal of
Computing 7(1) (2000), 14-31 (conference version: STACS 94, Lecture Notes in Computer Science 775
(1994), 769-780, doi:10.1007/3-540-57785-8_189);
L. Lovász, "Normal hypergraphs and the perfect graph conjecture", Discrete Mathematics 2 (1972),
253-267, doi:10.1016/0012-365X(72)90006-4;
D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6 (1985),
434-451, doi:10.1016/0196-6774(85)90012-4, Table 1;
C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva, "Revising Johnson's table for the
21st century", Discrete Applied Mathematics 323 (2022), 184-200,
doi:10.1016/j.dam.2021.05.021, Table 1.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Karp.Color
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Combinatorics.SimpleGraph.PerfectGraph
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.MaxCutDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutPerfect

open MaxCut (MaxCutInstance MaxCutFeasible)
open MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted (IsPerfect)

/-!
# SIMPLE MAX CUT for perfect graphs is NP-complete

INSTANCE: a perfect graph `G = (V, E)` and a positive integer `K`.
QUESTION: is there a partition of `V` into disjoint sets `V₁` and `V₂` such that at least `K`
edges of `E` have one endpoint in `V₁` and one endpoint in `V₂`?

This is SIMPLE MAX CUT (MAX CUT [ND16] with all weights 1) restricted to perfect graphs. Johnson's
1985 table lists this entry as apparently open; the 2022 revision of the table by de Figueiredo, de
Melo, Sasaki and Silva lists it as NP-complete, citing Bodlaender and Jansen, who prove SIMPLE MAX
CUT NP-complete for graphs that are the complement of a bipartite graph (and for split graphs,
`MaxCutSplitGraphsWanted`). Complements of bipartite graphs are perfect: bipartite graphs are
perfect, and the complement of a perfect graph is perfect by Lovász's weak perfect graph theorem
(`MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted.lovasz_weak_perfect_graph`). So the
reduction of Bodlaender and Jansen produces instances of this class. Membership in NP: a cut is a
certificate, and whether a graph is perfect is decidable in polynomial time: perfect graphs are the
Berge graphs (no odd hole or odd antihole) by the strong perfect graph theorem of Chudnovsky,
Robertson, Seymour and Thomas (Annals of Mathematics 164 (2006), 51-229,
doi:10.4007/annals.2006.164.51), and Berge graphs are recognized in polynomial time by Chudnovsky,
Cornuéjols, Liu, Seymour and Vušković ("Recognizing Berge graphs", Combinatorica 25 (2005), 143-186,
doi:10.1007/s00493-005-0012-8). Adding or removing isolated vertices does not change whether a graph
is perfect, so the binary vertex count does not make the problem succinct (isolated vertices do not
change the answer either).

The instance, the simple-edge-list conditions and the question are those of MAXIMUM CUT
(`MaxCutDefs`, whose question counts edges), reused as in `MaxCutSplitGraphsWanted`; the
restriction adds that `Cslib.Complexity.Karp.edgeGraph` is perfect, and `0 < K`, to
`WellFormed`.

A graph is perfect when every induced subgraph has chromatic number equal to its clique number;
this is MathlibExt's `MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted.IsPerfect` (every
induced subgraph `G.induce s`, `s : Set V`, has `chromaticNumber = cliqueNum`), as in
`FeedbackVertexSetPerfectWanted`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- Well-formedness of an instance: a well-formed MAXIMUM CUT instance (a simple edge list on
the vertices `0, ..., n - 1`) whose graph is perfect, and `0 < K`. -/
def WellFormed (i : MaxCutInstance) : Prop :=
  MaxCut.WellFormed i ∧ IsPerfect (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1) ∧ 0 < i.2.2

open Classical in
/-- SIMPLE MAX CUT for perfect graphs as a decision problem over bitstrings. -/
noncomputable def simpleMaxCutPerfectDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MaxCutInstance) x with
  | some i => decide (WellFormed i ∧ MaxCutFeasible i)
  | none => false

/-- **SIMPLE MAX CUT for perfect graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted simpleMaxCutPerfect_mem_NP :
    simpleMaxCutPerfectDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to SIMPLE MAX CUT for perfect graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND16]; Bodlaender and Jansen
(2000); de Figueiredo, de Melo, Sasaki and Silva (2022), Table 1. -/
public theorem_wanted satDec_polyManyOneRed_simpleMaxCutPerfect :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec simpleMaxCutPerfectDec

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutPerfect
