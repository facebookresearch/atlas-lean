/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# DEFECTIVE SUPERCONCENTRATOR is NP-complete

Source:
D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6(1)
(1985), 145-159, doi:10.1016/0196-6774(85)90025-2, problem DEFECTIVE SUPERCONCENTRATOR;
M. Blum, R. M. Karp, O. Vornberger, C. H. Papadimitriou and M. Yannakakis, "The complexity of
testing whether a graph is a superconcentrator", Information Processing Letters 13(4-5) (1981),
164-167, doi:10.1016/0020-0190(81)90050-8.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DefectiveSuperconcentratorDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DefectiveSuperconcentrator

/-!
# DEFECTIVE SUPERCONCENTRATOR is NP-complete

INSTANCE: an acyclic directed graph `G = (V, A)` and disjoint sets `I, O ⊆ V` of "input" and
"output" vertices with `|I| = |O|`. QUESTION: is it the case that `G` is not a
superconcentrator? (It would be one if, for all sets `S ⊆ I` and `T ⊆ O` with `|S| = |T|`,
there exist `|S|` vertex-disjoint paths between `S` and `T`.)

The vertices are `0, …, n - 1`, the arcs a list of ordered pairs without repetitions or loops,
and `I` and `O` lists without repetitions. Acyclic means that no vertex reaches itself by a
nonempty directed path (`Relation.TransGen` of the arc relation). A path between `S` and `T` is a
directed path, from inputs towards outputs, that starts at a vertex of `S` and ends at a vertex
of `T`, in the sense of `DirectedTwoDisjointConnectingPaths.IsDirectedPath` (pairwise distinct
vertices, an arc from each vertex to the next); paths are vertex-disjoint when their vertex lists
are disjoint. Johnson's column notes that membership in NP follows from the max-flow min-cut
theorem (a defective pair `S, T` together with a vertex cut of size below `|S|` is a
certificate).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **DEFECTIVE SUPERCONCENTRATOR belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted defectiveSuperconcentrator_mem_NP :
    defectiveSuperconcentratorDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to DEFECTIVE SUPERCONCENTRATOR.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Johnson (1985), NP-completeness column; Blum, Karp,
Vornberger, Papadimitriou and Yannakakis (1981). -/
public theorem_wanted satDec_polyManyOneRed_defectiveSuperconcentrator :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec defectiveSuperconcentratorDec

end MetaMathlibExt.Complexity.NPComplete.DefectiveSuperconcentrator
