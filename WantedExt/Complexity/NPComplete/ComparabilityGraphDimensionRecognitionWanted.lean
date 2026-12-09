/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# RECOGNITION OF COMPARABILITY GRAPHS OF DIMENSION-d POSETS is NP-complete

Source:
M. Yannakakis, "The complexity of the partial order dimension problem", SIAM Journal on
Algebraic and Discrete Methods 3(3) (1982), 351-358, doi:10.1137/0603036;
W. T. Trotter, J. I. Moore and D. P. Sumner, "The dimension of a comparability graph",
Proceedings of the American Mathematical Society 60 (1976), 35-38,
doi:10.1090/S0002-9939-1976-0417001-6 (the dimension of a poset depends only on its
comparability graph);
ISGCI, class "comparability graphs of dimension d posets" (gc_907), problem Recognition.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ComparabilityGraphDimensionRecognitionDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ComparabilityGraphDimensionRecognition

/-!
# RECOGNITION OF COMPARABILITY GRAPHS OF DIMENSION-d POSETS is NP-complete

For a fixed integer `d ≥ 3`: INSTANCE: a graph `G = (V, E)`. QUESTION: is `G` the comparability
graph of a poset of dimension at most `d`?

The comparability graph of a strict partial order `r` on `V` joins two distinct vertices exactly
when they are comparable under `r` (as in `ComparabilityGraphSandwich.IsComparabilityGraph`,
here with the order named so that its dimension can be bounded). The dimension of a poset `P` is
the least number of linear extensions of `P` whose intersection is `P`; it is at most `d` when
some `k ≤ d` linear orderings of `V` have `P` as their intersection (repeating an ordering shows
that "at most `d`" and "exactly `d` orderings, repetitions allowed" agree for `d ≥ 1`). As in
`PartialOrderDimension.PartialOrderDimensionFeasible`, a linear ordering of `V = Fin n` is a
permutation `σ` giving each vertex its position, and `u` precedes `v` in it when `σ u < σ v`.
The ISGCI classes for fixed `d` are nested (dimension `3` inside dimension `4`, "by
definition"), so the class is read as dimension at most `d`.

Yannakakis (1982) proved that deciding whether a poset has dimension at most `d` is NP-complete
for every fixed `d ≥ 3`. Since the dimension of a poset depends only on its comparability graph
(Trotter, Moore and Sumner 1976) and comparability graphs can be recognized in polynomial time,
the same holds for this graph problem; ISGCI records it as NP-complete with Yannakakis's paper as
the reference. For `d ≤ 2` the problem is polynomial (dimension at most `2` posets have the
permutation graphs as comparability graphs), so the theorem assumes `d ≥ 3`.

The graph is given by an edge list on `Fin n`. Isolated vertices do not change the answer for
`d ≥ 2` (an element incomparable to all others can be appended to a realizer: put it last in one
ordering and first in another), so the binary vertex count does not make the problem succinct.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **RECOGNITION OF COMPARABILITY GRAPHS OF POSET DIMENSION AT MOST d belongs to NP for every
fixed d ≥ 3.** A yes-instance has a polynomially bounded certificate checkable in polynomial
time. -/
public theorem_wanted comparabilityGraphDimensionRecognition_mem_NP (d : ℕ) (_hd : 3 ≤ d) :
    comparabilityGraphDimensionRecognitionDec d ∈ Cslib.Complexity.NP

/-- **SAT reduces to RECOGNITION OF COMPARABILITY GRAPHS OF POSET DIMENSION AT MOST d, for every
fixed d ≥ 3.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Yannakakis (1982) (abstract: deciding whether a partial order
has dimension 3 is NP-complete); per ISGCI, class gc_907 (comparability graphs of dimension $d$
posets), Recognition is NP-complete (class references: Yannakakis 1982; Trotter 1992); Trotter,
Moore and Sumner (1976) (the dimension of a poset depends only on its comparability graph). The
comparability-graph form and the cases $d \ge 4$ are derived from these. -/
public theorem_wanted satDec_polyManyOneRed_comparabilityGraphDimensionRecognition (d : ℕ)
    (_hd : 3 ≤ d) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (comparabilityGraphDimensionRecognitionDec d)

end MetaMathlibExt.Complexity.NPComplete.ComparabilityGraphDimensionRecognition
