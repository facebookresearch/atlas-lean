/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# k-DIR GRAPH RECOGNITION is NP-complete for every fixed k ≥ 2

Source:
J. Kratochvíl and J. Matoušek, "NP-hardness results for intersection graphs",
Commentationes Mathematicae Universitatis Carolinae 30 (1989), no. 4, 761-773,
http://dml.cz/dmlcz/106799 (Theorem 1 and Proposition 5);
J. Kratochvíl, "A special planar satisfiability problem and a consequence of its
NP-completeness", Discrete Applied Mathematics 52 (1994), 233-252,
doi:10.1016/0166-218X(94)90143-0 (the case `k = 2`);
J. Kratochvíl and J. Matoušek, "Intersection graphs of segments", Journal of Combinatorial
Theory, Series B 62 (1994), 289-315, doi:10.1006/jctb.1994.1071 (membership in NP);
ISGCI (https://www.graphclasses.org/classes/gc_935.html), problem "Recognition" on 3-DIR
graphs: NP-complete.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.KDirGraphRecognitionDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KDirGraphRecognition

/-!
# k-DIR GRAPH RECOGNITION is NP-complete for every fixed k ≥ 2

Fix an integer `k ≥ 2`.
INSTANCE: a finite simple undirected graph `G = (V, E)`.
QUESTION: is `G` a `k`-DIR graph, that is, the intersection graph of straight line segments in
the plane whose slopes lie among at most `k` real numbers?

Kratochvíl and Matoušek (1989), Section 2: "k-DIR(d₁, …, d_k) = IG({all segments with slopes
among d₁, …, d_k}), d₁, …, d_k real numbers, k-DIR = ⋃ {k-DIR(d₁, …, d_k); d₁, …, d_k real
numbers}", where `IG(C)` is the class of graphs `G = (V, E)` with `V ⊆ C` and `uv ∈ E` iff
`u ∩ v ≠ ∅`. Their Theorem 1 states that RECOG(k-DIR) is NP-complete for every `k ≥ 2`
(Proposition 5; the case `k = 2` is proved in detail in Kratochvíl (1994)), and their remark
after it attributes membership in NP, for every fixed `k`, to Kratochvíl and Matoušek (1994).
Segments of the same slope may overlap; forbidding that gives the different class PURE-k-DIR.

`IsKDirGraph k H` chooses slopes `s : Fin k → ℝ` (not necessarily distinct, so at most `k`
directions), and for each vertex `v` a slope index `c v` and the closed segment
`SimpleGraph.Segment (a v) (b v)` from `a v` to `b v` with `(a v).1 < (b v).1` and
`(b v).2 - (a v).2 = s (c v) * ((b v).1 - (a v).1)`: a non-degenerate segment of slope
`s (c v)`. Two distinct vertices are adjacent exactly when their segments share a point. Two
vertices may get the same segment; such a pair can always be split by lengthening one of
the two segments slightly along its line, so this is the same graph class as with `V ⊆ C`.
The graph is given by an edge list on `Fin n` as in the other graph statements of this
directory (`Cslib.Complexity.Karp.edgeGraph`).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **k-DIR GRAPH RECOGNITION belongs to NP for every fixed `k ≥ 2`.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted kDirGraphRecognition_mem_NP (k : ℕ) (hk : 2 ≤ k) :
    kDirGraphRecognitionDec k ∈ Cslib.Complexity.NP

/-- **SAT reduces to k-DIR GRAPH RECOGNITION for every fixed `k ≥ 2`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Kratochvíl and Matoušek (1989), Theorem 1; Kratochvíl
(1994) for `k = 2`; membership in NP: Kratochvíl and Matoušek (1994). -/
public theorem_wanted satDec_polyManyOneRed_kDirGraphRecognition (k : ℕ) (hk : 2 ≤ k) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (kDirGraphRecognitionDec k)

end MetaMathlibExt.Complexity.NPComplete.KDirGraphRecognition
