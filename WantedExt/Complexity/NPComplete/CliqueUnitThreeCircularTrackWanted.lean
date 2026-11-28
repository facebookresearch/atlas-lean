/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CLIQUE on unit 3-circular track graphs is NP-complete

Source:
ISGCI (Information System on Graph Classes and their Inclusions), class "unit 3-circular track"
(gc_1089, https://www.graphclasses.org/classes/gc_1089.html), problem Clique: NP-complete, citing
M. C. Francis, D. Gonçalves and P. Ochem, "The maximum clique problem in multiple interval
graphs", Algorithmica 71(4) (2015), 812-836, doi:10.1007/s00453-013-9828-6 (Section 1: t-circular
track graphs and their unit subclass; Theorem 10: "MAXIMUM CLIQUE is NP-complete for unit
2-interval and unit 3-track graphs"; conference version in WG 2012, Lecture Notes in Computer
Science 7551, 57-68; arXiv:1201.0043);
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT19] CLIQUE.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Topology.Instances.AddCircle.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import WantedExt.Complexity.NPComplete.CliqueUnitThreeTrackWanted

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CliqueUnitThreeCircularTrack

open MetaMathlibExt.Complexity.NPComplete.CliqueUnitThreeTrack
  (CliqueUnitThreeTrackInstance Graph CliqueUnitThreeTrackFeasible)

/-!
# CLIQUE on unit 3-circular track graphs is NP-complete

INSTANCE: a unit 3-circular track graph `G = (V, E)` and a positive integer `K ≤ |V|`.
QUESTION: does `G` contain a clique of size `K` or more, i.e. a subset `V' ⊆ V` with
`|V'| ≥ K` such that every two vertices of `V'` are joined by an edge of `E`?

This is CLIQUE ([GT19]) restricted to the ISGCI class "unit 3-circular track" (gc_1089): "A graph
is a unit 3-circular track graph iff it is a 3-circular track graph with an intersection model
whose objects are 3 unit length arcs". Francis, Gonçalves and Ochem (Section 1): a graph is a
`t`-circular track graph when it "has an intersection representation using `t` circles and exactly
one arc on each circle corresponding to each vertex", and the unit subclass has "all the intervals
or arcs" of the same length. Here circle `j : Fin 3` is `AddCircle (c j)` (the reals modulo
`c j > 0`), each vertex `v` gets on it the closed arc of length `1` starting at the point `l v j`
(the image of the real interval `[l v j, l v j + 1]`; when `c j ≤ 1` this arc is the whole circle,
as for any arc at least as long as its circle), and two distinct vertices are adjacent exactly when
their arcs on some circle meet (`IsUnitCircularTrackGraph 3`). Fixing the arc length to `1` loses
nothing, as each circle can be rescaled. The instance (vertex count, edge list, `K`), the graph
(`Cslib.Complexity.Karp.edgeGraph`) and the question (a `Finset` of at least `K` vertices whose
coercion is Mathlib's `SimpleGraph.IsClique`) are those of
`WantedExt.Complexity.NPComplete.CliqueUnitThreeTrackWanted`, reused unchanged.

ISGCI lists Clique on this class as NP-complete, citing Francis, Gonçalves and Ochem, whose
Theorem 10 proves it for unit 3-track graphs. Every unit 3-track graph is a unit 3-circular track
graph: wrapping each track's line into a circle longer than the span of its intervals plus `1`
keeps exactly the meeting pairs, so the hardness carries over.

Membership in NP: a graph is a unit 3-circular track graph exactly when its edge set is the union
of the edge sets of 3 unit circular-arc graphs on its vertex set (one per circle), and unit
circular-arc graphs are recognized in linear time (Lin and Szwarcfiter, "Unit circular-arc graph
representations and feasible circulations", SIAM J. Discrete Math. 22 (2008), 409-423,
doi:10.1137/060650805), so the 3 circle graphs are a certificate. As `n` is written in binary,
isolated vertices are handled first: for `K = 1` the answer is yes, for `K ≥ 2` a clique of size
`K` lies among the at most `2|E|` non-isolated vertices, and if there is an isolated vertex its
arcs leave a point of every circle outside all other arcs, so the graph is in the class exactly
when each of the 3 circle graphs of the non-isolated vertices is a unit interval graph (cut each
circle at that point; conversely, unit intervals fit on a long circle with room for any number of
isolated vertices), which is checked in linear time.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- `H` is a unit `d`-circular track graph: for each track `j : Fin d` there is a circle
`AddCircle (c j)` with `c j > 0`, each vertex `v` is assigned on it the closed unit arc from the
point `l v j` to `l v j + 1` (the image of `[l v j, l v j + 1]`), and two distinct vertices are
adjacent in `H` exactly when their arcs on some track meet. -/
def IsUnitCircularTrackGraph (d : ℕ) {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  ∃ (c : Fin d → ℝ) (l : Fin n → Fin d → ℝ), (∀ j, 0 < c j) ∧
    ∀ u v, u ≠ v → (H.Adj u v ↔ ∃ j,
      (((↑) : ℝ → AddCircle (c j)) '' Set.Icc (l u j) (l u j + 1) ∩
        ((↑) : ℝ → AddCircle (c j)) '' Set.Icc (l v j) (l v j + 1)).Nonempty)

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range), the graph is a unit
3-circular track graph, and `0 < K ≤ n`. -/
def WellFormed (i : CliqueUnitThreeTrackInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    IsUnitCircularTrackGraph 3 (Graph i) ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1

open Classical in
/-- CLIQUE on unit 3-circular track graphs as a decision problem over bitstrings. -/
noncomputable def cliqueUnitThreeCircularTrackDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := CliqueUnitThreeTrackInstance) x with
  | some i => decide (WellFormed i ∧ CliqueUnitThreeTrackFeasible i)
  | none => false

/-- **CLIQUE on unit 3-circular track graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem_wanted cliqueUnitThreeCircularTrack_mem_NP :
    cliqueUnitThreeCircularTrackDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to CLIQUE on unit 3-circular track graphs.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: ISGCI, class gc_1089; Francis, Gonçalves and Ochem (2015),
Theorem 10; Garey and Johnson (1979), [GT19]. -/
public theorem_wanted satDec_polyManyOneRed_cliqueUnitThreeCircularTrack :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec cliqueUnitThreeCircularTrackDec

end MetaMathlibExt.Complexity.NPComplete.CliqueUnitThreeCircularTrack
