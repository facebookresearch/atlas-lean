/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.DCJIndelRecombinations
public import WantedExt.Biology.ComputationalBiology.DCJDistanceWanted
import all WantedExt.Biology.ComputationalBiology.DCJDistanceWanted
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# The DCJ-indel distance of singular genomes

**Genomes.** The markers are `Fin N`, and marker `m` has the extremities `2m` (tail) and `2m + 1`
(head) (`marker`), as in `WantedExt.Biology.ComputationalBiology.DCJDistanceWanted`. A genome on
a set `S` of markers is a simple graph on the extremities whose edges are its adjacencies, with
each extremity in at most one adjacency (`IsGenome`) and every adjacency between extremities of
markers of `S` (`IsGenomeOn`); an extremity of a marker of `S` in no adjacency is a telomere
(`IsTelomere`). The adjacencies and the edges joining the two extremities of each marker
(`markerGraph`) form a graph, whose components that contain extremities of markers of `S` are the
genome's chromosomes, linear or circular. Two genomes `A` on `SA` and `B` on `SB`, with
`SA ∪ SB` all the markers, have the common markers `SA ∩ SB`; the markers of `SA \ SB` and of
`SB \ SA` are exclusive. Each marker occurs at most once in each genome, so the genomes are
singular; copies of an exclusive marker are distinct markers here, as the source allows.

**The DCJ-indel model.** An operation is a double cut and join (`IsDCJ`) or an indel: the
deletion of a contiguous segment of exclusive markers of `A` (`IsSegment`, `deleteSegment`) or
the insertion of a contiguous segment of exclusive markers of `B`, the inverse of a deletion
(`IsDCJIndelStep`). A segment may be a whole chromosome. The DCJ-indel distance
`d^id_DCJ(A, B)` is the least number of operations turning `A` into `B` (`DCJIndelWithin`,
`IsDCJIndelDistance`).

**The relational diagram.** `R(A, B)` has a vertex in `A` for each extremity of a marker of `A`
and a vertex in `B` for each extremity of a marker of `B`. Its edges are the adjacencies of `A`
and of `B`, an extremity edge joining the two vertices of each extremity of a common marker, and
an indel edge joining the two extremities of each exclusive marker. Every vertex has degree one
or two, so its components are cycles and paths. Contracting the extremity edges leaves a graph
on the extremities, `A ⊔ B` together with the indel edges (`indelGraph`, `relDiagram`), whose
components correspond one to one to those of `R(A, B)`; there an extremity of a common marker
stands for an extremity edge, and a telomere of `A` or of `B` for an end of a path. A component
is a cycle when it has no end (`IsDiagramCycle`), an `AB`-cycle when it also has at least two
extremity edges (`IsABCycle`), and an `AA`-, `BB`- or `AB`-path by the genomes of its two ends
(`IsAAPath`, `IsBBPath`, `IsABPath`).

**Runs and indel-potential.** A run of a component is a maximal subpath whose first and last
edges are indel edges and whose indel edges all belong to the same genome. Two indel edges of a
component are consecutive when a subpath without indel edges joins them, that is, when an
extremity of one and an extremity of the other lie in one component of `A ⊔ B`. The indel edges
of a run are those of a maximal chain of consecutive indel edges of one genome, so the runs of a
component are the components of the graph of consecutive indel edges of one genome
(`runGraph`) that its exclusive markers form; on a cycle whose indel edges all belong to one
genome they form one run. `numRuns K` is the number `Λ(K)` of runs of `K`, and
`indelPotential K = λ(K)` is `0` if `Λ(K) = 0` and `⌈(Λ(K) + 1) / 2⌉` otherwise.

**Deducting recombinations.** A path's type in Table 3 of the source is read from its ends, the
parity of its number of runs, and the genome of its run at an end (`RunAtEndIn`,
`HasPathType`); `pathTypeCount` counts the paths of each type, and `deduction` of these counts is
the `δ = 2P + 3Q + 2T + S + 2M + N` of the source's Theorem 1
(`Domains.Biology.ComputationalBiology.DCJIndelRecombinations`).

**Theorem** (`dcj_indel_distance`). Let `c` be the number of `AB`-cycles and `i` the number of
`AB`-paths of `R(A, B)`. Then
1. `d^id_DCJ(A, B) ≤ |SA ∩ SB| - c - i/2 + Σ_C λ(C)` (Lemma 1 of the source);
2. if both genomes are circular, `d^id_DCJ(A, B) = |SA ∩ SB| - c + Σ_C λ(C)`;
3. if both genomes are linear, `d^id_DCJ(A, B) = |SA ∩ SB| - c - i/2 + Σ_C λ(C) - δ`
   (Theorem 1 of the source);
4. without exclusive markers every `λ(C)` is `0`, `c` and `i` are the numbers of cycles and odd
   paths of the adjacency graph (`numCycles`, `numOddPaths`), `d^id_DCJ(A, B)` is the DCJ
   distance `d_DCJ(A, B)` (`DCJWithin`), the one that the DCJ distance formula of Bergeron,
   Mixtacki and Stoye (`dcj_distance`) provides, and `d^id_DCJ(A, B) = |SA ∩ SB| - c - i/2`
   (Section 5.1 of the source);

and every cycle has `0`, `1` or an even number of runs, so `λ(C) = Λ(C)` if `Λ(C) ≤ 1` and
`λ(C) = Λ(C)/2 + 1` otherwise (Section 6 of the source).

The formulas are stated cleared of the denominator `2`. The theorem refers to the wanted DCJ
distance formula (`❰dcj_distance❱`, through `import all`), so it takes that formula as a
hypothesis.

Source: L. Bohnenkämper, M. D. V. Braga, D. Doerr and J. Stoye, "Computing the rearrangement
distance of natural genomes", Journal of Computational Biology 28 (2021), Sections 2 and 3
(relational diagram, runs, indel-potential, Lemma 1, the formula for circular genomes,
Tables 1 to 3 and Theorem 1, after M. D. V. Braga, E. Willing and J. Stoye 2011), Section 5.1
(the formula without exclusive markers) and Section 6 (indel-potential of cycles),
doi:10.1089/cmb.2020.0434.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.DCJIndelDistanceWanted

open MetaMathlibExt.Complexity.NPComplete.DCJMedian
open WantedExt.Biology.ComputationalBiology.DCJDistanceWanted
open Domains.Biology.ComputationalBiology.DCJIndelRecombinations

variable {N : ℕ}

/-! ## Genomes and the DCJ-indel model -/

/-- The marker of an extremity: marker `m` has the extremities `2m` (tail) and `2m + 1`
(head). -/
def marker (v : Fin (2 * N)) : Fin N :=
  ⟨v.val / 2, by omega⟩

/-- `G` is a genome on the markers `S`: each extremity lies in at most one adjacency
(`IsGenome`), and every adjacency joins extremities of markers of `S`. -/
def IsGenomeOn (S : Finset (Fin N)) (G : SimpleGraph (Fin (2 * N))) : Prop :=
  IsGenome G ∧ ∀ u v, G.Adj u v → marker u ∈ S

/-- The graph joining the two extremities of each marker. Together with the adjacencies of a
genome on the markers `S`, its components that contain extremities of markers of `S` are the
genome's chromosomes. -/
def markerGraph (N : ℕ) : SimpleGraph (Fin (2 * N)) where
  Adj u v := u ≠ v ∧ marker u = marker v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `v` is a telomere of the genome `G` on the markers `S`: an extremity of a marker of `S` that
lies in no adjacency, an end of a linear chromosome. -/
def IsTelomere (S : Finset (Fin N)) (G : SimpleGraph (Fin (2 * N))) (v : Fin (2 * N)) : Prop :=
  marker v ∈ S ∧ ∀ w, ¬ G.Adj v w

/-- Every chromosome of the genome `G` on the markers `S` is circular: it has no telomere. -/
def IsCircularGenome (S : Finset (Fin N)) (G : SimpleGraph (Fin (2 * N))) : Prop :=
  ∀ v, ¬ IsTelomere S G v

/-- Every chromosome of the genome `G` on the markers `S` is linear: through adjacencies and
markers, each extremity of a marker of `S` reaches a telomere. -/
def IsLinearGenome (S : Finset (Fin N)) (G : SimpleGraph (Fin (2 * N))) : Prop :=
  ∀ v, marker v ∈ S → ∃ t, (G ⊔ markerGraph N).Reachable v t ∧ IsTelomere S G t

/-- The markers of `D` form a contiguous segment of a chromosome of the genome `G`, possibly the
whole chromosome: their extremities induce a connected subgraph of `G ⊔ markerGraph N`. -/
def IsSegment (D : Finset (Fin N)) (G : SimpleGraph (Fin (2 * N))) : Prop :=
  ((G ⊔ markerGraph N).induce {v | marker v ∈ D}).Connected

/-- The genome left by cutting the segment `D` out of the genome `G`: the adjacencies at the
extremities of the markers of `D` are removed, and two distinct extremities outside `D` that
were each adjacent to an extremity of `D` are joined. A contiguous segment has at most two such
neighbours, which are joined when there are two. -/
def deleteSegment (D : Finset (Fin N)) (G : SimpleGraph (Fin (2 * N))) :
    SimpleGraph (Fin (2 * N)) where
  Adj x y := x ≠ y ∧ marker x ∉ D ∧ marker y ∉ D ∧
    (G.Adj x y ∨ (∃ u, marker u ∈ D ∧ G.Adj x u) ∧ ∃ u, marker u ∈ D ∧ G.Adj y u)
  symm := ⟨fun _ _ h =>
    ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.imp (fun h => h.symm) (fun h => ⟨h.2, h.1⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- One operation of the DCJ-indel model turns the genome `s.2` on the markers `s.1` into the
genome `s'.2` on the markers `s'.1`, when `UA` and `UB` are the markers that only the first and
only the second of the two genomes being compared have: a double cut and join (`IsDCJ`); the
deletion of a contiguous segment of markers of `UA` (`deleteSegment`); or the insertion of a
contiguous segment of markers of `UB`, whose deletion from `s'.2` gives back `s.2`. The result
is a genome on `s'.1`. -/
def IsDCJIndelStep (UA UB : Finset (Fin N))
    (s s' : Finset (Fin N) × SimpleGraph (Fin (2 * N))) : Prop :=
  IsGenomeOn s'.1 s'.2 ∧
    ((s'.1 = s.1 ∧ IsDCJ s.2 s'.2) ∨
      (∃ D : Finset (Fin N), D.Nonempty ∧ D ⊆ s.1 ∩ UA ∧ IsSegment D s.2 ∧
        s'.1 = s.1 \ D ∧ s'.2 = deleteSegment D s.2) ∨
      (∃ D : Finset (Fin N), D.Nonempty ∧ D ⊆ UB ∧ Disjoint D s.1 ∧ IsSegment D s'.2 ∧
        s'.1 = s.1 ∪ D ∧ s.2 = deleteSegment D s'.2))

/-- At most `k` operations of the DCJ-indel model (`IsDCJIndelStep`), deleting only markers of
`SA \ SB` and inserting only markers of `SB \ SA`, turn the genome `A` on the markers `SA` into
the genome `B` on the markers `SB`: a sequence of at most `k + 1` genomes from `A` to `B`, each
obtained from the previous one by one operation (Bohnenkämper, Braga, Doerr and Stoye 2021,
Section 2.1). -/
def DCJIndelWithin (SA SB : Finset (Fin N)) (A B : SimpleGraph (Fin (2 * N))) (k : ℕ) : Prop :=
  ∃ l : List (Finset (Fin N) × SimpleGraph (Fin (2 * N))), l.length ≤ k + 1 ∧
    l.head? = some (SA, A) ∧ l.getLast? = some (SB, B) ∧
      l.IsChain (IsDCJIndelStep (SA \ SB) (SB \ SA))

/-- `d` is the DCJ-indel distance `d^id_DCJ(A, B)` of the genome `A` on the markers `SA` and the
genome `B` on the markers `SB`: at most `d` operations of the DCJ-indel model turn `A` into `B`,
and no fewer do. -/
def IsDCJIndelDistance (SA SB : Finset (Fin N)) (A B : SimpleGraph (Fin (2 * N))) (d : ℕ) :
    Prop :=
  DCJIndelWithin SA SB A B d ∧ ∀ k, DCJIndelWithin SA SB A B k → d ≤ k

/-! ## The relational diagram -/

/-- The indel edges of the relational diagram: the two extremities of each exclusive marker, a
marker of exactly one of `SA` and `SB`, are joined. -/
def indelGraph (SA SB : Finset (Fin N)) : SimpleGraph (Fin (2 * N)) where
  Adj u v := u ≠ v ∧ marker u = marker v ∧ (marker u ∈ SA \ SB ∨ marker u ∈ SB \ SA)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.1.symm, h.2.1 ▸ h.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The relational diagram `R(A, B)` of the genome `A` on the markers `SA` and the genome `B` on
the markers `SB`, with its extremity edges contracted: the graph on the extremities made of the
adjacencies of `A`, those of `B`, and the indel edges (`indelGraph`). Its components correspond
one to one to those of `R(A, B)` (Bohnenkämper, Braga, Doerr and Stoye 2021, Section 3.1). -/
def relDiagram (SA SB : Finset (Fin N)) (A B : SimpleGraph (Fin (2 * N))) :
    SimpleGraph (Fin (2 * N)) :=
  A ⊔ B ⊔ indelGraph SA SB

variable {SA SB : Finset (Fin N)} {A B : SimpleGraph (Fin (2 * N))}

/-- The number of ends in the genome `A` of the component `K` of the relational diagram: its
extremities that are telomeres of `A`. -/
noncomputable def numEndsA (K : (relDiagram SA SB A B).ConnectedComponent) : ℕ :=
  Nat.card {v // v ∈ K.supp ∧ IsTelomere SA A v}

/-- The number of ends in the genome `B` of the component `K` of the relational diagram: its
extremities that are telomeres of `B`. -/
noncomputable def numEndsB (K : (relDiagram SA SB A B).ConnectedComponent) : ℕ :=
  Nat.card {v // v ∈ K.supp ∧ IsTelomere SB B v}

/-- The component `K` of the relational diagram is a cycle: none of its extremities is a
telomere of `A` or of `B`. -/
def IsDiagramCycle (K : (relDiagram SA SB A B).ConnectedComponent) : Prop :=
  ∀ v ∈ K.supp, ¬ IsTelomere SA A v ∧ ¬ IsTelomere SB B v

/-- The component `K` is an `AB`-cycle: a cycle with at least two extremity edges, that is, with
at least two extremities of common markers. A circular singleton, a cycle of indel and adjacency
edges of one genome, is not one. -/
def IsABCycle (K : (relDiagram SA SB A B).ConnectedComponent) : Prop :=
  IsDiagramCycle K ∧ 2 ≤ Nat.card {v // v ∈ K.supp ∧ marker v ∈ SA ∩ SB}

/-- The component `K` is an `AB`-path: a path with one end in `A` and one end in `B`. -/
def IsABPath (K : (relDiagram SA SB A B).ConnectedComponent) : Prop :=
  numEndsA K = 1 ∧ numEndsB K = 1

/-- The component `K` is an `AA`-path: a path with both ends in `A`. -/
def IsAAPath (K : (relDiagram SA SB A B).ConnectedComponent) : Prop :=
  numEndsA K = 2

/-- The component `K` is a `BB`-path: a path with both ends in `B`. -/
def IsBBPath (K : (relDiagram SA SB A B).ConnectedComponent) : Prop :=
  numEndsB K = 2

variable (SA SB A B) in
/-- The number `c` of `AB`-cycles of the relational diagram. -/
noncomputable def numABCycles : ℕ :=
  Nat.card {K : (relDiagram SA SB A B).ConnectedComponent // IsABCycle K}

variable (SA SB A B) in
/-- The number `i` of `AB`-paths of the relational diagram. -/
noncomputable def numABPaths : ℕ :=
  Nat.card {K : (relDiagram SA SB A B).ConnectedComponent // IsABPath K}

/-! ## Runs and indel-potential -/

variable (SA SB A B) in
/-- Consecutive indel edges of one genome: distinct markers, both of `SA \ SB` or both of
`SB \ SA`, such that an extremity of one and an extremity of the other are joined by adjacencies
and contracted extremity edges alone, that is, in `A ⊔ B`. -/
def runGraph : SimpleGraph (Fin N) where
  Adj m m' := m ≠ m' ∧ (m ∈ SA \ SB ∧ m' ∈ SA \ SB ∨ m ∈ SB \ SA ∧ m' ∈ SB \ SA) ∧
    ∃ u u', marker u = m ∧ marker u' = m' ∧ (A ⊔ B).Reachable u u'
  symm := ⟨fun _ _ h =>
    ⟨h.1.symm, h.2.1.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩),
      let ⟨u, u', hu, hu', hr⟩ := h.2.2; ⟨u', u, hu', hu, hr.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The number `Λ(K)` of runs of the component `K` of the relational diagram: the number of
components of `runGraph` that contain an exclusive marker with an extremity in `K` (Bohnenkämper,
Braga, Doerr and Stoye 2021, Section 3.2). -/
noncomputable def numRuns (K : (relDiagram SA SB A B).ConnectedComponent) : ℕ :=
  Nat.card {R : (runGraph SA SB A B).ConnectedComponent //
    ∃ v ∈ K.supp, (marker v ∈ SA \ SB ∨ marker v ∈ SB \ SA) ∧
      (runGraph SA SB A B).connectedComponentMk (marker v) = R}

/-- The indel-potential `λ(K)` of the component `K` of the relational diagram: `0` if `K` has no
run, and `⌈(Λ(K) + 1) / 2⌉` otherwise (Bohnenkämper, Braga, Doerr and Stoye 2021,
Section 3.2). -/
noncomputable def indelPotential (K : (relDiagram SA SB A B).ConnectedComponent) : ℕ :=
  indelPotentialOfRuns (numRuns K)

variable (SA SB A B) in
/-- The sum `Σ_C λ(C)` of the indel-potentials of the components of the relational diagram. -/
noncomputable def totalIndelPotential : ℕ :=
  ∑ᶠ K : (relDiagram SA SB A B).ConnectedComponent, indelPotential K

/-! ## Types of paths -/

/-- The run at the end `t` of a path of the relational diagram is in the genome whose exclusive
markers are `U`: the component of `t` in `A ⊔ B`, the indel-free subpath from `t`, holds an
extremity of a marker of `U`. -/
def RunAtEndIn (U : Finset (Fin N)) (A B : SimpleGraph (Fin (2 * N))) (t : Fin (2 * N)) :
    Prop :=
  ∃ x, (A ⊔ B).Reachable t x ∧ marker x ∈ U

/-- The component `K` of the relational diagram is a path of type `τ` of Table 3 (`PathType`),
judged by the genomes of its ends, the parity of its number of runs, and the genome of its run
at an end: for an odd number of runs the first and last runs are in the same genome, and an
`AB`-path is read from its end in `A` (Bohnenkämper, Braga, Doerr and Stoye 2021,
Section 3.4.1). -/
def HasPathType (K : (relDiagram SA SB A B).ConnectedComponent) : PathType → Prop
  | .aaAB => IsAAPath K ∧ Even (numRuns K) ∧ numRuns K ≠ 0
  | .aaA => IsAAPath K ∧ Odd (numRuns K) ∧
      ∃ t ∈ K.supp, IsTelomere SA A t ∧ RunAtEndIn (SA \ SB) A B t
  | .aaB => IsAAPath K ∧ Odd (numRuns K) ∧
      ∃ t ∈ K.supp, IsTelomere SA A t ∧ RunAtEndIn (SB \ SA) A B t
  | .bbAB => IsBBPath K ∧ Even (numRuns K) ∧ numRuns K ≠ 0
  | .bbA => IsBBPath K ∧ Odd (numRuns K) ∧
      ∃ t ∈ K.supp, IsTelomere SB B t ∧ RunAtEndIn (SA \ SB) A B t
  | .bbB => IsBBPath K ∧ Odd (numRuns K) ∧
      ∃ t ∈ K.supp, IsTelomere SB B t ∧ RunAtEndIn (SB \ SA) A B t
  | .abAB => IsABPath K ∧ Even (numRuns K) ∧ numRuns K ≠ 0 ∧
      ∃ t ∈ K.supp, IsTelomere SA A t ∧ RunAtEndIn (SA \ SB) A B t
  | .abBA => IsABPath K ∧ Even (numRuns K) ∧ numRuns K ≠ 0 ∧
      ∃ t ∈ K.supp, IsTelomere SA A t ∧ RunAtEndIn (SB \ SA) A B t

variable (SA SB A B) in
/-- The number of paths of the relational diagram of each type of Table 3 (`HasPathType`). -/
noncomputable def pathTypeCount (τ : PathType) : ℕ :=
  Nat.card {K : (relDiagram SA SB A B).ConnectedComponent // HasPathType K τ}

/-! ## The distance -/

/-- **The DCJ-indel distance of singular genomes** (Bohnenkämper, Braga, Doerr and Stoye 2021,
Section 3, after Braga, Willing and Stoye 2011). Let `A` be a genome on the markers `SA` and `B`
a genome on the markers `SB`, with `SA ∪ SB` all the markers `Fin N`; let `c` be the number of
`AB`-cycles and `i` the number of `AB`-paths of the relational diagram `R(A, B)`, and `λ(C)` the
indel-potential of its component `C`. Then the DCJ-indel distance `d = d^id_DCJ(A, B)`, the
least number of double cuts and joins and of insertions and deletions of contiguous segments of
exclusive markers turning `A` into `B`, exists and:
1. `2d ≤ 2|SA ∩ SB| - 2c - i + 2 Σ_C λ(C)` (Lemma 1);
2. if both genomes are circular, `d = |SA ∩ SB| - c + Σ_C λ(C)`;
3. if both genomes are linear, `2d = 2|SA ∩ SB| - 2c - i + 2 Σ_C λ(C) - 2δ`, where
   `δ = 2P + 3Q + 2T + S + 2M + N` counts the groups of chained deducting recombinations of
   Table 3 applied greedily, in the table's order, to the paths of `R(A, B)` (Theorem 1);
4. if `SA = SB`, so that there are no exclusive markers, `λ(C) = 0` for every component, `c` and
   `i` are the numbers of cycles and odd paths of the adjacency graph `A ⊔ B`, `d` is also the DCJ
   distance, the least number of DCJs turning `A` into `B` (`DCJWithin`), the one that the DCJ
   distance formula `DCJDistanceWanted.dcj_distance` provides, and `2d = 2|SA ∩ SB| - 2c - i`
   (Section 5.1);

and every cycle `C` has `Λ(C) ≤ 1` runs or an even number of runs, so that `λ(C) = Λ(C)` if
`Λ(C) ≤ 1` and `λ(C) = Λ(C) / 2 + 1` otherwise (Section 6). The statement takes the DCJ distance
formula as a hypothesis, through its reference to `dcj_distance`.

Source: L. Bohnenkämper, M. D. V. Braga, D. Doerr and J. Stoye, Journal of Computational Biology
28 (2021), Lemma 1, Section 3.3, Theorem 1, Section 5.1 and Section 6. -/
theorem_wanted dcj_indel_distance (SA SB : Finset (Fin N)) (A B : SimpleGraph (Fin (2 * N)))
    (hA : IsGenomeOn SA A) (hB : IsGenomeOn SB B) (hS : SA ∪ SB = Finset.univ) :
    ∃ d : ℕ, IsDCJIndelDistance SA SB A B d ∧
      2 * (d : ℤ) ≤ 2 * (SA ∩ SB).card - 2 * numABCycles SA SB A B - numABPaths SA SB A B +
        2 * totalIndelPotential SA SB A B ∧
      (IsCircularGenome SA A → IsCircularGenome SB B →
        (d : ℤ) = (SA ∩ SB).card - numABCycles SA SB A B + totalIndelPotential SA SB A B) ∧
      (IsLinearGenome SA A → IsLinearGenome SB B →
        2 * (d : ℤ) = 2 * (SA ∩ SB).card - 2 * numABCycles SA SB A B - numABPaths SA SB A B +
          2 * totalIndelPotential SA SB A B - 2 * deduction (pathTypeCount SA SB A B)) ∧
      (SA = SB →
        (∀ K : (relDiagram SA SB A B).ConnectedComponent, indelPotential K = 0) ∧
          numABCycles SA SB A B = numCycles A B ∧ numABPaths SA SB A B = numOddPaths A B ∧
          (DCJWithin A B d ∧ ∀ k, DCJWithin A B k → d ≤ k) ∧
          d = Classical.choose (❰dcj_distance❱ A B hA.1 hB.1) ∧
          2 * (d : ℤ) = 2 * (SA ∩ SB).card - 2 * numABCycles SA SB A B - numABPaths SA SB A B) ∧
      ∀ K : (relDiagram SA SB A B).ConnectedComponent, IsDiagramCycle K →
        (numRuns K ≤ 1 ∨ Even (numRuns K)) ∧
          indelPotential K = if numRuns K ≤ 1 then numRuns K else numRuns K / 2 + 1

end WantedExt.Biology.ComputationalBiology.DCJIndelDistanceWanted
