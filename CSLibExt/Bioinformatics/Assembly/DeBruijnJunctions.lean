/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.CompactedDeBruijn
public import CSLibExt.Algorithms.Lean.DataStructures.BloomFilterFalsePositive
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Independence.Basic
import Mathlib.Data.List.Infix

/-!
# Junction positions determine the compacted de Bruijn graph

Minkin, Pham and Medvedev (TwoPaCo) build the compacted de Bruijn graph of complete genomes from
the positions of its junctions. For a finite set `S` of strings and `k : ℕ`, the de Bruijn graph
`G(S, k)` (`vertices`, `edges`) is the simple graph on the `k`-mers of the strings of `S` with an
edge `u → v` whenever some `(k + 1)`-mer of a string of `S` has prefix `u` and suffix `v`: the
union of the graphs of the single strings. A vertex is a junction (`IsJunction`) when it has more
than one incoming or more than one outgoing edge (a bifurcation) or is the first or the last
`k`-mer of a string of `S` (a sentinel), and `J(S, k)` (`junctionPositions`) is the set of
positions `(s, i)` whose `k`-mer is a junction. A non-branching path is a path with at least one
edge whose inner vertices are not junctions; the compacted graph replaces every maximal one
(`IsMaximalNonBranchingPath`) by a single edge (`compactedVertices`, `compactedEdges`).

## Main results

`junctionPositions_determine_compacted`, for `1 ≤ k` and a finite set `S` of strings over a finite
alphabet:

* Observation 1: the `k`-mer walk `kmers k` is a bijection from the junction-flanked substrings
  of the strings of `S` (`IsJunctionFlanked`) onto the maximal non-branching paths;
* the compacted graph is the graph that the junction positions imply (`positionVertices`,
  `positionEdges`): its vertices are the `k`-mers at `J(S, k)`, and its edges are the `k`-mer walks
  of the substrings between consecutive junction positions of a string;
* the two passes of the algorithm (`filterJunctions`): with answers that have no false negatives,
  as a Bloom filter's, the first pass keeps every junction position, and the second pass, with
  exact answers, keeps exactly the junction positions;
* for a four-letter alphabet, every vertex that is no junction has one incoming and one outgoing
  edge and three letters on each side whose `(k + 1)`-mer does not occur; under the source's model
  of independent queries, each query for a `(k + 1)`-mer that does not occur answered positively
  with probability `q = expApprox b E h`, the exponential approximation of the false-positive rate
  of a Bloom filter with `b` bits, `h` hash functions and the `E` edges stored, the expected number
  of false-positive junctions after the first pass is `L (1 - (1 - q) ^ 6)`, where `L` is the
  number of vertices that are not junctions.

## Notes

* Paths have at least one edge, and junction-flanked substrings at least `k + 1` letters: a
  single junction `k`-mer starts and ends with a junction, but its trivial path is maximal only at
  an isolated vertex. A maximal non-branching path may be a cycle through a junction, and a
  substring that occurs several times gives one path. The bijection needs `1 ≤ k`: for `k = 0`
  every `0`-mer is the empty word, and the substrings `A` and `C` of `AC` have the same walk.
* `G(S, k)` is edge-centric: its edges are the `(k + 1)`-mers that occur in `S`. The node-centric
  graph of a set of `k`-mers in `CSLibExt.Bioinformatics.Assembly.CompactedDeBruijn` has an edge
  for every `(k - 1)`-overlap: it contains `G(S, k)` on the same vertices
  (`deBruijnAdj_of_mem_edges`), not conversely, and its non-branching paths are made of forced
  steps, so its unitigs are a different notion.
* Filter-Junctions keeps a sentinel marked, as Algorithm 1 tests only positions whose `k`-mer is no
  sentinel. Its answers are given per vertex and query, `ans v x`; a Bloom filter `F` gives
  `F (queryWord v x)`. The second pass's table holds the `(k + 1)`-mers at the marked positions;
  as the first pass marks all positions of a `k`-mer or none, these include every `(k + 1)`-mer
  through a marked `k`-mer, so its answers there are `exactAnswers`.
* The source takes `q` as the probability that a query for a `(k + 1)`-mer that does not occur is
  answered positively, and assumes the queries independent; the theorem assumes exactly this, with
  the eight answers at each link independent. A Bloom filter answers a word the same way each time,
  which the model does not require: for a link `v = cᵏ`, the incoming query `c :: v` and the
  outgoing query `v ++ [c]` ask the same word. Under uniform hashing, for `b > 0`, the exact
  false-positive rate is at least `q`
  (`Cslib.Algorithms.Lean.BloomFilter.exp_approx_le_falsePositiveProb`).
* The running time and memory of the algorithm, its multi-round version and reverse complements
  are not formalized here.

## References

* I. Minkin, S. Pham and P. Medvedev, *TwoPaCo: an efficient algorithm to build the compacted de
  Bruijn graph from many complete genomes*, Bioinformatics 33(24) (2017) 4024–4032; sections as
  in arXiv:1602.05856: Section 2 (definitions), Section 3 (Observation 1), Section 4
  (Algorithms 1 and 2) and Section 7 (false-positive junctions).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Assembly.DeBruijnJunctions

open Cslib.Bioinformatics.Assembly.DeBruijn

variable {α : Type*}

section Defs

variable [DecidableEq α]

/-- **Vertices of the de Bruijn graph of complete genomes.** For a finite set `S` of strings and
`k : ℕ`, the vertices of the de Bruijn graph `G(S, k)`: the `k`-mers of the strings of `S`
(`kmers k s`, the windows `(s.drop i).take k` with `i + k ≤ |s|`).

Source: I. Minkin, S. Pham and P. Medvedev, *TwoPaCo: an efficient algorithm to build the
compacted de Bruijn graph from many complete genomes*, Bioinformatics 33(24) (2017) 4024–4032,
arXiv:1602.05856, Section 2. -/
def vertices (S : Finset (List α)) (k : ℕ) : Finset (List α) :=
  S.biUnion fun s => (kmers k s).toFinset

/-- **Edges of the de Bruijn graph of complete genomes.** For a finite set `S` of strings and
`k : ℕ`, the edges `(u, v)` of the de Bruijn graph `G(S, k)`: those for which some `(k + 1)`-mer
`w` of a string of `S` has prefix `u = w.dropLast` and suffix `v = w.tail`. They are the edges
`kmerEdge w` of the de Bruijn multigraphs `deBruijnEdges (k + 1) s` of the strings `s` of `S`,
each pair taken once, so `G(S, k)` is a simple graph and the union of the graphs `G(s, k)`.

Source: I. Minkin, S. Pham and P. Medvedev, *TwoPaCo: an efficient algorithm to build the
compacted de Bruijn graph from many complete genomes*, Bioinformatics 33(24) (2017) 4024–4032,
arXiv:1602.05856, Section 2. -/
def edges (S : Finset (List α)) (k : ℕ) : Finset (List α × List α) :=
  S.biUnion fun s => (deBruijnEdges (k + 1) s).toFinset

-- The number of edges of `G(S, k)` that enter `v`.
def inDeg (S : Finset (List α)) (k : ℕ) (v : List α) : ℕ :=
  ((edges S k).filter fun e => e.2 = v).card

-- The number of edges of `G(S, k)` that leave `u`.
def outDeg (S : Finset (List α)) (k : ℕ) (u : List α) : ℕ :=
  ((edges S k).filter fun e => e.1 = u).card

-- `v` is the first or the last `k`-mer of a string of `S` (a sentinel).
def IsSentinel (S : Finset (List α)) (k : ℕ) (v : List α) : Prop :=
  ∃ s ∈ S, v ∈ (kmers k s).head? ∨ v ∈ (kmers k s).getLast?

instance (S : Finset (List α)) (k : ℕ) : DecidablePred (IsSentinel S k) := fun v => by
  unfold IsSentinel
  infer_instance

/-- **Junction of the de Bruijn graph of complete genomes.** For a finite set `S` of strings and
`k : ℕ`, a word `v` is a junction of the de Bruijn graph `G(S, k)` when it is a bifurcation, with
more than one incoming or more than one outgoing edge of `G(S, k)` (`edges S k`), or a sentinel,
the first or the last `k`-mer of a string of `S`.

Source: I. Minkin, S. Pham and P. Medvedev, *TwoPaCo: an efficient algorithm to build the
compacted de Bruijn graph from many complete genomes*, Bioinformatics 33(24) (2017) 4024–4032,
arXiv:1602.05856, Section 2. -/
def IsJunction (S : Finset (List α)) (k : ℕ) (v : List α) : Prop :=
  1 < inDeg S k v ∨ 1 < outDeg S k v ∨ IsSentinel S k v

instance (S : Finset (List α)) (k : ℕ) : DecidablePred (IsJunction S k) := fun v => by
  unfold IsJunction
  infer_instance

/-- **Junction positions of complete genomes.** For a finite set `S` of strings and `k : ℕ`, the
set `J(S, k)` of positions `(s, i)` with `s ∈ S` and `i + k ≤ |s|` whose `k`-mer
`(kmers k s)[i] = (s.drop i).take k` is a junction of the de Bruijn graph `G(S, k)`
(`IsJunction`).

Source: I. Minkin, S. Pham and P. Medvedev, *TwoPaCo: an efficient algorithm to build the
compacted de Bruijn graph from many complete genomes*, Bioinformatics 33(24) (2017) 4024–4032,
arXiv:1602.05856, Section 2. -/
def junctionPositions (S : Finset (List α)) (k : ℕ) : Finset (List α × ℕ) :=
  S.biUnion fun s => ((Finset.range (kmers k s).length).filter
    fun i => ∀ v ∈ (kmers k s)[i]?, IsJunction S k v).image (Prod.mk s)

/-- **Junction-flanked substring of complete genomes.** For a finite set `S` of strings and
`k : ℕ`, a string `t` is junction-flanked when it is a substring (a contiguous infix) of a string
of `S` with at least `k + 1` letters, its first and its last `k`-mer are junctions of the de Bruijn
graph `G(S, k)` (`IsJunction`), and its other `k`-mers are not.

Source: I. Minkin, S. Pham and P. Medvedev, *TwoPaCo: an efficient algorithm to build the
compacted de Bruijn graph from many complete genomes*, Bioinformatics 33(24) (2017) 4024–4032,
arXiv:1602.05856, Section 3 (the set `T` of Observation 1, defined there for one string and with
no bound on the length; the bound of at least `k + 1` letters is added here). -/
def IsJunctionFlanked (S : Finset (List α)) (k : ℕ) (t : List α) : Prop :=
  (∃ s ∈ S, t <:+: s) ∧ k + 1 ≤ t.length ∧ (∀ v ∈ (kmers k t).head?, IsJunction S k v) ∧
    (∀ v ∈ (kmers k t).getLast?, IsJunction S k v) ∧
    ∀ v ∈ (kmers k t).tail.dropLast, ¬IsJunction S k v

instance (S : Finset (List α)) (k : ℕ) : DecidablePred (IsJunctionFlanked S k) := fun t => by
  unfold IsJunctionFlanked
  infer_instance

-- A path of `G(S, k)` with at least one edge: consecutive vertices are joined by edges, and only
-- the first and the last vertex may coincide.
def IsPath (S : Finset (List α)) (k : ℕ) (p : List (List α)) : Prop :=
  2 ≤ p.length ∧ p.IsChain (fun u v => (u, v) ∈ edges S k) ∧ p.dropLast.Nodup ∧ p.tail.Nodup

instance (S : Finset (List α)) (k : ℕ) : DecidablePred (IsPath S k) := fun p => by
  unfold IsPath
  infer_instance

-- A path whose inner vertices are not junctions.
def IsNonBranchingPath (S : Finset (List α)) (k : ℕ) (p : List (List α)) : Prop :=
  IsPath S k p ∧ ∀ v ∈ p.tail.dropLast, ¬IsJunction S k v

instance (S : Finset (List α)) (k : ℕ) : DecidablePred (IsNonBranchingPath S k) := fun p => by
  unfold IsNonBranchingPath
  infer_instance

/-- **Maximal non-branching path of the de Bruijn graph of complete genomes.** For a finite set
`S` of strings and `k : ℕ`, a list `p` of words is a maximal non-branching path of the de Bruijn
graph `G(S, k)` when it is a path with at least one edge (at least two vertices, consecutive
vertices joined by edges of `G(S, k)`, and no vertex repeated, except that the first and the last
may coincide), it is non-branching (no vertex but the first and the last is a junction,
`IsJunction`), and no word `w` makes `w :: p` or `p ++ [w]` such a non-branching path.

Source: I. Minkin, S. Pham and P. Medvedev, *TwoPaCo: an efficient algorithm to build the
compacted de Bruijn graph from many complete genomes*, Bioinformatics 33(24) (2017) 4024–4032,
arXiv:1602.05856, Section 2 (paths, non-branching paths and maximal ones; a path there may be a
single vertex, and at least one edge is required here). -/
def IsMaximalNonBranchingPath (S : Finset (List α)) (k : ℕ) (p : List (List α)) : Prop :=
  IsNonBranchingPath S k p ∧
    ∀ w, ¬IsNonBranchingPath S k (w :: p) ∧ ¬IsNonBranchingPath S k (p ++ [w])

/-- **Vertices of the compacted de Bruijn graph of complete genomes.** For a finite set `S` of
strings and `k : ℕ`, the vertices of the de Bruijn graph `G(S, k)` (`vertices`) that are not an
inner vertex (neither the first nor the last) of a maximal non-branching path
(`IsMaximalNonBranchingPath`): compaction replaces each maximal non-branching path by a single
edge from its first to its last vertex, which removes its inner vertices.

Source: I. Minkin, S. Pham and P. Medvedev, *TwoPaCo: an efficient algorithm to build the
compacted de Bruijn graph from many complete genomes*, Bioinformatics 33(24) (2017) 4024–4032,
arXiv:1602.05856, Section 2 (compaction replaces the edges of each maximal non-branching path by
one edge; removing the inner vertices that it leaves without edges, and the bound of at least one
edge on the paths, are added here). -/
def compactedVertices (S : Finset (List α)) (k : ℕ) : Set (List α) :=
  {v | v ∈ vertices S k ∧ ∀ p, IsMaximalNonBranchingPath S k p → v ∉ p.tail.dropLast}

/-- **Edges of the compacted de Bruijn graph of complete genomes.** For a finite set `S` of strings
and `k : ℕ`, the maximal non-branching paths `p` of the de Bruijn graph `G(S, k)`
(`IsMaximalNonBranchingPath`): compaction replaces each by a single edge from its first to its last
vertex, so the compacted graph is a multigraph whose edges are these paths.

Source: I. Minkin, S. Pham and P. Medvedev, *TwoPaCo: an efficient algorithm to build the
compacted de Bruijn graph from many complete genomes*, Bioinformatics 33(24) (2017) 4024–4032,
arXiv:1602.05856, Section 2 (compaction of the maximal non-branching paths; the bound of at least
one edge on the paths is added here). -/
def compactedEdges (S : Finset (List α)) (k : ℕ) : Set (List (List α)) :=
  {p | IsMaximalNonBranchingPath S k p}

/-- **Vertices of the graph implied by string positions.** For `k : ℕ` and a finite set `C` of
positions `(s, i)` of strings, the `k`-mers `(s.drop i).take k` at the positions of `C`.

Source: I. Minkin, S. Pham and P. Medvedev, *TwoPaCo: an efficient algorithm to build the
compacted de Bruijn graph from many complete genomes*, Bioinformatics 33(24) (2017) 4024–4032,
arXiv:1602.05856, Section 3 (the graph implied by the junction positions, there for the junction
positions only). -/
def positionVertices (k : ℕ) (C : Finset (List α × ℕ)) : Finset (List α) :=
  C.image fun x => (x.1.drop x.2).take k

/-- **Edges of the graph implied by string positions.** For `k : ℕ` and a finite set `C` of
positions of strings, the `k`-mer walks `kmers k ((s.drop i).take (j + k - i))` of the substrings
from position `i` to the end of the `k`-mer at position `j` of a string `s`, for consecutive
positions `(s, i)` and `(s, j)` of `C`: `i < j`, and no `(s, l)` with `i < l < j` lies in `C`.

Source: I. Minkin, S. Pham and P. Medvedev, *TwoPaCo: an efficient algorithm to build the
compacted de Bruijn graph from many complete genomes*, Bioinformatics 33(24) (2017) 4024–4032,
arXiv:1602.05856, Section 3 (an edge for every two consecutive junction positions, there for the
junction positions only). -/
def positionEdges (k : ℕ) (C : Finset (List α × ℕ)) : Finset (List (List α)) :=
  ((C ×ˢ C).filter fun x => x.1.1 = x.2.1 ∧ x.1.2 < x.2.2 ∧
      ∀ y ∈ C, y.1 = x.1.1 → ¬(x.1.2 < y.2 ∧ y.2 < x.2.2)).image
    fun x => kmers k ((x.1.1.drop x.1.2).take (x.2.2 + k - x.1.2))

end Defs

section Basic

private theorem mem_kmers {k : ℕ} {s w : List α} :
    w ∈ kmers k s ↔ ∃ i, i + k ≤ s.length ∧ (s.drop i).take k = w := by
  simp only [kmers, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by omega, rfl⟩

private theorem length_kmers (k : ℕ) (s : List α) : (kmers k s).length = s.length + 1 - k := by
  simp [kmers]

private theorem getElem_kmers {k : ℕ} {s : List α} {i : ℕ} (h : i < (kmers k s).length) :
    (kmers k s)[i] = (s.drop i).take k := by
  simp [kmers]

private theorem length_window {k i : ℕ} {s : List α} (h : i + k ≤ s.length) :
    ((s.drop i).take k).length = k := by
  simp only [List.length_take, List.length_drop]
  omega

private theorem kmers_window {k m i : ℕ} {s : List α} (h : i + m + k ≤ s.length) :
    kmers k ((s.drop i).take (m + k)) =
      (List.range (m + 1)).map fun l => (s.drop (i + l)).take k := by
  apply List.ext_getElem
  · simp only [length_kmers, List.length_take, List.length_drop, List.length_map,
      List.length_range]
    omega
  · intro l h1 h2
    have hl : l ≤ m := by
      simp only [List.length_map, List.length_range] at h2
      omega
    simp only [getElem_kmers, List.getElem_map, List.getElem_range]
    rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]

/-- If `1 ≤ p.length`, `i + (p.length - 1) + k ≤ s.length` and `p[l] = (s.drop (i + l)).take k`
for all `l < p.length`, then `kmers k ((s.drop i).take (p.length - 1 + k)) = p`. -/
private theorem kmers_window_eq_of_getElem {k i : ℕ} {p : List (List α)} {s : List α}
    (hp : 1 ≤ p.length) (hi : i + (p.length - 1) + k ≤ s.length)
    (hpl : ∀ l (hl : l < p.length), p[l] = (s.drop (i + l)).take k) :
    kmers k ((s.drop i).take (p.length - 1 + k)) = p := by
  rw [kmers_window hi]
  apply List.ext_getElem (by simpa using Nat.sub_add_cancel hp)
  intro l _ hl
  simpa using (hpl l hl).symm

private theorem dropLast_window {k i : ℕ} {s : List α} (h : i + k + 1 ≤ s.length) :
    ((s.drop i).take (k + 1)).dropLast = (s.drop i).take k := by
  rw [List.dropLast_take (by simp only [List.length_drop]; omega)]
  rfl

private theorem tail_window {k i : ℕ} {s : List α} :
    ((s.drop i).take (k + 1)).tail = (s.drop (i + 1)).take k := by
  rw [List.tail_take_eq_take_tail, List.tail_drop]
  rfl

private theorem window_infix {n i : ℕ} {s : List α} : (s.drop i).take n <:+: s :=
  (List.take_prefix n (s.drop i)).isInfix.trans (List.drop_suffix i s).isInfix

private theorem exists_window_of_infix {t s : List α} (h : t <:+: s) :
    ∃ i, i + t.length ≤ s.length ∧ (s.drop i).take t.length = t := by
  obtain ⟨a, b, rfl⟩ := h
  refine ⟨a.length, by simp only [List.length_append]; omega, ?_⟩
  rw [List.append_assoc, List.drop_left, List.take_left]

variable [DecidableEq α]

theorem mem_vertices {S : Finset (List α)} {k : ℕ} {v : List α} :
    v ∈ vertices S k ↔ ∃ s ∈ S, ∃ i, i + k ≤ s.length ∧ (s.drop i).take k = v := by
  simp only [vertices, Finset.mem_biUnion, List.mem_toFinset, mem_kmers]

theorem mem_edges {S : Finset (List α)} {k : ℕ} {u v : List α} :
    (u, v) ∈ edges S k ↔ ∃ s ∈ S, ∃ i, i + k + 1 ≤ s.length ∧
      (s.drop i).take k = u ∧ (s.drop (i + 1)).take k = v := by
  simp only [edges, Finset.mem_biUnion, List.mem_toFinset, deBruijnEdges, List.mem_map,
    mem_kmers, kmerEdge, Prod.mk.injEq]
  constructor
  · rintro ⟨s, hs, w, ⟨i, hi, rfl⟩, hu, hv⟩
    exact ⟨s, hs, i, by omega, by rw [← hu, dropLast_window (by omega)],
      by rw [← hv, tail_window]⟩
  · rintro ⟨s, hs, i, hi, hu, hv⟩
    exact ⟨s, hs, (s.drop i).take (k + 1), ⟨i, by omega, rfl⟩,
      by rw [dropLast_window hi, hu], by rw [tail_window, hv]⟩

omit [DecidableEq α] in
theorem isSentinel_iff {S : Finset (List α)} {k : ℕ} {v : List α} :
    IsSentinel S k v ↔ ∃ s ∈ S, ∃ i, i + k ≤ s.length ∧ (i = 0 ∨ i + k = s.length) ∧
      (s.drop i).take k = v := by
  unfold IsSentinel
  refine exists_congr fun s => and_congr_right fun _ => ?_
  rw [List.head?_eq_getElem?, List.getLast?_eq_getElem?]
  constructor
  · rintro (h | h)
    · obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp (Option.mem_def.mp h)
      rw [getElem_kmers] at heq
      rw [length_kmers] at hlt
      exact ⟨0, by omega, Or.inl rfl, heq⟩
    · obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp (Option.mem_def.mp h)
      rw [getElem_kmers] at heq
      rw [length_kmers] at hlt
      refine ⟨(kmers k s).length - 1, ?_, Or.inr ?_, heq⟩ <;> rw [length_kmers] <;> omega
  · rintro ⟨i, hi, (rfl | hi'), rfl⟩
    · left
      rw [Option.mem_def, List.getElem?_eq_some_iff]
      exact ⟨by rw [length_kmers]; omega, by rw [getElem_kmers]⟩
    · right
      rw [Option.mem_def, List.getElem?_eq_some_iff]
      refine ⟨by rw [length_kmers]; omega, ?_⟩
      rw [getElem_kmers]
      congr 2
      rw [length_kmers]
      omega

end Basic

section Structure

variable [DecidableEq α] {S : Finset (List α)} {k : ℕ}

theorem mem_vertices_of_mem_edges_left {u v : List α} (h : (u, v) ∈ edges S k) :
    u ∈ vertices S k := by
  obtain ⟨s, hs, i, hi, rfl, -⟩ := mem_edges.mp h
  exact mem_vertices.mpr ⟨s, hs, i, by omega, rfl⟩

theorem mem_vertices_of_mem_edges_right {u v : List α} (h : (u, v) ∈ edges S k) :
    v ∈ vertices S k := by
  obtain ⟨s, hs, i, hi, -, rfl⟩ := mem_edges.mp h
  exact mem_vertices.mpr ⟨s, hs, i + 1, by omega, rfl⟩

theorem eq_of_inDeg_le_one {u u' v : List α} (hv : inDeg S k v ≤ 1) (h : (u, v) ∈ edges S k)
    (h' : (u', v) ∈ edges S k) : u = u' :=
  (Prod.mk.inj (Finset.card_le_one.mp hv (u, v) (Finset.mem_filter.mpr ⟨h, rfl⟩) (u', v)
    (Finset.mem_filter.mpr ⟨h', rfl⟩))).1

theorem eq_of_outDeg_le_one {u v v' : List α} (hu : outDeg S k u ≤ 1) (h : (u, v) ∈ edges S k)
    (h' : (u, v') ∈ edges S k) : v = v' :=
  (Prod.mk.inj (Finset.card_le_one.mp hu (u, v) (Finset.mem_filter.mpr ⟨h, rfl⟩) (u, v')
    (Finset.mem_filter.mpr ⟨h', rfl⟩))).2

theorem degrees_of_not_isJunction {v : List α} (hv : ¬IsJunction S k v) :
    inDeg S k v ≤ 1 ∧ outDeg S k v ≤ 1 ∧ ¬IsSentinel S k v := by
  unfold IsJunction at hv
  push Not at hv
  exact ⟨hv.1, hv.2.1, hv.2.2⟩

theorem isJunction_of_isSentinel {v : List α} (hv : IsSentinel S k v) : IsJunction S k v :=
  Or.inr (Or.inr hv)

omit [DecidableEq α] in
-- A `k`-mer that is no sentinel is neither the first nor the last `k`-mer of a string of `S`.
theorem bounds_of_not_isSentinel {v : List α} (hv : ¬IsSentinel S k v) {s : List α}
    (hs : s ∈ S) {i : ℕ} (hi : i + k ≤ s.length) (h : (s.drop i).take k = v) :
    0 < i ∧ i + k < s.length := by
  by_contra hc
  exact hv (isSentinel_iff.mpr ⟨s, hs, i, hi, by omega, h⟩)

-- The `k`-mer that follows `u` in a string of `S` is the only out-neighbour of `u`.
theorem window_succ_eq {u w : List α} (hu : outDeg S k u ≤ 1) (huw : (u, w) ∈ edges S k)
    {s : List α} (hs : s ∈ S) {i : ℕ} (hi : i + k + 1 ≤ s.length) (h : (s.drop i).take k = u) :
    (s.drop (i + 1)).take k = w :=
  eq_of_outDeg_le_one hu (mem_edges.mpr ⟨s, hs, i, hi, h, rfl⟩) huw

-- The `k`-mer that precedes `v` in a string of `S` is the only in-neighbour of `v`.
theorem window_pred_eq {v w : List α} (hv : inDeg S k v ≤ 1) (hwv : (w, v) ∈ edges S k)
    {s : List α} (hs : s ∈ S) {i : ℕ} (hi : i + k + 1 ≤ s.length)
    (h : (s.drop (i + 1)).take k = v) : (s.drop i).take k = w :=
  eq_of_inDeg_le_one hv (mem_edges.mpr ⟨s, hs, i, hi, rfl, h⟩) hwv

-- No nonempty set of vertices that are not junctions contains an in-neighbour of each of its
-- elements: following in-neighbours backwards along a string reaches its first `k`-mer, a
-- sentinel.
theorem false_of_inNeighbour_closed {c : List (List α)} (hne : c ≠ [])
    (hvert : ∀ v ∈ c, v ∈ vertices S k)
    (hc : ∀ v ∈ c, ¬IsJunction S k v ∧ ∃ u ∈ c, (u, v) ∈ edges S k) : False := by
  have key : ∀ i, ∀ s ∈ S, i + k ≤ s.length → (s.drop i).take k ∉ c := by
    intro i
    induction i with
    | zero =>
      intro s hs hi hmem
      exact (hc _ hmem).1 (isJunction_of_isSentinel
        (isSentinel_iff.mpr ⟨s, hs, 0, hi, Or.inl rfl, rfl⟩))
    | succ i ih =>
      intro s hs hi hmem
      obtain ⟨hnj, u, hu, huv⟩ := hc _ hmem
      have hu' := window_pred_eq (degrees_of_not_isJunction hnj).1 huv hs (by omega) rfl
      exact ih s hs (by omega) (hu' ▸ hu)
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil c hne
  obtain ⟨s, hs, i, hi, rfl⟩ := mem_vertices.mp (hvert v hv)
  exact key i s hs hi hv

theorem IsPath.two_le {p : List (List α)} (hp : IsPath S k p) : 2 ≤ p.length := hp.1

theorem IsPath.edge {p : List (List α)} (hp : IsPath S k p) (a b : ℕ) (hab : b = a + 1)
    (hb : b < p.length) : (p[a]'(by omega), p[b]) ∈ edges S k := by
  subst hab
  exact hp.2.1.getElem a hb

theorem IsPath.mem_vertices {p : List (List α)} (hp : IsPath S k p) {v : List α} (hv : v ∈ p) :
    v ∈ vertices S k := by
  obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hv
  have h2 := hp.two_le
  rcases Nat.lt_or_ge (l + 1) p.length with h | h
  · exact mem_vertices_of_mem_edges_left (hp.edge l (l + 1) rfl h)
  · exact mem_vertices_of_mem_edges_right (hp.edge (l - 1) l (by omega) hl)

-- Two vertices of a path are distinct unless they are its first and its last vertex.
theorem IsPath.getElem_ne {p : List (List α)} (hp : IsPath S k p) {a b : ℕ} (hab : a < b)
    (hb : b < p.length) (h : ¬(a = 0 ∧ b = p.length - 1)) : p[a] ≠ p[b] := by
  intro heq
  rcases Nat.lt_or_ge (b + 1) p.length with hb' | hb'
  · have := (hp.2.2.1.getElem_inj_iff (i := a) (hi := by simp only [List.length_dropLast]; omega)
      (j := b) (hj := by simp only [List.length_dropLast]; omega)).mp
      (by rw [List.getElem_dropLast, List.getElem_dropLast]; exact heq)
    omega
  · have ha : 0 < a := by omega
    have := (hp.2.2.2.getElem_inj_iff (i := a - 1) (hi := by simp only [List.length_tail]; omega)
      (j := b - 1) (hj := by simp only [List.length_tail]; omega)).mp
      (by
        rw [List.getElem_tail, List.getElem_tail]
        simp only [Nat.sub_add_cancel ha, Nat.sub_add_cancel (show 1 ≤ b by omega)]
        exact heq)
    omega

theorem IsNonBranchingPath.inner {p : List (List α)} (hp : IsNonBranchingPath S k p) (l : ℕ)
    (hl0 : 0 < l) (hl : l + 1 < p.length) : ¬IsJunction S k (p[l]'(by omega)) := by
  apply hp.2
  have hl' : l - 1 < p.tail.dropLast.length := by
    simp only [List.length_dropLast, List.length_tail]
    omega
  refine List.mem_iff_getElem.mpr ⟨l - 1, hl', ?_⟩
  rw [List.getElem_dropLast, List.getElem_tail]
  exact getElem_congr_idx (by omega)

private theorem head?_map_range {β : Type*} (f : ℕ → β) (m : ℕ) :
    ((List.range (m + 1)).map f).head? = some (f 0) := by
  rw [List.head?_map, List.head?_range]
  simp

private theorem getLast?_map_range {β : Type*} (f : ℕ → β) (m : ℕ) :
    ((List.range (m + 1)).map f).getLast? = some (f m) := by
  rw [List.getLast?_map, List.getLast?_range]
  simp

private theorem mem_tail_dropLast_iff {β : Type*} {p : List β} {v : β} :
    v ∈ p.tail.dropLast ↔ ∃ l, ∃ (_ : 0 < l) (h : l + 1 < p.length), p[l] = v := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simp only [List.length_dropLast, List.length_tail] at hj
    exact ⟨j + 1, by omega, by omega, by rw [List.getElem_dropLast, List.getElem_tail]⟩
  · rintro ⟨l, hl0, hl, rfl⟩
    refine ⟨l - 1, by simp only [List.length_dropLast, List.length_tail]; omega, ?_⟩
    rw [List.getElem_dropLast, List.getElem_tail]
    exact getElem_congr_idx (by omega)

/-- A non-branching path whose first and last vertices are junctions is maximal. -/
private theorem isMaximal_of_isNonBranchingPath {p : List (List α)}
    (hnb : IsNonBranchingPath S k p) (h0 : ∀ v ∈ p.head?, IsJunction S k v)
    (h1 : ∀ v ∈ p.getLast?, IsJunction S k v) : IsMaximalNonBranchingPath S k p := by
  have h2 := hnb.1.two_le
  refine ⟨hnb, fun w => ⟨fun h => ?_, fun h => ?_⟩⟩
  · apply h.2 (p[0]'(by omega)) _ (h0 _ (by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl))
    exact mem_tail_dropLast_iff.mpr ⟨1, by omega, by simp only [List.length_cons]; omega, by simp⟩
  · apply h.2 (p[p.length - 1]'(by omega)) _ (h1 _ (by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl))
    exact mem_tail_dropLast_iff.mpr ⟨p.length - 1, by omega,
      by simp only [List.length_append, List.length_singleton]; omega,
      List.getElem_append_left (by omega)⟩

-- A window of a string of `S` whose first and last `k`-mers are junctions and whose other
-- `k`-mers are not is a maximal non-branching path.
theorem isMaximal_of_window {s : List α} (hs : s ∈ S) {i m : ℕ} (hm : 1 ≤ m)
    (h : i + m + k ≤ s.length) (h0 : IsJunction S k ((s.drop (i + 0)).take k))
    (hm' : IsJunction S k ((s.drop (i + m)).take k))
    (hin : ∀ l, 0 < l → l < m → ¬IsJunction S k ((s.drop (i + l)).take k)) :
    IsMaximalNonBranchingPath S k ((List.range (m + 1)).map fun l => (s.drop (i + l)).take k) := by
  set f : ℕ → List α := fun l => (s.drop (i + l)).take k with hf
  have h0' : IsJunction S k (f 0) := h0
  have hm'' : IsJunction S k (f m) := hm'
  replace hin : ∀ l, 0 < l → l < m → ¬IsJunction S k (f l) := hin
  have hedge : ∀ l, l < m → (f l, f (l + 1)) ∈ edges S k := by
    intro l hl
    exact mem_edges.mpr ⟨s, hs, i + l, by omega, rfl, by simp only [hf, Nat.add_assoc]⟩
  have hne : ∀ a b, 0 < a → a < b → b < m → f a ≠ f b := by
    intro a
    induction a with
    | zero => intro b ha; omega
    | succ a ih =>
      intro b _ hab hbm heq
      have hdeg := (degrees_of_not_isJunction (hin (a + 1) (by omega) (by omega))).1
      have e2 := hedge (b - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ b), ← heq] at e2
      have h1 : f a = f (b - 1) := eq_of_inDeg_le_one hdeg (hedge a (by omega)) e2
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · exact hin (b - 1) (by omega) (by omega) (h1 ▸ h0')
      · exact ih (b - 1) ha (by omega) (by omega) h1
  have hne0 : ∀ b, 0 < b → b < m → f 0 ≠ f b := fun b hb hbm heq => hin b hb hbm (heq ▸ h0')
  have hnem : ∀ a, 0 < a → a < m → f a ≠ f m := fun a ha ham heq => hin a ha ham (heq ▸ hm'')
  have hlen : ((List.range (m + 1)).map f).length = m + 1 := by simp
  have hget : ∀ l (hl : l < ((List.range (m + 1)).map f).length),
      ((List.range (m + 1)).map f)[l] = f l := by
    intro l hl
    simp
  refine isMaximal_of_isNonBranchingPath ⟨⟨by omega, ?_, ?_, ?_⟩, ?_⟩ ?_ ?_
  · rw [List.isChain_iff_getElem]
    intro l hl
    rw [hget, hget]
    exact hedge l (by omega)
  · rw [List.Nodup, List.pairwise_iff_getElem]
    intro x y hx hy hxy
    simp only [List.length_dropLast] at hx hy
    rw [List.getElem_dropLast, List.getElem_dropLast, hget, hget]
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · exact hne0 y (by omega) (by omega)
    · exact hne x y hx0 hxy (by omega)
  · rw [List.Nodup, List.pairwise_iff_getElem]
    intro x y hx hy hxy
    simp only [List.length_tail] at hx hy
    rw [List.getElem_tail, List.getElem_tail, hget, hget]
    rcases Nat.lt_or_ge (y + 1) m with hym | hym
    · exact hne (x + 1) (y + 1) (by omega) (by omega) hym
    · have hy' : y + 1 = m := by omega
      rw [hy']
      exact hnem (x + 1) (by omega) (by omega)
  · intro v hv
    obtain ⟨l, hl0, hl, rfl⟩ := mem_tail_dropLast_iff.mp hv
    rw [hget]
    exact hin l hl0 (by omega)
  · simpa [List.head?_range] using h0'
  · simpa [List.getLast?_range] using hm''

end Structure

section Paths

variable [DecidableEq α] {S : Finset (List α)} {k : ℕ}

theorem IsMaximalNonBranchingPath.isPath {p : List (List α)}
    (hp : IsMaximalNonBranchingPath S k p) : IsPath S k p := hp.1.1

-- The first and the last vertex of a maximal non-branching path are junctions.
theorem IsMaximalNonBranchingPath.isJunction_ends {p : List (List α)}
    (hp : IsMaximalNonBranchingPath S k p) :
    IsJunction S k (p[0]'(by have := hp.isPath.two_le; omega)) ∧
      IsJunction S k (p[p.length - 1]'(by have := hp.isPath.two_le; omega)) := by
  obtain ⟨⟨hpath, hnb⟩, hmax⟩ := hp
  have h2 := hpath.two_le
  have hne : p ≠ [] := by
    intro h
    simp [h] at h2
  have hinner := IsNonBranchingPath.inner (S := S) (k := k) (p := p) ⟨hpath, hnb⟩
  -- A path whose first and last vertex coincide and are no junction is a cycle of vertices
  -- that are no junctions, which complete strings cannot traverse.
  have hcycle : p[0] = p[p.length - 1] → ¬IsJunction S k p[p.length - 1] → False := by
    intro hcyc hJ
    refine false_of_inNeighbour_closed hne (fun v hv => hpath.mem_vertices hv) fun v hv => ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hv
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos l with rfl | hl0
      · rw [hcyc]
        exact hJ
      · rcases Nat.lt_or_ge (l + 1) p.length with hl1 | hl1
        · exact hinner l hl0 hl1
        · rw [getElem_congr_idx (show l = p.length - 1 by omega)]
          exact hJ
    · rcases Nat.eq_zero_or_pos l with rfl | hl0
      · refine ⟨p[p.length - 2], List.getElem_mem _, ?_⟩
        rw [hcyc]
        exact hpath.edge (p.length - 2) (p.length - 1) (by omega) (by omega)
      · exact ⟨p[l - 1], List.getElem_mem _, hpath.edge (l - 1) l (by omega) hl⟩
  have hnodup : p[0] ≠ p[p.length - 1] → p.Nodup := by
    intro hcyc
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro a b ha hb hab heq
    by_cases h0 : a = 0 ∧ b = p.length - 1
    · obtain ⟨rfl, rfl⟩ := h0
      exact hcyc heq
    · exact hpath.getElem_ne hab hb h0 heq
  constructor
  · by_contra hJ
    by_cases hcyc : p[0] = p[p.length - 1]
    · exact hcycle hcyc (hcyc ▸ hJ)
    · have hnd := hnodup hcyc
      obtain ⟨s, hs, i, hi, hv⟩ := mem_vertices.mp (hpath.mem_vertices (List.getElem_mem
        (l := p) (n := 0) (by omega)))
      obtain ⟨hi0, -⟩ := bounds_of_not_isSentinel (degrees_of_not_isJunction hJ).2.2 hs hi hv
      have hwe : ((s.drop (i - 1)).take k, p[0]) ∈ edges S k :=
        mem_edges.mpr ⟨s, hs, i - 1, by omega, rfl, by rw [Nat.sub_add_cancel hi0]; exact hv⟩
      apply ((hmax ((s.drop (i - 1)).take k)).1)
      refine ⟨⟨by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩, ?_⟩
      · rw [List.isChain_iff_getElem]
        intro l hl
        rcases l with _ | l
        · simpa using hwe
        · simp only [List.getElem_cons_succ]
          exact hpath.edge l (l + 1) rfl (by simp only [List.length_cons] at hl; omega)
      · rw [List.dropLast_cons_of_ne_nil hne, List.nodup_cons]
        refine ⟨fun hmem => ?_, hpath.2.2.1⟩
        obtain ⟨l, hl, heq⟩ := List.mem_iff_getElem.mp hmem
        simp only [List.length_dropLast] at hl
        rw [List.getElem_dropLast] at heq
        have hnj : ¬IsJunction S k p[l] := by
          rcases Nat.eq_zero_or_pos l with rfl | hl0
          · exact hJ
          · exact hinner l hl0 (by omega)
        have := eq_of_outDeg_le_one (degrees_of_not_isJunction hnj).2.1
          (hpath.edge l (l + 1) rfl (by omega)) (heq ▸ hwe)
        have := (hnd.getElem_inj_iff).mp this
        omega
      · simpa only [List.tail_cons] using hnd
      · intro v hv
        rw [List.tail_cons] at hv
        obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hv
        simp only [List.length_dropLast] at hl
        rw [List.getElem_dropLast]
        rcases Nat.eq_zero_or_pos l with rfl | hl0
        · exact hJ
        · exact hinner l hl0 (by omega)
  · by_contra hJ
    by_cases hcyc : p[0] = p[p.length - 1]
    · exact hcycle hcyc hJ
    · have hnd := hnodup hcyc
      obtain ⟨s, hs, i, hi, hv⟩ := mem_vertices.mp (hpath.mem_vertices (List.getElem_mem
        (l := p) (n := p.length - 1) (by omega)))
      obtain ⟨-, hik⟩ := bounds_of_not_isSentinel (degrees_of_not_isJunction hJ).2.2 hs hi hv
      have hwe : (p[p.length - 1], (s.drop (i + 1)).take k) ∈ edges S k :=
        mem_edges.mpr ⟨s, hs, i, by omega, hv, rfl⟩
      apply ((hmax ((s.drop (i + 1)).take k)).2)
      refine ⟨⟨by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_, ?_⟩, ?_⟩
      · rw [List.isChain_append]
        refine ⟨hpath.2.1, List.IsChain.singleton _, fun x hx y hy => ?_⟩
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.mem_def,
          Option.some_inj] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hy
        rw [← hx, ← hy]
        exact hwe
      · rw [List.dropLast_concat]
        exact hnd
      · rw [List.tail_append_of_ne_nil hne, List.nodup_append]
        refine ⟨hpath.2.2.2, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
        rw [List.mem_singleton] at hb
        subst hb
        obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp ha
        simp only [List.length_tail] at hl
        rw [List.getElem_tail] at heq
        have hnj : ¬IsJunction S k p[l + 1] := by
          rcases Nat.lt_or_ge (l + 2) p.length with hl1 | hl1
          · exact hinner (l + 1) (by omega) hl1
          · rw [getElem_congr_idx (show l + 1 = p.length - 1 by omega)]
            exact hJ
        have := eq_of_inDeg_le_one (degrees_of_not_isJunction hnj).1
          (hpath.edge l (l + 1) rfl (by omega)) (heq ▸ hwe)
        have := (hnd.getElem_inj_iff).mp this
        omega
      · intro v hv
        rw [List.tail_append_of_ne_nil hne, List.dropLast_concat] at hv
        obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hv
        simp only [List.length_tail] at hl
        rw [List.getElem_tail]
        rcases Nat.lt_or_ge (l + 2) p.length with hl1 | hl1
        · exact hinner (l + 1) (by omega) hl1
        · rw [getElem_congr_idx (show l + 1 = p.length - 1 by omega)]
          exact hJ

-- A non-branching path is maximal exactly when its first and its last vertex are junctions.
theorem isMaximalNonBranchingPath_iff {p : List (List α)} :
    IsMaximalNonBranchingPath S k p ↔ IsNonBranchingPath S k p ∧
      (∀ v ∈ p.head?, IsJunction S k v) ∧ ∀ v ∈ p.getLast?, IsJunction S k v := by
  constructor
  · intro hp
    have h2 := hp.isPath.two_le
    obtain ⟨h0, h1⟩ := hp.isJunction_ends
    refine ⟨hp.1, fun v hv => ?_, fun v hv => ?_⟩
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.mem_def,
        Option.some_inj] at hv
      exact hv ▸ h0
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.mem_def,
        Option.some_inj] at hv
      exact hv ▸ h1
  · rintro ⟨hnb, h0, h1⟩
    exact isMaximal_of_isNonBranchingPath hnb h0 h1

instance (S : Finset (List α)) (k : ℕ) : DecidablePred (IsMaximalNonBranchingPath S k) :=
  fun _ => decidable_of_iff _ isMaximalNonBranchingPath_iff.symm

-- A maximal non-branching path is the list of consecutive `k`-mers of a window of a string of
-- `S`: complete strings traverse it from its first vertex.
theorem IsMaximalNonBranchingPath.exists_window {p : List (List α)}
    (hp : IsMaximalNonBranchingPath S k p) :
    ∃ s ∈ S, ∃ i, i + (p.length - 1) + k ≤ s.length ∧
      ∀ l (hl : l < p.length), p[l] = (s.drop (i + l)).take k := by
  have h2 := hp.isPath.two_le
  have hinner := hp.1.inner
  obtain ⟨s, hs, i, hi, h0, h1⟩ := mem_edges.mp (hp.isPath.edge 0 1 rfl (by omega))
  have key : ∀ l (hl : l + 1 ≤ p.length - 1), i + (l + 1) + k ≤ s.length ∧
      (s.drop (i + (l + 1))).take k = p[l + 1]'(by omega) := by
    intro l
    induction l with
    | zero => intro _; exact ⟨by omega, h1⟩
    | succ l ih =>
      intro hl
      obtain ⟨hb, he⟩ := ih (by omega)
      have hnj := hinner (l + 1) (by omega) (by omega)
      obtain ⟨-, hlt⟩ := bounds_of_not_isSentinel (degrees_of_not_isJunction hnj).2.2 hs hb he
      refine ⟨by omega, ?_⟩
      have := window_succ_eq (degrees_of_not_isJunction hnj).2.1
        (hp.isPath.edge (l + 1) (l + 2) rfl (by omega)) hs (by omega) he
      rw [← this]
      congr 2
  refine ⟨s, hs, i, by have := (key (p.length - 2) (by omega)).1; omega, fun l hl => ?_⟩
  rcases l with _ | l
  · simpa using h0.symm
  · exact (key l (by omega)).2.symm

-- Observation 1: the `k`-mer walk is a bijection from the junction-flanked substrings onto the
-- maximal non-branching paths.
theorem bijOn_kmers (hk : 1 ≤ k) :
    Set.BijOn (kmers k) {t | IsJunctionFlanked S k t} {p | IsMaximalNonBranchingPath S k p} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro t ⟨⟨s, hs, hts⟩, hlen, hhead, hlast, hin⟩
    obtain ⟨i, hi, ht⟩ := exists_window_of_infix hts
    obtain ⟨m, hm⟩ : ∃ m, t.length = m + k := ⟨t.length - k, by omega⟩
    rw [hm] at ht hi
    subst ht
    have hm1 : 1 ≤ m := by omega
    rw [kmers_window (by omega)] at hhead hlast hin
    change IsMaximalNonBranchingPath S k (kmers k _)
    rw [kmers_window (by omega)]
    refine isMaximal_of_window hs hm1 (by omega) (hhead _ (by rw [head?_map_range]; rfl))
      (hlast _ (by rw [getLast?_map_range]; rfl)) fun l hl0 hlm => hin _ ?_
    have hl1 : l + 1 < ((List.range (m + 1)).map fun l => (s.drop (i + l)).take k).length := by
      simp only [List.length_map, List.length_range]
      omega
    refine mem_tail_dropLast_iff.mpr ⟨l, hl0, hl1, ?_⟩
    simp
  · rintro t ⟨-, ht, -⟩ t' ⟨-, ht', -⟩ heq
    have e1 := spell_kmers (k + 1) (by omega) t (by omega)
    have e2 := spell_kmers (k + 1) (by omega) t' (by omega)
    simp only [Nat.add_sub_cancel] at e1 e2
    rw [← e1, ← e2]
    exact congrArg spell heq
  · intro p hp
    obtain ⟨s, hs, i, hi, hpl⟩ := hp.exists_window
    have hJ := hp.isJunction_ends
    have h2 := hp.isPath.two_le
    have hpeq := kmers_window_eq_of_getElem (by omega) hi hpl
    refine ⟨(s.drop i).take (p.length - 1 + k), ⟨⟨s, hs, window_infix⟩, ?_, ?_, ?_, ?_⟩, hpeq⟩
    · rw [length_window (by omega)]
      omega
    · rw [hpeq, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      intro v hv
      rw [Option.mem_def, Option.some_inj] at hv
      exact hv ▸ hJ.1
    · rw [hpeq, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      intro v hv
      rw [Option.mem_def, Option.some_inj] at hv
      exact hv ▸ hJ.2
    · rw [hpeq]
      exact hp.1.2

theorem mem_junctionPositions {s : List α} {i : ℕ} :
    (s, i) ∈ junctionPositions S k ↔
      s ∈ S ∧ i + k ≤ s.length ∧ IsJunction S k ((s.drop i).take k) := by
  simp only [junctionPositions, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨s', hs', i', ⟨hi', hJ⟩, rfl, rfl⟩
    have hi'' := hi'
    rw [length_kmers] at hi''
    refine ⟨hs', by omega, hJ _ ?_⟩
    rw [List.getElem?_eq_getElem hi', getElem_kmers]
    rfl
  · rintro ⟨hs, hi, hJ⟩
    refine ⟨s, hs, i, ⟨by rw [length_kmers]; omega, fun v hv => ?_⟩, rfl, rfl⟩
    rw [List.getElem?_eq_getElem (by rw [length_kmers]; omega), getElem_kmers, Option.mem_def,
      Option.some_inj] at hv
    exact hv ▸ hJ

theorem mem_positionEdges {C : Finset (List α × ℕ)} {p : List (List α)} :
    p ∈ positionEdges k C ↔ ∃ s i j, (s, i) ∈ C ∧ (s, j) ∈ C ∧ i < j ∧
      (∀ l, i < l → l < j → (s, l) ∉ C) ∧ kmers k ((s.drop i).take (j + k - i)) = p := by
  simp only [positionEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨s, i⟩, ⟨s', j⟩⟩, ⟨⟨hi, hj⟩, hss, hij, hcons⟩, rfl⟩
    simp only at hss hij hcons hi hj
    subst hss
    exact ⟨s, i, j, hi, hj, hij, fun l h1 h2 hl => hcons (s, l) hl rfl ⟨h1, h2⟩, rfl⟩
  · rintro ⟨s, i, j, hi, hj, hij, hcons, rfl⟩
    refine ⟨((s, i), (s, j)), ⟨⟨hi, hj⟩, rfl, hij, fun y hy hy1 hy2 => ?_⟩, rfl⟩
    obtain ⟨s', l⟩ := y
    simp only at hy1 hy2
    subst hy1
    exact hcons l hy2.1 hy2.2 hy

theorem compactedEdges_eq :
    compactedEdges S k = ↑(positionEdges k (junctionPositions S k)) := by
  ext p
  simp only [compactedEdges, Set.mem_ofPred_eq, Finset.mem_coe, mem_positionEdges,
    mem_junctionPositions]
  constructor
  · intro hp
    obtain ⟨s, hs, i, hi, hpl⟩ := hp.exists_window
    have hJ := hp.isJunction_ends
    have h2 := hp.isPath.two_le
    refine ⟨s, i, i + (p.length - 1), ⟨hs, by omega, ?_⟩, ⟨hs, by omega, ?_⟩, by omega,
      fun l hl1 hl2 ⟨_, _, hJl⟩ => ?_, ?_⟩
    · have := hJ.1
      rwa [hpl, Nat.add_zero] at this
    · have := hJ.2
      rwa [hpl] at this
    · have := hp.1.inner (l - i) (by omega) (by omega)
      rw [hpl, Nat.add_sub_cancel' (by omega : i ≤ l)] at this
      exact this hJl
    · rw [show i + (p.length - 1) + k - i = p.length - 1 + k by omega]
      exact kmers_window_eq_of_getElem (by omega) hi hpl
  · rintro ⟨s, i, j, ⟨hs, hi, hJi⟩, ⟨-, hj, hJj⟩, hij, hcons, rfl⟩
    rw [show j + k - i = (j - i) + k by omega, kmers_window (by omega)]
    refine isMaximal_of_window hs (by omega) (by omega) (by simpa using hJi)
      (by rw [Nat.add_sub_cancel' hij.le]; exact hJj) fun l hl0 hl hJl => ?_
    exact hcons (i + l) (by omega) (by omega) ⟨hs, by omega, hJl⟩

theorem compactedVertices_eq :
    compactedVertices S k = ↑(positionVertices k (junctionPositions S k)) := by
  ext v
  simp only [compactedVertices, Set.mem_ofPred_eq, Finset.mem_coe, positionVertices,
    Finset.mem_image]
  constructor
  · rintro ⟨hv, hnot⟩
    obtain ⟨s, hs, i, hi, rfl⟩ := mem_vertices.mp hv
    by_cases hJ : IsJunction S k ((s.drop i).take k)
    · exact ⟨(s, i), mem_junctionPositions.mpr ⟨hs, hi, hJ⟩, rfl⟩
    · exfalso
      obtain ⟨hi0, hik⟩ := bounds_of_not_isSentinel (degrees_of_not_isJunction hJ).2.2 hs hi rfl
      set A := (Finset.range i).filter fun l => IsJunction S k ((s.drop l).take k) with hA
      set B := (Finset.Ioc i (s.length - k)).filter fun l => IsJunction S k ((s.drop l).take k)
        with hB
      have hA0 : 0 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi0,
        isJunction_of_isSentinel (isSentinel_iff.mpr ⟨s, hs, 0, by omega, Or.inl rfl, rfl⟩)⟩
      have hBn : s.length - k ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩,
        isJunction_of_isSentinel (isSentinel_iff.mpr ⟨s, hs, s.length - k, by omega,
          Or.inr (by omega), rfl⟩)⟩
      have hAne : A.Nonempty := ⟨0, hA0⟩
      have hBne : B.Nonempty := ⟨_, hBn⟩
      set a := A.max' hAne with ha
      set b := B.min' hBne with hb
      obtain ⟨ha1, haJ⟩ := Finset.mem_filter.mp (Finset.max'_mem A hAne)
      obtain ⟨hb1, hbJ⟩ := Finset.mem_filter.mp (Finset.min'_mem B hBne)
      rw [Finset.mem_range] at ha1
      rw [Finset.mem_Ioc] at hb1
      have hpath := isMaximal_of_window (S := S) (k := k) (i := a) (m := b - a) hs (by omega)
        (by omega)
        (by simpa using haJ) (by rw [Nat.add_sub_cancel' (by omega)]; exact hbJ) ?_
      · apply hnot _ hpath
        rw [mem_tail_dropLast_iff]
        have hl1 : i - a + 1 < ((List.range (b - a + 1)).map fun l =>
            (s.drop (a + l)).take k).length := by
          simp only [List.length_map, List.length_range]
          omega
        refine ⟨i - a, by omega, hl1, ?_⟩
        simp only [List.getElem_map, List.getElem_range]
        rw [Nat.add_sub_cancel' (by omega)]
      · intro l hl0 hl hJl
        rcases lt_trichotomy (a + l) i with h | h | h
        · have : a + l ≤ a :=
            Finset.le_max' A _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, hJl⟩)
          omega
        · exact hJ (h ▸ hJl)
        · have : b ≤ a + l :=
            Finset.min'_le B _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h, by omega⟩, hJl⟩)
          omega
  · rintro ⟨⟨s, i⟩, hmem, rfl⟩
    obtain ⟨hs, hi, hJ⟩ := mem_junctionPositions.mp hmem
    exact ⟨mem_vertices.mpr ⟨s, hs, i, hi, rfl⟩, fun p hp hin => hp.1.2 _ hin hJ⟩

end Paths

section TwoPass

variable [DecidableEq α]

-- The `(k + 1)`-mers of the strings of `S`: the edges of `G(S, k)` as words, which the first
-- pass stores.
def edgeWords (S : Finset (List α)) (k : ℕ) : Finset (List α) :=
  S.biUnion fun s => (kmers (k + 1) s).toFinset

-- The word asked by a query at a vertex `v`: `Sum.inl c` asks for the incoming `(k + 1)`-mer
-- `c :: v`, and `Sum.inr c` for the outgoing `(k + 1)`-mer `v ++ [c]`.
def queryWord (v : List α) : α ⊕ α → List α
  | .inl c => c :: v
  | .inr c => v ++ [c]

-- The positions `(s, i)` of the `k`-mers of the strings `s` of `S`.
def positions (S : Finset (List α)) (k : ℕ) : Finset (List α × ℕ) :=
  S.biUnion fun s => (Finset.range (kmers k s).length).image (Prod.mk s)

-- The vertices of `G(S, k)` that are not junctions (the source's links).
def links (S : Finset (List α)) (k : ℕ) : Finset (List α) :=
  (vertices S k).filter fun v => ¬IsJunction S k v

-- The answers of an exact table of the `(k + 1)`-mers of `S`.
def exactAnswers (S : Finset (List α)) (k : ℕ) (v : List α) (x : α ⊕ α) : Bool :=
  decide (queryWord v x ∈ edgeWords S k)

variable [Fintype α]

-- The degree test of Filter-Junctions (TwoPaCo, Algorithm 1, lines 8 to 17): given answers `a`
-- to the eight queries at `v`, `v` stays marked when it is a sentinel or the number of letters
-- answered `true` on its incoming side or on its outgoing side differs from `1`.
def StaysMarked (S : Finset (List α)) (k : ℕ) (a : α ⊕ α → Bool) (v : List α) : Prop :=
  IsSentinel S k v ∨ (Finset.univ.filter fun c => a (.inl c) = true).card ≠ 1 ∨
    (Finset.univ.filter fun c => a (.inr c) = true).card ≠ 1

instance (S : Finset (List α)) (k : ℕ) (a : α ⊕ α → Bool) : DecidablePred (StaysMarked S k a) :=
  fun v => by
    unfold StaysMarked
    infer_instance

/-- **TwoPaCo's Filter-Junctions.** For a finite alphabet, a finite set `S` of strings, `k : ℕ`,
answers `ans v x` to the queries at each vertex `v` (`x = Sum.inl c` asks whether `c :: v` is
stored, `x = Sum.inr c` whether `v ++ [c]` is) and a finite set `C` of candidate positions, the
positions `(s, i)` of `C` whose `k`-mer `v = (s.drop i).take k` stays marked: `v` is a sentinel
(the first or the last `k`-mer of a string of `S`), or the number of letters `c` answered `true`
on the incoming side, or on the outgoing side, differs from `1`. The first pass runs it on all
positions with a Bloom filter's answers, the second pass on the output of the first with an exact
table's.

Source: I. Minkin, S. Pham and P. Medvedev, *TwoPaCo: an efficient algorithm to build the
compacted de Bruijn graph from many complete genomes*, Bioinformatics 33(24) (2017) 4024–4032,
arXiv:1602.05856, Section 4, Algorithms 1 and 2 (the set data structure there is given here by its
answers to the queries). -/
def filterJunctions (S : Finset (List α)) (k : ℕ) (ans : List α → α ⊕ α → Bool)
    (C : Finset (List α × ℕ)) : Finset (List α × ℕ) :=
  C.filter fun x => StaysMarked S k (ans ((x.1.drop x.2).take k)) ((x.1.drop x.2).take k)

-- The links that stay marked with the answers `ans v`: the false-positive junctions of a first
-- pass with these answers.
def falseJunctions (S : Finset (List α)) (k : ℕ) (ans : List α → α ⊕ α → Bool) :
    Finset (List α) :=
  (links S k).filter fun v => StaysMarked S k (ans v) v

end TwoPass

section TwoPassProofs

variable [DecidableEq α] {S : Finset (List α)} {k : ℕ}

theorem mem_edges_iff_edgeWords {u v : List α} :
    (u, v) ∈ edges S k ↔ ∃ w ∈ edgeWords S k, w.dropLast = u ∧ w.tail = v := by
  simp only [edges, edgeWords, Finset.mem_biUnion, List.mem_toFinset, deBruijnEdges,
    List.mem_map, kmerEdge, Prod.mk.injEq]
  constructor
  · rintro ⟨s, hs, w, hw, hu, hv⟩
    exact ⟨w, ⟨s, hs, hw⟩, hu, hv⟩
  · rintro ⟨w, ⟨s, hs, hw⟩, hu, hv⟩
    exact ⟨s, hs, w, hw, hu, hv⟩

-- An edge of `G(S, k)` is an edge of the node-centric de Bruijn graph of its vertices
-- (`CompactedDeBruijn.deBruijnAdj`), which also joins `k`-mers that overlap in `k - 1` letters
-- without forming a `(k + 1)`-mer of a string of `S`.
theorem deBruijnAdj_of_mem_edges {u v : List α} (h : (u, v) ∈ edges S k) :
    CompactedDeBruijn.deBruijnAdj (vertices S k) u v := by
  refine ⟨mem_vertices_of_mem_edges_left h, mem_vertices_of_mem_edges_right h, ?_⟩
  obtain ⟨w, -, hu, hv⟩ := mem_edges_iff_edgeWords.mp h
  simp only [kmerEdge]
  rw [← hu, ← hv, List.tail_dropLast]

theorem mem_positions {s : List α} {i : ℕ} :
    (s, i) ∈ positions S k ↔ s ∈ S ∧ i + k ≤ s.length := by
  simp only [positions, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, length_kmers,
    Prod.mk.injEq]
  constructor
  · rintro ⟨s', hs', i', hi', rfl, rfl⟩
    exact ⟨hs', by omega⟩
  · rintro ⟨hs, hi⟩
    exact ⟨s, hs, i, by omega, rfl, rfl⟩

-- For a vertex `v`, the incoming edges correspond to the letters `c` such that `c :: v` is a
-- `(k + 1)`-mer of `S`.
theorem inDeg_eq_card [Fintype α] (hk : 1 ≤ k) {v : List α} (hv : v.length = k) :
    inDeg S k v = (Finset.univ.filter fun c => c :: v ∈ edgeWords S k).card := by
  have hne : v ≠ [] := by
    intro h
    simp [h] at hv
    omega
  unfold inDeg
  rw [← Finset.card_image_of_injective _ (f := fun c => (c :: v.dropLast, v))
    (by intro c c' h; simpa using h)]
  congr 1
  ext ⟨u, v'⟩
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨he, rfl⟩
    obtain ⟨w, hw, hwu, hwv⟩ := mem_edges_iff_edgeWords.mp he
    cases w with
    | nil =>
      simp only [List.tail_nil] at hwv
      exact absurd hwv.symm hne
    | cons c w =>
      simp only [List.tail_cons] at hwv
      subst hwv
      refine ⟨c, hw, ?_, rfl⟩
      rw [← hwu, List.dropLast_cons_of_ne_nil hne]
  · rintro ⟨c, hc, rfl, rfl⟩
    refine ⟨mem_edges_iff_edgeWords.mpr ⟨c :: v, hc, ?_, rfl⟩, rfl⟩
    rw [List.dropLast_cons_of_ne_nil hne]

-- For a vertex `v`, the outgoing edges correspond to the letters `c` such that `v ++ [c]` is a
-- `(k + 1)`-mer of `S`.
theorem outDeg_eq_card [Fintype α] (hk : 1 ≤ k) {v : List α} (hv : v.length = k) :
    outDeg S k v = (Finset.univ.filter fun c => v ++ [c] ∈ edgeWords S k).card := by
  have hne : v ≠ [] := by
    intro h
    simp [h] at hv
    omega
  unfold outDeg
  rw [← Finset.card_image_of_injective _ (f := fun c : α => (v, v.tail ++ [c]))
    (by intro c c' h; simpa using List.append_cancel_left (Prod.mk.inj h).2)]
  congr 1
  ext ⟨u', w'⟩
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨he, rfl⟩
    obtain ⟨w, hw, hwu, hwv⟩ := mem_edges_iff_edgeWords.mp he
    have hw0 : w ≠ [] := by
      intro h
      rw [h] at hwu
      exact hne hwu.symm
    obtain ⟨c, hc⟩ : ∃ c, w = w.dropLast ++ [c] :=
      ⟨w.getLast hw0, (List.dropLast_append_getLast hw0).symm⟩
    rw [hwu] at hc
    subst hc
    refine ⟨c, hw, rfl, ?_⟩
    rw [← hwv, List.tail_append_of_ne_nil hne]
  · rintro ⟨c, hc, rfl, rfl⟩
    refine ⟨mem_edges_iff_edgeWords.mpr ⟨v ++ [c], hc, List.dropLast_concat, ?_⟩, rfl⟩
    rw [List.tail_append_of_ne_nil hne]

-- A vertex that is no sentinel has an incoming and an outgoing edge.
theorem one_le_degrees {v : List α} (hv : v ∈ vertices S k) (hs : ¬IsSentinel S k v) :
    1 ≤ inDeg S k v ∧ 1 ≤ outDeg S k v := by
  obtain ⟨s, hsS, i, hi, rfl⟩ := mem_vertices.mp hv
  obtain ⟨hi0, hik⟩ := bounds_of_not_isSentinel hs hsS hi rfl
  constructor
  · apply Finset.card_pos.mpr
    refine ⟨((s.drop (i - 1)).take k, (s.drop i).take k), Finset.mem_filter.mpr ⟨?_, rfl⟩⟩
    exact mem_edges.mpr ⟨s, hsS, i - 1, by omega, rfl, by rw [Nat.sub_add_cancel hi0]⟩
  · apply Finset.card_pos.mpr
    refine ⟨((s.drop i).take k, (s.drop (i + 1)).take k), Finset.mem_filter.mpr ⟨?_, rfl⟩⟩
    exact mem_edges.mpr ⟨s, hsS, i, by omega, rfl, rfl⟩

-- A link has exactly one incoming and one outgoing edge.
theorem degrees_of_mem_links {v : List α} (hv : v ∈ links S k) :
    inDeg S k v = 1 ∧ outDeg S k v = 1 := by
  obtain ⟨hvV, hnj⟩ := Finset.mem_filter.mp hv
  obtain ⟨hin, hout, hs⟩ := degrees_of_not_isJunction hnj
  obtain ⟨h1, h2⟩ := one_le_degrees hvV hs
  exact ⟨by omega, by omega⟩

theorem length_of_mem_vertices {v : List α} (hv : v ∈ vertices S k) : v.length = k := by
  obtain ⟨s, -, i, hi, rfl⟩ := mem_vertices.mp hv
  exact length_window hi

variable [Fintype α]

-- With an exact table, the reported in- and out-counts of a vertex are its degrees.
theorem card_exactAnswers (hk : 1 ≤ k) {v : List α} (hv : v.length = k) :
    (Finset.univ.filter fun c => exactAnswers S k v (.inl c) = true).card = inDeg S k v ∧
      (Finset.univ.filter fun c => exactAnswers S k v (.inr c) = true).card = outDeg S k v := by
  simp only [exactAnswers, queryWord]
  exact ⟨(inDeg_eq_card hk hv).symm, (outDeg_eq_card hk hv).symm⟩

-- A vertex of `G(S, k)` stays marked with an exact table iff it is a junction.
theorem staysMarked_exactAnswers_iff (hk : 1 ≤ k) {v : List α} (hv : v ∈ vertices S k) :
    StaysMarked S k (exactAnswers S k v) v ↔ IsJunction S k v := by
  obtain ⟨hin, hout⟩ := card_exactAnswers (S := S) hk (length_of_mem_vertices hv)
  unfold StaysMarked IsJunction
  rw [hin, hout]
  by_cases hs : IsSentinel S k v
  · simp only [hs, true_or, or_true]
  · obtain ⟨h1, h2⟩ := one_le_degrees hv hs
    simp only [hs, false_or, or_false]
    omega

-- With answers that have no false negatives, every junction stays marked.
theorem staysMarked_of_isJunction (hk : 1 ≤ k) {a : α ⊕ α → Bool} {v : List α}
    (hv : v ∈ vertices S k) (ha : ∀ x, queryWord v x ∈ edgeWords S k → a x = true)
    (hJ : IsJunction S k v) : StaysMarked S k a v := by
  have hlen := length_of_mem_vertices hv
  rcases hJ with h | h | h
  · right
    left
    rw [inDeg_eq_card hk hlen] at h
    have : (Finset.univ.filter fun c => c :: v ∈ edgeWords S k) ⊆
        Finset.univ.filter fun c => a (.inl c) = true := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact ha (.inl c) hc
    have := Finset.card_le_card this
    omega
  · right
    right
    rw [outDeg_eq_card hk hlen] at h
    have : (Finset.univ.filter fun c => v ++ [c] ∈ edgeWords S k) ⊆
        Finset.univ.filter fun c => a (.inr c) = true := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact ha (.inr c) hc
    have := Finset.card_le_card this
    omega
  · exact Or.inl h

omit [Fintype α] in
theorem window_mem_vertices {s : List α} {i : ℕ} (hx : (s, i) ∈ positions S k) :
    (s.drop i).take k ∈ vertices S k := by
  obtain ⟨hs, hi⟩ := mem_positions.mp hx
  exact mem_vertices.mpr ⟨s, hs, i, hi, rfl⟩

-- The first pass keeps every junction position when its answers have no false negatives.
theorem junctionPositions_subset_filterJunctions (hk : 1 ≤ k) {ans : List α → α ⊕ α → Bool}
    (hsound : ∀ v x, queryWord v x ∈ edgeWords S k → ans v x = true) :
    junctionPositions S k ⊆ filterJunctions S k ans (positions S k) := by
  rintro ⟨s, i⟩ hx
  obtain ⟨hs, hi, hJ⟩ := mem_junctionPositions.mp hx
  have hp : (s, i) ∈ positions S k := mem_positions.mpr ⟨hs, hi⟩
  exact Finset.mem_filter.mpr ⟨hp, staysMarked_of_isJunction hk (window_mem_vertices hp)
    (hsound _) hJ⟩

-- The second pass, with an exact table, keeps exactly the junction positions of any set of
-- positions that contains them.
theorem filterJunctions_exactAnswers (hk : 1 ≤ k) {C : Finset (List α × ℕ)}
    (hJC : junctionPositions S k ⊆ C) (hC : C ⊆ positions S k) :
    filterJunctions S k (exactAnswers S k) C = junctionPositions S k := by
  ext ⟨s, i⟩
  simp only [filterJunctions, Finset.mem_filter]
  constructor
  · rintro ⟨hx, hm⟩
    obtain ⟨hs, hi⟩ := mem_positions.mp (hC hx)
    exact mem_junctionPositions.mpr ⟨hs, hi,
      (staysMarked_exactAnswers_iff hk (window_mem_vertices (hC hx))).mp hm⟩
  · intro hx
    obtain ⟨hs, hi, hJ⟩ := mem_junctionPositions.mp hx
    exact ⟨hJC hx, (staysMarked_exactAnswers_iff hk
      (window_mem_vertices (mem_positions.mpr ⟨hs, hi⟩))).mpr hJ⟩

end TwoPassProofs

section FalsePositives

open MeasureTheory ProbabilityTheory

variable [DecidableEq α] {S : Finset (List α)} {k : ℕ}

theorem length_of_mem_edgeWords {w : List α} (hw : w ∈ edgeWords S k) : w.length = k + 1 := by
  simp only [edgeWords, Finset.mem_biUnion, List.mem_toFinset, mem_kmers] at hw
  obtain ⟨s, -, i, hi, rfl⟩ := hw
  exact length_window hi

-- The first pass stores as many `(k + 1)`-mers as `G(S, k)` has edges.
theorem card_edgeWords (hk : 1 ≤ k) : (edgeWords S k).card = (edges S k).card := by
  have himage : edges S k = (edgeWords S k).image fun w => (w.dropLast, w.tail) := by
    ext ⟨u, v⟩
    simp only [mem_edges_iff_edgeWords, Finset.mem_image, Prod.mk.injEq]
  rw [himage, Finset.card_image_of_injOn]
  intro w hw w' hw' h
  simp only [Prod.mk.injEq] at h
  have hl := length_of_mem_edgeWords (Finset.mem_coe.mp hw)
  have hl' := length_of_mem_edgeWords (Finset.mem_coe.mp hw')
  have hd : w.dropLast ≠ [] := by
    intro hd
    have := congrArg List.length hd
    simp only [List.length_dropLast, List.length_nil] at this
    omega
  have hd' : w'.dropLast ≠ [] := h.1 ▸ hd
  have hw0 : w ≠ [] := fun h0 => by simp [h0] at hd
  have hw0' : w' ≠ [] := fun h0 => by simp [h0] at hd'
  rw [← List.cons_head_tail hw0, ← List.cons_head_tail hw0', ← List.head_dropLast hd,
    ← List.head_dropLast hd', h.2]
  congr 1
  simp only [h.1]

variable [Fintype α]

-- A link has three possible false incoming and three possible false outgoing edges.
theorem card_absent_queries (hk : 1 ≤ k) (hα : Fintype.card α = 4) {v : List α}
    (hv : v ∈ links S k) :
    (Finset.univ.filter fun c => c :: v ∉ edgeWords S k).card = 3 ∧
      (Finset.univ.filter fun c => v ++ [c] ∉ edgeWords S k).card = 3 := by
  obtain ⟨hin, hout⟩ := degrees_of_mem_links hv
  have hlen := length_of_mem_vertices (Finset.mem_filter.mp hv).1
  rw [inDeg_eq_card hk hlen] at hin
  rw [outDeg_eq_card hk hlen] at hout
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun c => c :: v ∈ edgeWords S k)
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun c => v ++ [c] ∈ edgeWords S k)
  rw [Finset.card_univ, hα] at h1 h2
  omega

theorem card_absent (hk : 1 ≤ k) (hα : Fintype.card α = 4) {v : List α} (hv : v ∈ links S k) :
    (Finset.univ.filter fun x => queryWord v x ∉ edgeWords S k).card = 6 := by
  obtain ⟨h1, h2⟩ := card_absent_queries hk hα hv
  have : (Finset.univ.filter fun x => queryWord v x ∉ edgeWords S k).card =
      (Finset.univ.filter fun c => c :: v ∉ edgeWords S k).card +
        (Finset.univ.filter fun c => v ++ [c] ∉ edgeWords S k).card := by
    rw [Finset.card_filter, Fintype.sum_sum_type, Finset.card_filter, Finset.card_filter]
    rfl
  omega

-- With answers that have no false negatives, a link stays marked unless every query for a
-- `(k + 1)`-mer that is not stored is answered `false`.
theorem not_staysMarked_iff (hk : 1 ≤ k) {a : α ⊕ α → Bool} {v : List α} (hv : v ∈ links S k)
    (ha : ∀ x, queryWord v x ∈ edgeWords S k → a x = true) :
    ¬StaysMarked S k a v ↔ ∀ x, queryWord v x ∉ edgeWords S k → a x = false := by
  obtain ⟨hin, hout⟩ := degrees_of_mem_links hv
  have hvV := (Finset.mem_filter.mp hv).1
  have hs := (degrees_of_not_isJunction (Finset.mem_filter.mp hv).2).2.2
  have hlen := length_of_mem_vertices hvV
  rw [inDeg_eq_card hk hlen] at hin
  rw [outDeg_eq_card hk hlen] at hout
  have key : ∀ (P Y : Finset α), P.card = 1 → P ⊆ Y → (Y.card = 1 ↔ Y ⊆ P) := by
    intro P Y hP hPY
    constructor
    · intro hY
      rw [Finset.eq_of_subset_of_card_le hPY (by omega)]
    · intro hYP
      rw [Finset.Subset.antisymm hYP hPY, hP]
  unfold StaysMarked
  simp only [hs, false_or, not_or, not_not]
  rw [key _ _ hin (fun c hc => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact ha (.inl c) hc),
    key _ _ hout (fun c hc => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact ha (.inr c) hc)]
  constructor
  · rintro ⟨h1, h2⟩ x hx
    cases x with
    | inl c =>
      by_contra hc
      have := h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ c, by simpa using hc⟩)
      exact hx (Finset.mem_filter.mp this).2
    | inr c =>
      by_contra hc
      have := h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ c, by simpa using hc⟩)
      exact hx (Finset.mem_filter.mp this).2
  · intro h
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      by_contra hn
      have := h (.inl c) hn
      simp [hc] at this
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      by_contra hn
      have := h (.inr c) hn
      simp [hc] at this

-- Under the independence model, a link stays marked with probability `1 - (1 - q) ^ 6`.
theorem measureReal_staysMarked (hk : 1 ≤ k) (hα : Fintype.card α = 4) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ans : Ω → List α → α ⊕ α → Bool} (hmeas : ∀ v x, Measurable fun ω => ans ω v x)
    (hsound : ∀ ω v x, queryWord v x ∈ edgeWords S k → ans ω v x = true)
    {v : List α} (hv : v ∈ links S k)
    (hrate : ∀ x, queryWord v x ∉ edgeWords S k → μ {ω | ans ω v x = true} = ENNReal.ofReal q)
    (hindep : iIndepFun (fun x ω => ans ω v x) μ) :
    MeasurableSet {ω | StaysMarked S k (ans ω v) v} ∧
      μ.real {ω | StaysMarked S k (ans ω v) v} = 1 - (1 - q) ^ 6 := by
  set A := Finset.univ.filter fun x => queryWord v x ∉ edgeWords S k with hA
  have hcard : A.card = 6 := card_absent hk hα hv
  have hset : {ω | StaysMarked S k (ans ω v) v} =
      (⋂ x ∈ A, (fun ω => ans ω v x) ⁻¹' {false})ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, hA, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← not_iff_not, not_not, not_staysMarked_iff hk hv (hsound ω v)]
  have hmeasI : MeasurableSet (⋂ x ∈ A, (fun ω => ans ω v x) ⁻¹' {false}) :=
    Finset.measurableSet_biInter A fun x _ => hmeas v x (measurableSet_singleton false)
  have hfalse : ∀ x ∈ A, μ ((fun ω => ans ω v x) ⁻¹' {false}) = ENNReal.ofReal (1 - q) := by
    intro x hx
    have hc : (fun ω => ans ω v x) ⁻¹' {false} = {ω | ans ω v x = true}ᶜ := by
      ext ω
      simp
    have hmt : MeasurableSet {ω | ans ω v x = true} := hmeas v x (measurableSet_singleton true)
    rw [hc, prob_compl_eq_one_sub hmt,
      hrate x (Finset.mem_filter.mp hx).2, ENNReal.ofReal_sub _ hq0, ENNReal.ofReal_one]
  have hprod : μ (⋂ x ∈ A, (fun ω => ans ω v x) ⁻¹' {false}) = ENNReal.ofReal ((1 - q) ^ 6) := by
    rw [hindep.measure_inter_preimage_eq_mul A (sets := fun _ => {false})
      (fun x _ => measurableSet_singleton false), Finset.prod_congr rfl hfalse,
      Finset.prod_const, hcard, ENNReal.ofReal_pow (by linarith)]
  refine ⟨by rw [hset]; exact hmeasI.compl, ?_⟩
  rw [hset, measureReal_compl hmeasI, probReal_univ, measureReal_def, hprod,
    ENNReal.toReal_ofReal (by positivity)]

-- The expected number of false-positive junctions is `L (1 - (1 - q) ^ 6)`.
theorem integral_card_falseJunctions (hk : 1 ≤ k) (hα : Fintype.card α = 4) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ans : Ω → List α → α ⊕ α → Bool}
    (hmeas : ∀ v x, Measurable fun ω => ans ω v x)
    (hsound : ∀ ω v x, queryWord v x ∈ edgeWords S k → ans ω v x = true)
    (hrate : ∀ v ∈ links S k, ∀ x, queryWord v x ∉ edgeWords S k →
      μ {ω | ans ω v x = true} = ENNReal.ofReal q)
    (hindep : ∀ v ∈ links S k, iIndepFun (fun x ω => ans ω v x) μ) :
    ∫ ω, ((falseJunctions S k (ans ω)).card : ℝ) ∂μ = (links S k).card * (1 - (1 - q) ^ 6) := by
  have hm := fun v hv => measureReal_staysMarked hk hα hq0 hq1 hmeas hsound hv (hrate v hv)
    (hindep v hv)
  have hfun : (fun ω => ((falseJunctions S k (ans ω)).card : ℝ)) =
      fun ω => ∑ v ∈ links S k, {ω | StaysMarked S k (ans ω v) v}.indicator 1 ω := by
    funext ω
    rw [falseJunctions, Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [Set.indicator_apply]
  have hint : ∀ v ∈ links S k, Integrable
      (fun ω => {ω | StaysMarked S k (ans ω v) v}.indicator (1 : Ω → ℝ) ω) μ :=
    fun v hv => (integrable_const (1 : ℝ)).indicator (hm v hv).1
  rw [hfun, integral_finsetSum _ hint,
    Finset.sum_congr rfl fun v hv => integral_indicator_one (hm v hv).1,
    Finset.sum_congr rfl fun v hv => (hm v hv).2, Finset.sum_const, nsmul_eq_mul]

end FalsePositives


section Main

open MeasureTheory ProbabilityTheory Cslib.Algorithms.Lean.BloomFilter

universe u

variable [DecidableEq α]

/-- **Junction positions determine the compacted de Bruijn graph.** Let `S` be a finite set of
strings over a finite alphabet and `1 ≤ k`, and let `G(S, k)` be the de Bruijn graph of `S`
(`vertices`, `edges`), with `E` edges.

1. (Observation 1.) The `k`-mer walk `t ↦ kmers k t` is a bijection from the junction-flanked
   substrings of the strings of `S` (`IsJunctionFlanked`: at least `k + 1` letters, first and last
   `k`-mer junctions, the others not) onto the maximal non-branching paths of `G(S, k)`
   (`IsMaximalNonBranchingPath`). For a single string `s`, take `S = {s}`.
2. The compacted graph is determined by the junction positions `J(S, k)` (`junctionPositions`):
   its vertices (`compactedVertices`) are the `k`-mers at the positions of `J(S, k)`
   (`positionVertices`), and its edges (`compactedEdges`) are the `k`-mer walks of the substrings
   between consecutive positions of `J(S, k)` in a string (`positionEdges`).
3. (Two passes.) Let `ans v x` answer the queries at each vertex `v` for the words
   `queryWord v x`, `c :: v` and `v ++ [c]`, with `true` for each `(k + 1)`-mer of a string of `S`
   (no false negatives, as a Bloom filter that stores them). The first pass, `filterJunctions`
   with these answers on all positions, keeps every junction position, and the second pass,
   `filterJunctions` with the exact answers `exactAnswers` on the output of the first, keeps
   exactly the junction positions.
4. The `(k + 1)`-mers of the strings of `S`, which the first pass stores, are `E` in number.
5. (False junctions.) For a four-letter alphabet, every vertex `v` of `G(S, k)` that is no
   junction (a link, `links`) has one incoming and one outgoing edge, and exactly three letters
   `c` for which `c :: v`, and three for which `v ++ [c]`, is no `(k + 1)`-mer of a string of `S`.
   For natural numbers `b` and `h`, `q = expApprox b E h` is `(1 - exp (-(h E / b))) ^ h`, with
   `x / 0 = 0`: the exponential approximation of the false-positive rate of a Bloom filter with
   `b` bits, `h` hash functions and `E` stored elements. Let random answers `ans ω v x` on a
   probability space be measurable, answer `true` for each `(k + 1)`-mer of a string of `S`,
   answer each query of a link for a word that is no such `(k + 1)`-mer `true` with probability
   `q`, and be independent across the eight queries of each link. Then the expected number of
   links that stay marked with the answers `ans ω v` (the false-positive junctions of the first
   pass, `falseJunctions`) is `L (1 - (1 - q) ^ 6)`, where `L` is the number of links.

Source: I. Minkin, S. Pham and P. Medvedev, *TwoPaCo: an efficient algorithm to build the
compacted de Bruijn graph from many complete genomes*, Bioinformatics 33(24) (2017) 4024–4032,
arXiv:1602.05856: Section 3 (Observation 1, stated there for one string, without the bounds of at
least `k + 1` letters on `T` and at least one edge on `P`, and without `1 ≤ k`; and the graph
implied by the junction positions), Section 4 (Algorithms 1 and 2, with the set data structure
given by its answers) and Section 7 (the expected number of false-positive junctions, under the
independence assumption made there). -/
theorem junctionPositions_determine_compacted [Fintype α] (S : Finset (List α)) {k : ℕ}
    (hk : 1 ≤ k) :
    Set.BijOn (kmers k) {t | IsJunctionFlanked S k t} {p | IsMaximalNonBranchingPath S k p} ∧
      compactedVertices S k = ↑(positionVertices k (junctionPositions S k)) ∧
      compactedEdges S k = ↑(positionEdges k (junctionPositions S k)) ∧
      (∀ ans : List α → α ⊕ α → Bool,
        (∀ v x, queryWord v x ∈ edgeWords S k → ans v x = true) →
        junctionPositions S k ⊆ filterJunctions S k ans (positions S k) ∧
          filterJunctions S k (exactAnswers S k) (filterJunctions S k ans (positions S k)) =
            junctionPositions S k) ∧
      (edgeWords S k).card = (edges S k).card ∧
      (Fintype.card α = 4 →
        (∀ v ∈ links S k, inDeg S k v = 1 ∧ outDeg S k v = 1 ∧
          (Finset.univ.filter fun c => c :: v ∉ edgeWords S k).card = 3 ∧
          (Finset.univ.filter fun c => v ++ [c] ∉ edgeWords S k).card = 3) ∧
        ∀ b h : ℕ, expApprox b (edges S k).card h =
            (1 - Real.exp (-(h * (edges S k).card / b))) ^ h ∧
          ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
            (ans : Ω → List α → α ⊕ α → Bool),
            (∀ v x, Measurable fun ω => ans ω v x) →
            (∀ ω v x, queryWord v x ∈ edgeWords S k → ans ω v x = true) →
            (∀ v ∈ links S k, ∀ x, queryWord v x ∉ edgeWords S k →
              μ {ω | ans ω v x = true} = ENNReal.ofReal (expApprox b (edges S k).card h)) →
            (∀ v ∈ links S k, iIndepFun (fun x ω => ans ω v x) μ) →
            ∫ ω, ((falseJunctions S k (ans ω)).card : ℝ) ∂μ =
              (links S k).card * (1 - (1 - expApprox b (edges S k).card h) ^ 6)) := by
  refine ⟨bijOn_kmers hk, compactedVertices_eq, compactedEdges_eq, fun ans hsound =>
    ⟨junctionPositions_subset_filterJunctions hk hsound, filterJunctions_exactAnswers hk
      (junctionPositions_subset_filterJunctions hk hsound) (Finset.filter_subset _ _)⟩,
    card_edgeWords hk, fun hα => ⟨fun v hv => ?_, fun b h => ⟨expApprox_natCast_eq _ _ _,
      fun μ _ ans hmeas hsound hrate hindep => ?_⟩⟩⟩
  · obtain ⟨hin, hout⟩ := degrees_of_mem_links hv
    obtain ⟨h3, h3'⟩ := card_absent_queries hk hα hv
    exact ⟨hin, hout, h3, h3'⟩
  · obtain ⟨hq0, hq1⟩ := expApprox_nonneg_le_one (Nat.cast_nonneg h) b (edges S k).card
    exact integral_card_falseJunctions hk hα hq0 hq1 hmeas hsound hrate hindep

end Main

end Cslib.Bioinformatics.Assembly.DeBruijnJunctions
