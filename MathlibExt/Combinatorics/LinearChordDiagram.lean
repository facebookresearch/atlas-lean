/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RandomChordCrossings
public import MathlibExt.Combinatorics.SimpleGraph.ForestAdjMatrixRank
public import Mathlib.Algebra.Field.ZMod

/-!
# Genus and vertex cover number of linear chord diagrams

An RNA secondary structure on a linear backbone is a linear chord diagram: a set of chords
`(ℓ, r)` with `ℓ < r` and distinct endpoints. Two chords with `ℓ₁ < ℓ₂` cross when
`ℓ₁ < ℓ₂ < r₁ < r₂`, and the intersection graph has the chords as vertices and an edge for each
crossing pair. The genus of the diagram is half the rank over `ℤ/2` of the adjacency matrix of
its intersection graph (Moran, *J. Combin. Theory Ser. A* 37(3) (1984) 239–247).

The intersection graph is the crossing graph
`MathlibExt.Combinatorics.RandomChordCrossings.crossingGraph` of the chords, each chord read as a
`MathlibExt.Combinatorics.RandomChordCrossings.Chord ℕ`.

`MetaMathlibExt.PartialChordDiagram`, in
`MathlibExt/Combinatorics/Enumerative/TopologicalChordDiagrams.lean`, encodes partial chord
diagrams differently: as an involution of the vertices `Fin n`, whose fixed points are unpaired,
with a topological genus `MetaMathlibExt.PartialChordDiagram.genus` read off Euler's formula for
the diagram's fatgraph. A `LinearChordDiagram` is instead a finite set of chords with endpoints
anywhere in `ℕ`, and its genus is defined from the rank of the adjacency matrix of its
intersection graph. Moran (1984) relates the two genera; no lemma here connects the two
encodings.

## Main definitions

* `LinearChordDiagram`: a finite set of chords on `ℕ` with distinct endpoints.
* `LinearChordDiagram.chord`: the chords of a diagram, as chords on `ℕ`.
* `LinearChordDiagram.genus`: half the `ℤ/2`-rank of the adjacency matrix of the intersection
  graph.

## Main results

* `LinearChordDiagram.genus_eq_vertexCoverNum_of_isAcyclic`: if the intersection graph of a
  linear chord diagram is acyclic, its genus equals the vertex cover number of the intersection
  graph (Ibrahim and Moore, arXiv:2512.19939, Theorem 2.6).

The proof is `SimpleGraph.IsAcyclic.rank_adjMatrix` over `ZMod 2`.

## References

* R. Ibrahim and A. H. Moore, *Methods for analyzing RNA pseudoknots via chord diagrams and
  intersection graphs*, arXiv:2512.19939, Section 2.1 (Definitions 2.1 and 2.5, Theorem 2.6).
* G. Moran, *Chords in a circle and linear algebra over GF(2)*, J. Combin. Theory Ser. A 37(3)
  (1984) 239–247.
-/

@[expose] public section

open MathlibExt.Combinatorics.RandomChordCrossings

/-- **Linear chord diagram** (Ibrahim and Moore, arXiv:2512.19939, Section 2.1). A finite set of
chords $c = (\ell, r)$ on the line $\mathbb{N}$, each with $\ell < r$, no two of which share an
endpoint. -/
structure LinearChordDiagram where
  /-- The chords `(ℓ, r)`, by left and right endpoint. -/
  chords : Finset (ℕ × ℕ)
  /-- The left endpoint of a chord lies before its right endpoint. -/
  fst_lt_snd : ∀ c ∈ chords, c.1 < c.2
  /-- Distinct chords share no endpoint. -/
  endpoints_ne : ∀ c ∈ chords, ∀ d ∈ chords, c ≠ d →
    c.1 ≠ d.1 ∧ c.1 ≠ d.2 ∧ c.2 ≠ d.1 ∧ c.2 ≠ d.2

namespace LinearChordDiagram

variable (D : LinearChordDiagram)

/-- **Chords of a linear chord diagram.** Each chord $(\ell, r)$ of a linear chord diagram $D$,
read as the chord on $\mathbb{N}$ with left endpoint $\ell$ and right endpoint $r$. Two chords of
$D$ are adjacent in the crossing graph `crossingGraph D.chord`, the intersection graph of $D$
(Ibrahim and Moore, arXiv:2512.19939, Section 2.1), exactly when they cross:
$\ell_1 < \ell_2 < r_1 < r_2$ or $\ell_2 < \ell_1 < r_2 < r_1$ (Definition 2.1(a)). -/
def chord (c : D.chords) : Chord ℕ :=
  ⟨c.1.1, c.1.2, D.fst_lt_snd c.1 c.2⟩

/-- **Genus of a linear chord diagram** (Moran, *J. Combin. Theory Ser. A* 37(3) (1984)
239–247; Ibrahim and Moore, arXiv:2512.19939, Definition 2.5). Half the rank over $\mathbb{Z}/2$
of the adjacency matrix of the intersection graph $G$ of $D$ (the crossing graph of its chords,
`crossingGraph D.chord`),
$\gamma(D) = \tfrac12 \operatorname{rank}_{\mathbb{Z}/2} \operatorname{Adj}(G)$, where the
division is that of `ℕ`. When $G$ is acyclic, the rank is $2\beta(G)$, twice the vertex cover
number of $G$ (`SimpleGraph.IsAcyclic.rank_adjMatrix`), so the division is exact and
$\gamma(D) = \beta(G)$ (`genus_eq_vertexCoverNum_of_isAcyclic`). -/
noncomputable def genus : ℕ :=
  ((crossingGraph D.chord).adjMatrix (ZMod 2)).rank / 2

/-- **Genus equals vertex cover number for acyclic intersection graphs** (Ibrahim and Moore,
arXiv:2512.19939, Theorem 2.6). For every linear chord diagram $D$ whose intersection graph $G$
(the crossing graph of its chords, `crossingGraph D.chord`) is acyclic (a forest), the genus
$\gamma(D) = \tfrac12 \operatorname{rank}_{\mathbb{Z}/2} \operatorname{Adj}(G)$ equals the vertex
cover number $\beta(G)$, the least number of chords meeting every crossing pair. -/
theorem genus_eq_vertexCoverNum_of_isAcyclic (h : (crossingGraph D.chord).IsAcyclic) :
    (D.genus : ℕ∞) = (crossingGraph D.chord).vertexCoverNum := by
  have hrank := h.rank_adjMatrix (K := ZMod 2)
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1
    (SimpleGraph.vertexCoverNum_ne_top_of_finite (G := crossingGraph D.chord))
  rw [← hb] at hrank ⊢
  have hr : ((crossingGraph D.chord).adjMatrix (ZMod 2)).rank = 2 * b := by
    exact_mod_cast hrank
  simp [genus, hr]

end LinearChordDiagram
