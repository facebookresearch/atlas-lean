/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat

/-!
# Benzenoid systems and fullerene graphs

Shared combinatorial definitions for the statements on benzenoids, fullerenes and aromatic
sextets.

## i. The hexagonal lattice

The regular hexagonal lattice, drawn so that one third of its edges are vertical, is encoded
on `ℤ × ℤ` in brick-wall coordinates. The point `(i, j)` is joined to `(i + 1, j)` (a slanted
edge of the drawing) and, when `i + j` is even, to `(i, j + 1)` (a vertical edge). With unit
slanted rise and vertical edges of length `2`, the height of `(i, j)` in the drawing is
`hexHeight (i, j) = 3 j + 1` if `i + j` is even and `3 j` otherwise, and the abscissa is a
positive multiple of `i`, so "from left to right" means increasing `i`. The two colour classes
of the bipartite lattice are `i + j` even (black: the lower end of a vertical edge, whose
slanted neighbours lie below it) and `i + j` odd (white).

## ii. Hexagons and benzenoid systems

The hexagon with label `s = (a, b)` has lower-left corner `(2 a - b, b)` and the six vertices
`(2 a - b + x, b + y)` with `x ∈ {0, 1, 2}`, `y ∈ {0, 1}`. Two hexagons share an edge exactly
when their labels differ by `±(1, 0)`, `±(0, 1)` or `±(1, 1)` (`hexagonGraph`, the dual
triangular lattice), and any two hexagons sharing a vertex share an edge. A benzenoid system
(the vertices and edges of the lattice on or inside a lattice cycle) is encoded by its finite
set of hexagons, required to be connected in `hexagonGraph` and to have connected complement
(no holes); its graph is the union of the six-cycles of its hexagons. Two vertices of a
benzenoid system may be adjacent in the lattice without the edge belonging to the system
(across a narrow fjord), so the graph is not the induced subgraph.

## iii. Fullerene graphs

A cubic polyhedron is a `3`-connected cubic graph with a set of induced facial cycles such that
every edge lies in exactly two faces and Euler's relation `V - E + F = 2` holds. These data
describe a cellular embedding in the sphere (each vertex link is a triangle, so the faces form
a closed surface, and Euler characteristic `2` forces the sphere), and by Whitney's theorem the
faces are those of the essentially unique plane embedding. A fullerene graph is a cubic
polyhedron all of whose faces are pentagons or hexagons.

## iv. References

Sources: S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture
Notes in Chemistry 46, Springer, 1988, https://doi.org/10.1007/978-3-662-00892-8;
B. Grünbaum and T. S. Motzkin, *The Number of Hexagons and the Simplicity of Geodesics on
Certain Polyhedra*, Canadian Journal of Mathematics 15 (1963), 744–751,
https://doi.org/10.4153/cjm-1963-071-3.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Domains.Chemistry.BenzenoidsFullerenes

/-! ## A. Kekulé structures of an arbitrary graph -/

/-- The number `K(G)` of Kekulé structures (perfect matchings) of a graph `G`, counted as
spanning matching subgraphs. A perfect matching is determined by its edge set, and the graph on
the empty vertex type has exactly one perfect matching. For a finite graph the set is finite.

Source: S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Springer,
1988, Chapter 1, https://doi.org/10.1007/978-3-662-00892-8. -/
noncomputable def kekuleCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {M : G.Subgraph // M.IsPerfectMatching}

/-! ## B. The hexagonal lattice -/

/-- The generating relation of the hexagonal lattice in brick-wall coordinates: `(i, j)` is
related to `(i + 1, j)` (a slanted edge) and, when `i + j` is even, to `(i, j + 1)` (a vertical
edge). -/
def hexLatticeRel (p q : ℤ × ℤ) : Prop :=
  (q.2 = p.2 ∧ q.1 = p.1 + 1) ∨ (q.1 = p.1 ∧ q.2 = p.2 + 1 ∧ (p.1 + p.2) % 2 = 0)

/-- The regular hexagonal (honeycomb) lattice with one third of its edges vertical, as a graph
on `ℤ × ℤ`: the symmetrisation of `hexLatticeRel`. Every point has exactly three neighbours:
two slanted ones `(i ± 1, j)` and one vertical one, above it when `i + j` is even and below it
otherwise.

Source: Cyvin and Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Springer, 1988,
Chapter 2, https://doi.org/10.1007/978-3-662-00892-8. -/
def hexLattice : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel hexLatticeRel

/-- The black colour class of the proper two-colouring of the hexagonal lattice: the points
with `i + j` even, which are the lower ends of their vertical edges, so that both of their
slanted neighbours lie below them. Peaks are black and valleys are white. -/
def IsBlack (p : ℤ × ℤ) : Prop :=
  (p.1 + p.2) % 2 = 0

/-- The height (`y`-coordinate) of the lattice point `(i, j)` in the drawing with vertical
edges of length `2` and slanted edges of vertical rise `1`: `3 j + 1` for black points and
`3 j` for white points. Every lattice edge joins points of different heights. -/
def hexHeight (p : ℤ × ℤ) : ℤ :=
  3 * p.2 + if (p.1 + p.2) % 2 = 0 then 1 else 0

/-- The six vertices of the lattice hexagon with label `s = (a, b)`: the points
`(2 a - b + x, b + y)` with `x ∈ {0, 1, 2}` and `y ∈ {0, 1}`. Its six edges are the lattice
edges between these points: four slanted edges and the vertical edges in columns `2 a - b`
and `2 a - b + 2`. Every lattice point lies in exactly three hexagons. -/
def hexagonVertices (s : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(2 * s.1 - s.2, s.2), (2 * s.1 - s.2 + 1, s.2), (2 * s.1 - s.2 + 2, s.2),
    (2 * s.1 - s.2, s.2 + 1), (2 * s.1 - s.2 + 1, s.2 + 1), (2 * s.1 - s.2 + 2, s.2 + 1)}

/-- The dual triangular lattice of hexagon labels: hexagons `s` and `t` are adjacent exactly
when they share an edge, which happens when `t - s` is `±(1, 0)` (horizontal neighbours sharing
a vertical edge), `±(0, 1)` or `±(1, 1)` (neighbours sharing a slanted edge). -/
def hexagonGraph : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel fun s t =>
    t = (s.1 + 1, s.2) ∨ t = (s.1, s.2 + 1) ∨ t = (s.1 + 1, s.2 + 1)

/-! ## C. Benzenoid systems -/

/-- A benzenoid system: the finite plane graph formed by the vertices and edges of the
hexagonal lattice lying on or inside a lattice cycle, recorded by its set of hexagons. The
hexagon set is nonempty and connected in the dual lattice `hexagonGraph` (connectedness of the
induced graph includes nonemptiness), and its complement is connected (the region bounded by a
single cycle has no holes); since hexagons sharing a vertex share an edge, these conditions say
exactly that the union of the closed hexagons is a closed disk bounded by a lattice cycle, the
perimeter.

Source: Cyvin and Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Springer, 1988,
Chapter 2, https://doi.org/10.1007/978-3-662-00892-8. -/
structure BenzenoidSystem where
  /-- The hexagons of the system, by label. -/
  hexagons : Finset (ℤ × ℤ)
  /-- The hexagons form a nonempty connected set in the dual lattice. -/
  connected : (hexagonGraph.induce (hexagons : Set (ℤ × ℤ))).Connected
  /-- The complement of the hexagon set is connected: the system has no holes. -/
  noHoles : (hexagonGraph.induce (hexagons : Set (ℤ × ℤ))ᶜ).Connected

namespace BenzenoidSystem

/-- The vertex set of a benzenoid system: the union of the vertex sets of its hexagons. -/
def vertices (B : BenzenoidSystem) : Finset (ℤ × ℤ) :=
  B.hexagons.biUnion hexagonVertices

/-- The vertex type of a benzenoid system. -/
abbrev Vertex (B : BenzenoidSystem) : Type :=
  {p : ℤ × ℤ // p ∈ B.vertices}

/-- The hexagons of a benzenoid system, as a type. -/
abbrev Hexagon (B : BenzenoidSystem) : Type :=
  {s : ℤ × ℤ // s ∈ B.hexagons}

/-- The graph of a benzenoid system: two vertices are adjacent when they are joined by a
lattice edge of one of its hexagons. This is the union of the six-cycles of the hexagons, not
the induced subgraph of the lattice. -/
def graph (B : BenzenoidSystem) : SimpleGraph B.Vertex :=
  SimpleGraph.fromRel fun u v =>
    hexLattice.Adj u.1 v.1 ∧ ∃ s ∈ B.hexagons, u.1 ∈ hexagonVertices s ∧ v.1 ∈ hexagonVertices s

/-- A peak of a benzenoid system: a vertex higher than each of its neighbours in the system. -/
def IsPeak (B : BenzenoidSystem) (v : B.Vertex) : Prop :=
  ∀ w : B.Vertex, B.graph.Adj v w → hexHeight w.1 < hexHeight v.1

/-- A valley of a benzenoid system: a vertex lower than each of its neighbours in the system. -/
def IsValley (B : BenzenoidSystem) (v : B.Vertex) : Prop :=
  ∀ w : B.Vertex, B.graph.Adj v w → hexHeight v.1 < hexHeight w.1

/-- The peaks of a benzenoid system, as a type. -/
abbrev Peak (B : BenzenoidSystem) : Type :=
  {v : B.Vertex // B.IsPeak v}

/-- The valleys of a benzenoid system, as a type. -/
abbrev Valley (B : BenzenoidSystem) : Type :=
  {v : B.Vertex // B.IsValley v}

/-- A monotone walk: the height strictly decreases at every step. Such a walk never repeats a
vertex, so it is a path, and each step uses a vertical or a slanted edge downward. -/
def IsMonotoneWalk (B : BenzenoidSystem) {u v : B.Vertex} (w : B.graph.Walk u v) : Prop :=
  ∀ d ∈ w.darts, hexHeight d.snd.1 < hexHeight d.fst.1

/-- The number of monotone paths in a benzenoid system from `u` to `v`. -/
noncomputable def monotonePathCount (B : BenzenoidSystem) (u v : B.Vertex) : ℕ :=
  Nat.card {w : B.graph.Walk u v // B.IsMonotoneWalk w}

/-- The families of `k` pairwise vertex-disjoint monotone paths joining the sources `P i` to
the targets `Q (σ i)` for some permutation `σ` of `Fin k`. Each family of disjoint paths from
the set of sources to the set of targets is recorded exactly once, since `σ` is determined by
the endpoints. -/
def MonotonePathSystem (B : BenzenoidSystem) {k : ℕ} (P Q : Fin k → B.Vertex) : Type :=
  {F : (σ : Equiv.Perm (Fin k)) ×
      ((i : Fin k) → {w : B.graph.Walk (P i) (Q (σ i)) // B.IsMonotoneWalk w}) //
    ∀ i j : Fin k, i ≠ j → ∀ v : B.Vertex, v ∈ (F.2 i).1.support → v ∉ (F.2 j).1.support}

/-- An internal vertex of a benzenoid system: a vertex not on the perimeter, equivalently one
all three of whose lattice hexagons belong to the system. -/
def IsInternal (B : BenzenoidSystem) (v : B.Vertex) : Prop :=
  ∀ s : ℤ × ℤ, v.1 ∈ hexagonVertices s → s ∈ B.hexagons

/-- A hexagon `s` of the system is `M`-alternating for a matching `M` when every vertex of `s`
is matched in `M` to another vertex of `s`; for a perfect matching this says that three of the
six edges of `s`, alternate ones, lie in `M`. -/
def IsAlternatingHexagon (B : BenzenoidSystem) (M : B.graph.Subgraph) (s : ℤ × ℤ) : Prop :=
  s ∈ B.hexagons ∧ ∀ v : B.Vertex, v.1 ∈ hexagonVertices s →
    ∃ w : B.Vertex, w.1 ∈ hexagonVertices s ∧ M.Adj v w

/-- The edge set of the hexagon `s` inside the graph of the system. -/
def hexagonEdgeSet (B : BenzenoidSystem) (s : ℤ × ℤ) : Set (Sym2 B.Vertex) :=
  {e | e ∈ B.graph.edgeSet ∧ ∀ v ∈ e, v.1 ∈ hexagonVertices s}

/-- The vertices of the system lying in none of the hexagons of `S`; the graph
`B - ⋃_{s ∈ S} V(s)` is the induced graph on this set. -/
def remainingVertices (B : BenzenoidSystem) (S : Finset (ℤ × ℤ)) : Set B.Vertex :=
  {v | ∀ s ∈ S, v.1 ∉ hexagonVertices s}

/-- A Clar set: a set of pairwise vertex-disjoint hexagons of the system whose deletion leaves
a graph with a perfect matching (the empty graph counts). -/
def IsClarSet (B : BenzenoidSystem) (S : Finset (ℤ × ℤ)) : Prop :=
  S ⊆ B.hexagons ∧
    (∀ s ∈ S, ∀ t ∈ S, s ≠ t → Disjoint (hexagonVertices s) (hexagonVertices t)) ∧
    0 < kekuleCount (B.graph.induce (B.remainingVertices S))

/-- The Clar number `Cl(B)`: the largest size of a Clar set (`0` when `B` has no Kekulé
structure, as no Clar set exists then).

Source: H. Abeledo and G. W. Atkinson, *Unimodularity of the Clar number problem*, Linear
Algebra and its Applications 420 (2007), 441–448, https://doi.org/10.1016/j.laa.2006.07.026. -/
noncomputable def clarNumber (B : BenzenoidSystem) : ℕ :=
  sSup {n | ∃ S : Finset (ℤ × ℤ), B.IsClarSet S ∧ S.card = n}

/-- The Fries number `Fr(B)`: the largest number of hexagons that are alternating for a single
Kekulé structure.

Source: H. Abeledo and G. W. Atkinson, *Unimodularity of the Clar number problem*, Linear
Algebra and its Applications 420 (2007), 441–448, https://doi.org/10.1016/j.laa.2006.07.026. -/
noncomputable def friesNumber (B : BenzenoidSystem) : ℕ :=
  sSup {n | ∃ M : B.graph.Subgraph, M.IsPerfectMatching ∧
    Set.ncard {s : ℤ × ℤ | B.IsAlternatingHexagon M s} = n}

end BenzenoidSystem

/-! ## D. Cubic polyhedra and fullerene graphs -/

/-- A cubic polyhedron on the vertex type `V`: a finite `3`-connected cubic graph with at least
four vertices, together with its faces, given as vertex sets. Each face induces a cycle of
length at least `3`, every edge lies in exactly two faces, and `V - E + F = 2`. These data are a
cellular embedding of the graph in the sphere, and by Steinitz's theorem such graphs are the
graphs of simple convex `3`-polytopes; by Whitney's theorem the faces are determined by the
graph.

Source: B. Grünbaum and T. S. Motzkin, *The Number of Hexagons and the Simplicity of Geodesics
on Certain Polyhedra*, Canadian Journal of Mathematics 15 (1963), 744–751,
https://doi.org/10.4153/cjm-1963-071-3. -/
structure CubicPolyhedron (V : Type*) where
  /-- The graph of the polyhedron. -/
  graph : SimpleGraph V
  /-- The faces, as vertex sets. -/
  faces : Finset (Finset V)
  /-- The vertex type is finite. -/
  finite : Finite V
  /-- There are at least four vertices. -/
  four_le_card : 4 ≤ Nat.card V
  /-- Every vertex has degree three. -/
  cubic : ∀ v : V, Nat.card (graph.neighborSet v) = 3
  /-- Deleting at most two vertices leaves a connected graph. -/
  threeConnected : ∀ s : Finset V, s.card ≤ 2 → (graph.induce (s : Set V)ᶜ).Connected
  /-- Every face has at least three vertices. -/
  three_le_card_face : ∀ f ∈ faces, 3 ≤ f.card
  /-- Every face induces a cycle: a connected `2`-regular graph. -/
  face_isCycle : ∀ f ∈ faces, (graph.induce (f : Set V)).Connected ∧
    ∀ v : ↥(f : Set V), Nat.card ((graph.induce (f : Set V)).neighborSet v) = 2
  /-- Every edge lies in exactly two faces. -/
  edge_two_faces : ∀ u v : V, graph.Adj u v →
    Set.ncard {f : Finset V | f ∈ faces ∧ u ∈ f ∧ v ∈ f} = 2
  /-- Euler's relation for the sphere. -/
  euler : (Nat.card V : ℤ) - Nat.card graph.edgeSet + faces.card = 2

/-- A fullerene graph: a cubic polyhedron all of whose faces are pentagons or hexagons; that
is, a planar, `3`-regular, `3`-connected graph whose faces in its plane embedding are bounded by
cycles of length `5` or `6`.

Source: B. Grünbaum and T. S. Motzkin, *The Number of Hexagons and the Simplicity of Geodesics
on Certain Polyhedra*, Canadian Journal of Mathematics 15 (1963), 744–751,
https://doi.org/10.4153/cjm-1963-071-3. -/
structure FullereneGraph (V : Type*) extends CubicPolyhedron V where
  /-- Every face is a pentagon or a hexagon. -/
  face_card : ∀ f ∈ faces, f.card = 5 ∨ f.card = 6

/-- The number `f₅` of pentagonal faces of a cubic polyhedron. -/
def CubicPolyhedron.pentagonCount {V : Type*} (P : CubicPolyhedron V) : ℕ :=
  (P.faces.filter fun f => f.card = 5).card

/-- The number `f₆ = h` of hexagonal faces of a cubic polyhedron. -/
def CubicPolyhedron.hexagonCount {V : Type*} (P : CubicPolyhedron V) : ℕ :=
  (P.faces.filter fun f => f.card = 6).card

end Domains.Chemistry.BenzenoidsFullerenes
