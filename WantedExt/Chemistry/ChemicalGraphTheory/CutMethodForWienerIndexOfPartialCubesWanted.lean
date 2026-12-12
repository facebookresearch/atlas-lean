/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.MinimumWienerConnectorDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.SetTheory.Cardinal.Finite
public import Domains.Chemistry.ChemicalGraphTheory.GraphInvariants

/-!
# Cut method for Wiener and Szeged indices of partial cubes and benzenoids

In a partial cube (an isometric subgraph of a hypercube) the Wiener index is the sum, over the
Djoković–Winkler edge classes, of the product of the orders of the two sides of the cut, and the
Szeged index is the same sum weighted by the class sizes. Benzenoid systems are partial cubes
whose Djoković–Winkler classes are their elementary cuts.

The hexagonal tiling is modelled combinatorially: hexagons are indexed by their centres, the
points of the triangular lattice in axial coordinates `ℤ × ℤ`; vertices of the tiling are the
triangles of three pairwise adjacent centres (the three hexagons around a vertex); and the edge
of the tiling shared by two adjacent hexagons joins the two triangles containing both centres.
The straight segment through the midpoint of such an edge orthogonal to it is the line through
the two hexagon centres.
-/

@[expose] public section

open Domains.Chemistry.ChemicalGraphTheory

namespace WantedExt.Chemistry.ChemicalGraphTheory

open MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector (wienerIndex)

/-- **Partial cube.** A simple graph `G` is a partial cube if for some `k` there is a map
`ι : V → {0, 1}^k` (here `Fin k → Bool`) such that the path distance `d_G(x, y)` equals the
Hamming distance `|{i : ι x i ≠ ι y i}|` for all vertices `x y`; that is, `G` is an isometric
subgraph of the hypercube `Q_k`. The definition is meant for connected graphs
(`SimpleGraph.dist` is `0` between different components) and is used with that hypothesis.

Sources: Sandi Klavžar, Ivan Gutman and Bojan Mohar, *Labeling of Benzenoid Systems which
Reflects the Vertex-Distance Relations*, Journal of Chemical Information and Computer Sciences
35(3) (1995) 590–593, https://doi.org/10.1021/ci00025a030. -/
def IsPartialCubeGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (ι : V → Fin k → Bool), ∀ x y : V,
    G.dist x y = (Finset.univ.filter fun i : Fin k ↦ ι x i ≠ ι y i).card

/-- **Djoković–Winkler relation `Θ`.** Two unordered pairs `e = xy` and `f = uv` of vertices of
`G` are `Θ`-related if `d(x, u) + d(y, v) ≠ d(x, v) + d(y, u)`, where `d` is the path distance.
The condition does not depend on the order chosen for the ends of `e` or of `f`, so requiring
it for some choice of ends, as here, is the same as requiring it for every choice. It is used on
edges of `G`.

Sources: Sandi Klavžar, Ivan Gutman and Bojan Mohar, *Labeling of Benzenoid Systems which
Reflects the Vertex-Distance Relations*, Journal of Chemical Information and Computer Sciences
35(3) (1995) 590–593, https://doi.org/10.1021/ci00025a030. -/
def djokovicWinklerRelated {V : Type*} (G : SimpleGraph V) (e f : Sym2 V) : Prop :=
  ∃ x y u v : V, e = s(x, y) ∧ f = s(u, v) ∧
    G.dist x u + G.dist y v ≠ G.dist x v + G.dist y u

open Classical in
/-- **Djoković–Winkler classes.** For a finite simple graph `G`, the finite set of the sets
`{f ∈ E : e Θ f}` for `e ∈ E`, where `Θ` is `djokovicWinklerRelated`. When `Θ` is an
equivalence relation on the edge set `E` (as it is for partial cubes), these are exactly the
equivalence classes `E / Θ`, each listed once.

Sources: Sandi Klavžar, Ivan Gutman and Bojan Mohar, *Labeling of Benzenoid Systems which
Reflects the Vertex-Distance Relations*, Journal of Chemical Information and Computer Sciences
35(3) (1995) 590–593, https://doi.org/10.1021/ci00025a030. -/
noncomputable def djokovicWinklerClasses {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset (Sym2 V)) :=
  G.edgeFinset.image fun e ↦ G.edgeFinset.filter (djokovicWinklerRelated G e)

/-- **Cut method for partial cubes.** Let `G` be a finite connected simple graph on `Fin n`
(so `n ≥ 1`) that is a partial cube. Then the Djoković–Winkler relation `Θ` is an equivalence
relation on the edge set `E`, and there are orders `n₁(F)` of the classes `F ∈ E / Θ`
(`djokovicWinklerClasses G`) such that

* for every class `F`, the graph `G - F` (delete the edges of `F`, keep all vertices) has
  exactly two connected components, of orders `n₁(F)` and `n₂(F) = n - n₁(F)` (which side is
  called the first one is irrelevant);
* `W(G) = ∑_{F ∈ E/Θ} n₁(F) n₂(F)`, where `W(G) = ∑_{x < y} d(x, y)` is the Wiener index
  (`wienerIndex G Finset.univ`);
* `Sz(G) = ∑_{F ∈ E/Θ} |F| n₁(F) n₂(F)`, where `Sz` is the Szeged index
  (`szegedIndexOfGraph G`).

Trees are partial cubes whose classes are single edges, which recovers Wiener's formula.

Sources: Sandi Klavžar, Ivan Gutman and Bojan Mohar, *Labeling of Benzenoid Systems which
Reflects the Vertex-Distance Relations*, Journal of Chemical Information and Computer Sciences
35(3) (1995) 590–593, https://doi.org/10.1021/ci00025a030; S. Klavžar, A. Rajapakse and
I. Gutman, *The Szeged and the Wiener index of graphs*, Applied Mathematics Letters 9(5) (1996)
45–49, https://doi.org/10.1016/0893-9659(96)00071-7. -/
public theorem_wanted wienerIndex_szegedIndexOfGraph_eq_sum_djokovicWinklerClasses (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected)
    (hcube : IsPartialCubeGraph G) :
    Equivalence (fun e f : G.edgeSet ↦ djokovicWinklerRelated G e.1 f.1) ∧
      ∃ n₁ : Finset (Sym2 (Fin n)) → ℕ,
        (∀ F ∈ djokovicWinklerClasses G,
          ∃ C₁ C₂ : (G.deleteEdges (F : Set (Sym2 (Fin n)))).ConnectedComponent,
            C₁ ≠ C₂ ∧ (∀ C, C = C₁ ∨ C = C₂) ∧
              Nat.card C₁.supp = n₁ F ∧ Nat.card C₂.supp = n - n₁ F) ∧
        wienerIndex G Finset.univ =
          ∑ F ∈ djokovicWinklerClasses G, n₁ F * (n - n₁ F) ∧
        szegedIndexOfGraph G =
          ∑ F ∈ djokovicWinklerClasses G, F.card * n₁ F * (n - n₁ F)

/-- **Adjacency of hexagon centres.** The triangular lattice of centres of the regular
hexagonal tiling in axial coordinates: two centres `a b : ℤ × ℤ` are adjacent (the hexagons share
an edge) when `b - a` is one of the six unit steps `±(1, 0)`, `±(0, 1)`, `±(-1, 1)`. -/
def hexagonCenterGraph : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel fun a b : ℤ × ℤ ↦ b - a = (1, 0) ∨ b - a = (0, 1) ∨ b - a = (-1, 1)

/-- **Vertices of the hexagonal tiling.** A vertex of the regular hexagonal tiling is recorded
by the set of the three hexagons around it: a set of three pairwise adjacent hexagon centres
(a triangle of the triangular lattice). The hexagon with centre `h` has as its six vertices the
triangles containing `h`. -/
abbrev HoneycombVertex : Type :=
  {T : Finset (ℤ × ℤ) // T.card = 3 ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → hexagonCenterGraph.Adj a b}

/-- **Benzenoid system.** A finite set `H` of hexagons of the regular hexagonal tiling (given by
their centres) is a benzenoid system if the interior of the union of its hexagons is connected
and simply connected, i.e. its boundary is a single simple cycle. In the tiling, two hexagons
with a common point share an edge, so this is encoded combinatorially: the hexagons of `H` are
connected under edge-sharing adjacency (`hexagonCenterGraph` induced on `H`, which also forces
`H` to be nonempty), and the hexagons not in `H` are connected under the same adjacency (no
holes).

Sources: Sandi Klavžar, Ivan Gutman and Bojan Mohar, *Labeling of Benzenoid Systems which
Reflects the Vertex-Distance Relations*, Journal of Chemical Information and Computer Sciences
35(3) (1995) 590–593, https://doi.org/10.1021/ci00025a030. -/
def IsBenzenoidSystem (H : Finset (ℤ × ℤ)) : Prop :=
  (hexagonCenterGraph.induce (H : Set (ℤ × ℤ))).Connected ∧
    (hexagonCenterGraph.induce (H : Set (ℤ × ℤ))ᶜ).Connected

/-- **Vertices of a benzenoid graph.** The vertices of the tiling that lie on some hexagon of
`H`: the triangles `t` containing at least one centre in `H`. -/
abbrev BenzenoidVertex (H : Finset (ℤ × ℤ)) : Type :=
  {t : HoneycombVertex // ∃ h ∈ t.1, h ∈ H}

/-- **Benzenoid graph.** The graph of the hexagons in `H`: its vertices are the vertices of the
tiling on hexagons of `H` (`BenzenoidVertex H`), and two of them are adjacent when they are the
two ends of an edge of the tiling (their triangles share exactly two centres, the two hexagons
on either side of that edge) and that edge lies on a hexagon of `H` (one of the two shared
centres is in `H`). -/
def benzenoidGraph (H : Finset (ℤ × ℤ)) : SimpleGraph (BenzenoidVertex H) :=
  SimpleGraph.fromRel fun t t' : BenzenoidVertex H ↦
    (t.1.1 ∩ t'.1.1).card = 2 ∧ ∃ h ∈ t.1.1 ∩ t'.1.1, h ∈ H

/-- **Elementary cut.** For an edge `e` of the benzenoid graph of `H`, separating the adjacent
hexagons with centres `h₀` and `h₁` (the two centres shared by the triangles at its ends), the
elementary cut of `e` is the set of edges crossed by the straight segment through the midpoint
of `e`, orthogonal to `e`, extended in both directions until it first meets the boundary. That
segment runs along the line of centres `h₀ + j (h₁ - h₀)`, `j ∈ ℤ`, and crosses the edge
between the hexagons `h₀ + k (h₁ - h₀)` and `h₀ + (k + 1) (h₁ - h₀)` (`k = 0` is `e`) exactly
when every hexagon it passes through before reaching that edge, `h₀ + j (h₁ - h₀)` for
`0 < j ≤ k` or for `k < j ≤ 0`, belongs to `H`; the last edge crossed in each direction is a
boundary edge. The result does not depend on which of the two centres is called `h₀`.

Sources: Sandi Klavžar, Ivan Gutman and Bojan Mohar, *Labeling of Benzenoid Systems which
Reflects the Vertex-Distance Relations*, Journal of Chemical Information and Computer Sciences
35(3) (1995) 590–593, https://doi.org/10.1021/ci00025a030. -/
def benzenoidElementaryCut (H : Finset (ℤ × ℤ)) (e : Sym2 (BenzenoidVertex H)) :
    Set (Sym2 (BenzenoidVertex H)) :=
  {f | f ∈ (benzenoidGraph H).edgeSet ∧
    ∃ (t₁ t₂ u₁ u₂ : BenzenoidVertex H) (h₀ h₁ : ℤ × ℤ) (k : ℤ),
      e = s(t₁, t₂) ∧ f = s(u₁, u₂) ∧ t₁.1.1 ∩ t₂.1.1 = {h₀, h₁} ∧
        u₁.1.1 ∩ u₂.1.1 = {h₀ + k • (h₁ - h₀), h₀ + (k + 1) • (h₁ - h₀)} ∧
        ∀ j : ℤ, (0 < j ∧ j ≤ k ∨ k < j ∧ j ≤ 0) → h₀ + j • (h₁ - h₀) ∈ H}

/-- **Benzenoid systems are partial cubes whose `Θ`-classes are the elementary cuts.** For
every benzenoid system `H` (a finite union of hexagons of the regular hexagonal tiling whose
interior is connected and simply connected), the benzenoid graph of `H` is finite and
connected, it is a partial cube, and for every edge `e` its Djoković–Winkler class
`{f ∈ E : e Θ f}` is the elementary cut of `e`. In particular the cut method applies to
benzenoid hydrocarbons, with the elementary cuts as the classes.

Sources: Sandi Klavžar, Ivan Gutman and Bojan Mohar, *Labeling of Benzenoid Systems which
Reflects the Vertex-Distance Relations*, Journal of Chemical Information and Computer Sciences
35(3) (1995) 590–593, https://doi.org/10.1021/ci00025a030. -/
public theorem_wanted isPartialCubeGraph_benzenoidGraph (H : Finset (ℤ × ℤ))
    (hH : IsBenzenoidSystem H) :
    Finite (BenzenoidVertex H) ∧ (benzenoidGraph H).Connected ∧
      IsPartialCubeGraph (benzenoidGraph H) ∧
      ∀ e ∈ (benzenoidGraph H).edgeSet,
        {f | f ∈ (benzenoidGraph H).edgeSet ∧ djokovicWinklerRelated (benzenoidGraph H) e f} =
          benzenoidElementaryCut H e

end WantedExt.Chemistry.ChemicalGraphTheory
