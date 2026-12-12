/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.TreeOfBlobs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Nullstellensatz

/-!
# Dimensions of level-1 group-based phylogenetic network varieties

This module gives the Fourier-coordinate parameterization of a group-based model on a binary
level-1 phylogenetic network and states its two affine-dimension formulas.

Source: Elizabeth Gross, Robert Krone and Samuel Martin, "Dimensions of Level-1 Group-Based
Phylogenetic Networks", *Bulletin of Mathematical Biology* 86(8) (2024), article 90,
https://doi.org/10.1007/s11538-024-01314-z, especially Definition 1, Sections 2.1–2.2,
equations (1)–(3), Lemmas 3–5, Theorems 1–2 and Remark 4.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.Level1GroupBasedDimensionWanted

open scoped BigOperators

open Domains.Biology.Phylogenetics.TreeOfBlobs

/-- A rooted binary phylogenetic network together with explicit indices for its reticulations and
cycles. `incoming r 0` and `incoming r 1` are the two edges entering `reticulation r`, while
`cycleVertices r` is the cycle containing it in the root-suppressed semi-directed network.

The rooted network is `RootedBinaryNetwork` from `Domains.Biology.Phylogenetics.TreeOfBlobs`;
`IsLevelOne` below adds the source's no-parallel-edge and level-1 conditions.

Source: Gross–Krone–Martin (2024), Definition 1 and Section 2.1. -/
structure NetworkData (X V E R : Type*) [Finite V] [Finite E] where
  /-- The rooted binary phylogenetic network. -/
  rooted : RootedBinaryNetwork X V E
  /-- The reticulation vertex indexed by `r`. -/
  reticulation : R → V
  /-- The two edges entering a reticulation. -/
  incoming : R → Fin 2 → E
  /-- The vertices of the cycle whose unique reticulation is indexed by `r`. -/
  cycleVertices : R → Finset V

namespace NetworkData

variable {X V E R : Type*} [Fintype X] [Fintype V] [Fintype E] [Fintype R]
  (N : NetworkData X V E R)

/-- The unrooted skeleton of the root-suppressed semi-directed network.

Source: Gross–Krone–Martin (2024), Section 2.1 and Lemma 3. -/
noncomputable def skeleton : Digraph V where
  Adj u v := N.rooted.semidirected.graph.Adj u v

/-- The number of edges in the semi-directed network after suppressing the root. It counts only
edges that occur in `RootedBinaryNetwork.semidirected`; `IsLevelOne` requires this to be the rooted
edge count minus one, as root suppression replaces two edges by one.

Source: Gross–Krone–Martin (2024), Lemma 3 and Remark 4. -/
noncomputable def semidirectedEdgeCount : ℕ :=
  Nat.card {o : Option E // ∃ x y, N.rooted.semidirected.graph.IsLink o x y}

/-- A rooted network has no parallel edges when its ordered pair of endpoints determines an edge.

Source: Gross–Krone–Martin (2024), Definition 1. -/
def HasNoParallelEdges : Prop :=
  ∀ e f, N.rooted.src e = N.rooted.src f → N.rooted.tgt e = N.rooted.tgt f → e = f

/-- A choice of one incoming edge at every reticulation keeps exactly that incoming edge and every
non-reticulation edge, producing one of the network's displayed trees.

Source: Gross–Krone–Martin (2024), Section 2.2, before equation (2). -/
def Present (σ : R → Fin 2) (e : E) : Prop :=
  ∀ r i, N.incoming r i = e → i = σ r

/-- The directed displayed tree obtained by retaining the selected incoming edge at each
reticulation. Every displayed tree uses the single orientation `rooted.src → rooted.tgt` inherited
from the rooted network.

Source: Gross–Krone–Martin (2024), Section 2.2, equations (2)–(3). -/
def displayedTree (σ : R → Fin 2) : Digraph V where
  Adj u v := ∃ e, N.Present σ e ∧ N.rooted.src e = u ∧ N.rooted.tgt e = v

/-- A finite directed graph is a rooted tree when its root has no parent, every other vertex has
exactly one parent, and every vertex is reachable from the root.

Source: Gross–Krone–Martin (2024), Definition 1 and Section 2.2. -/
def IsRootedTree (D : Digraph V) (root : V) : Prop :=
  (∀ u, ¬D.Adj u root) ∧
  (∀ v, v ≠ root → ∃! u, D.Adj u v) ∧
  ∀ v, Relation.ReflTransGen D.Adj root v

/-- The semi-directed skeleton induces a simple cycle on exactly the vertices in `s`; the explicit
cyclic ordering excludes chords.

Source: Gross–Krone–Martin (2024), Section 2.1. -/
def IsCycleVertexSet (s : Finset V) : Prop := by
  classical
  exact ∃ (k : ℕ) (hk : 3 ≤ k) (v : Fin k → V), Function.Injective v ∧
    s = Finset.univ.image v ∧
    ∀ i j, N.skeleton.Adj (v i) (v j) ↔
      j.val = (i.val + 1) % k ∨ i.val = (j.val + 1) % k

/-- `N` is a binary level-1 phylogenetic network without parallel edges. The reticulation indices
enumerate exactly the vertices of indegree two and their two incoming edges; the semi-directed
cycles are pairwise vertex-disjoint, have at least three vertices, and are indexed by their unique
reticulation; root suppression reduces the edge count by one; and deleting one incoming edge per
reticulation always gives a tree rooted with the original, shared edge orientation. Requiring three
vertices after root suppression excludes networks whose root lies on a three-cycle, since
suppressing that root leaves a two-cycle.

Source: Gross–Krone–Martin (2024), Definition 1, Section 2.1 and Lemma 3. -/
def IsLevelOne : Prop :=
  N.HasNoParallelEdges ∧
  N.semidirectedEdgeCount = Nat.card E - 1 ∧
  Function.Injective N.reticulation ∧
  Function.Injective (fun p : R × Fin 2 => N.incoming p.1 p.2) ∧
  (∀ r e, N.rooted.tgt e = N.reticulation r ↔ ∃ i, N.incoming r i = e) ∧
  (∀ v, Nat.card {e : E // N.rooted.tgt e = v} = 2 →
    ∃! r, N.reticulation r = v) ∧
  (∀ r, N.reticulation r ∈ N.cycleVertices r) ∧
  (∀ r s, N.reticulation s ∈ N.cycleVertices r → s = r) ∧
  (∀ r, N.IsCycleVertexSet (N.cycleVertices r)) ∧
  (∀ s, N.IsCycleVertexSet s → ∃! r, N.cycleVertices r = s) ∧
  (∀ r s, r ≠ s → Disjoint (N.cycleVertices r) (N.cycleVertices s)) ∧
  (∀ σ, IsRootedTree (N.displayedTree σ) N.rooted.root) ∧
  ∀ σ v, (∀ w, ¬(N.displayedTree σ).Adj v w) ↔ v ∈ Set.range N.rooted.leaf

/-- Every cycle of a level-1 network has length at least four.

Source: Gross–Krone–Martin (2024), Section 2.1 and Theorem 1. -/
def IsTriangleFree : Prop := ∀ r, 4 ≤ (N.cycleVertices r).card

/-- A leaf labeling is consistent when its labels sum to zero in the finite abelian state group.

Source: Gross–Krone–Martin (2024), Section 2.2, before equation (1). -/
abbrev ConsistentLabel (X G : Type*) [Fintype X] [AddCommGroup G] :=
  {ξ : X → G // ∑ x, ξ x = 0}

/-- The group label induced on a present edge of a displayed tree: the sum of the labels of the
leaves below the edge's child endpoint in the rooted orientation.

Source: Gross–Krone–Martin (2024), Section 2.2, equation (1). -/
def edgeLabel (G : Type*) [AddCommGroup G] (σ : R → Fin 2)
    (ξ : ConsistentLabel X G) (e : E) : G := by
  classical
  exact ∑ x : X, if Relation.ReflTransGen (N.displayedTree σ).Adj
    (N.rooted.tgt e) (N.rooted.leaf x) then ξ.1 x else 0

/-- Data identifying a finite type `O` with the orbits `B · G` of a subgroup `B ≤ Aut(G)`.

Source: Gross–Krone–Martin (2024), Section 2.2, first paragraph. -/
structure OrbitData (G O : Type*) [AddCommGroup G] where
  /-- The subgroup of state-group automorphisms. -/
  B : AddSubgroup (AddAut G)
  /-- The orbit containing a state. -/
  orbit : G → O
  /-- Every orbit has a representative. -/
  orbit_surjective : Function.Surjective orbit
  /-- Two states have the same orbit exactly when an element of `B` carries one to the other. -/
  orbit_eq_iff : ∀ a b, orbit a = orbit b ↔ ∃ φ : B, φ.1 a = b

/-- The Fourier coordinate polynomial indexed by a consistent leaf labeling: the sum over all
displayed trees of the product of their present edge parameters. The rooted parameterization has
the same image as the root-suppressed semi-directed one.

Source: Gross–Krone–Martin (2024), Section 2.2, equations (1)–(3), and Lemma 3. -/
def fourierCoordinate (G O : Type*) [AddCommGroup G] (M : OrbitData G O)
    (ξ : ConsistentLabel X G) : MvPolynomial (E × O) ℂ := by
  classical
  exact ∑ σ : R → Fin 2, ∏ e : E,
    if N.Present σ e then MvPolynomial.X (e, M.orbit (N.edgeLabel G σ ξ e)) else 1

/-- The Fourier parameterization of the group-based model on `N`.

Source: Gross–Krone–Martin (2024), Section 2.2, equations (2)–(3). -/
def fourierParam (G O : Type*) [AddCommGroup G] (M : OrbitData G O)
    (w : E × O → ℂ) (ξ : ConsistentLabel X G) : ℂ :=
  MvPolynomial.eval w (N.fourierCoordinate G O M ξ)

/-- The vanishing ideal of the affine group-based network variety, represented as the vanishing
ideal of the Fourier parameterization's image; equivalently it is `ker ψ_N`.

Source: Gross–Krone–Martin (2024), Section 2.2, equation (3) and the paragraph following it. -/
def varietyIdeal (G O : Type*) [AddCommGroup G] (M : OrbitData G O) :
    Ideal (MvPolynomial (ConsistentLabel X G) ℂ) :=
  MvPolynomial.vanishingIdeal ℂ (Set.range (N.fourierParam G O M))

/-- Affine dimension of the network variety, as the Krull dimension of its coordinate ring.

Source: Gross–Krone–Martin (2024), Section 2.2. -/
def varietyDimension (G O : Type*) [AddCommGroup G] (M : OrbitData G O) : WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial (ConsistentLabel X G) ℂ ⧸ N.varietyIdeal G O M)

/-- Number of cycles of length at least five.

Source: Gross–Krone–Martin (2024), Theorem 2. -/
def longCycleCount : ℕ := Nat.card {r : R // 5 ≤ (N.cycleVertices r).card}

/-- Number of four-cycles.

Source: Gross–Krone–Martin (2024), Theorem 2. -/
def fourCycleCount : ℕ := Nat.card {r : R // (N.cycleVertices r).card = 4}

/-- Number of three-cycles.

Source: Gross–Krone–Martin (2024), Theorem 2. -/
def threeCycleCount : ℕ := Nat.card {r : R // (N.cycleVertices r).card = 3}

/-- Orbit data for the CFN model: the state group is `ZMod 2` and the automorphism subgroup is
trivial, so each state is its own orbit.

Source: Gross–Krone–Martin (2024), Section 2.2. -/
def cfnOrbitData : OrbitData (ZMod 2) (ZMod 2) where
  B := ⊥
  orbit := id
  orbit_surjective := Function.surjective_id
  orbit_eq_iff := by
    intro a b
    simp

/-- **Dimensions of level-1 group-based phylogenetic network varieties.**

1. If `N` is a triangle-free binary level-1 semi-directed phylogenetic network, `G` is a finite
abelian state group of order at least three, and `O` is the set of orbits of a subgroup of
`Aut(G)`, then its affine dimension is
`(Nat.card O - 1) * (N.semidirectedEdgeCount - Nat.card R) + 1`.
2. For the CFN model on any binary level-1 network, the affine dimension is the number of
semi-directed edges minus the number of cycles of length at least five, twice the number of
four-cycles, and three times the number of three-cycles, plus one.

Here `N.semidirectedEdgeCount` is `m`, the number of edges after suppressing the root and without
contracting any other edge; `R` indexes the `c` pairwise vertex-disjoint cycles by their unique
reticulations. Thus for an `n`-leaf level-1 network, `m = 2n - 3 + 3c`. The variety is the Zariski
closure of the Fourier parameterization's image, and its affine dimension is the Krull dimension
of its coordinate ring. The encoded domain requires every cycle to have at least three vertices in
the semi-directed network. It therefore excludes networks whose root lies on a three-cycle, since
suppressing that root leaves a two-cycle.

Source: Gross–Krone–Martin, *Bulletin of Mathematical Biology* 86(8) (2024), article 90,
Theorems 1–2 and Remark 4, https://doi.org/10.1007/s11538-024-01314-z. -/
public theorem_wanted dimension_levelOne_groupBased_network_varieties :
    (∀ (X V E R G O : Type*) [Fintype X] [Fintype V] [Fintype E] [Fintype R]
        [Fintype G] [Fintype O] [AddCommGroup G],
      ∀ (N : NetworkData X V E R) (M : OrbitData G O),
        N.IsLevelOne → N.IsTriangleFree → 3 ≤ Fintype.card G →
          N.varietyDimension G O M =
            ((Nat.card O - 1) * (N.semidirectedEdgeCount - Nat.card R) + 1 : ℕ)) ∧
    (∀ (X V E R : Type*) [Fintype X] [Fintype V] [Fintype E] [Fintype R],
      ∀ N : NetworkData X V E R, N.IsLevelOne →
        N.varietyDimension (ZMod 2) (ZMod 2) cfnOrbitData =
          (N.semidirectedEdgeCount -
            (N.longCycleCount + 2 * N.fourCycleCount + 3 * N.threeCycleCount) + 1 : ℕ))

end NetworkData

end WantedExt.Biology.Level1GroupBasedDimensionWanted
