/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Nullstellensatz

/-!
# Dimensions of level-1 group-based phylogenetic network varieties

This module gives the Fourier-coordinate parameterization of a group-based model on a
semi-directed level-1 network and states the two dimension formulas of Gross, Krone and Martin.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.Level1GroupBasedDimensionWanted

open scoped BigOperators

/-- Raw finite data for a binary semi-directed phylogenetic network. `incoming r 0` and
`incoming r 1` are the two reticulation edges entering `reticulation r`. A displayed tree keeps
one of them for each reticulation. `orientation` chooses a rooted orientation of each displayed
tree; it does not orient the ambient semi-directed network. -/
structure NetworkData (X V E R : Type*) where
  left : E → V
  right : E → V
  leaf : X → V
  reticulation : R → V
  incoming : R → Fin 2 → E
  cycleVertices : R → Finset V
  orientation : (R → Fin 2) → E → Bool
  root : (R → Fin 2) → V

namespace NetworkData

variable {X V E R : Type*} [Fintype X] [Fintype V] [Fintype E] [Fintype R]
  (N : NetworkData X V E R)

/-- Adjacency in the unrooted skeleton of a semi-directed network. -/
def skeleton : Digraph V where
  Adj u v := ∃ e, (N.left e = u ∧ N.right e = v) ∨ (N.left e = v ∧ N.right e = u)

/-- A choice of one incoming edge at every reticulation keeps exactly that incoming edge and
keeps every non-reticulation edge. -/
def Present (σ : R → Fin 2) (e : E) : Prop :=
  ∀ r i, N.incoming r i = e → i = σ r

/-- Parent endpoint of `e` in the rooted orientation selected for the displayed tree `σ`. -/
def src (σ : R → Fin 2) (e : E) : V :=
  if N.orientation σ e then N.left e else N.right e

/-- Child endpoint of `e` in the rooted orientation selected for the displayed tree `σ`. -/
def tgt (σ : R → Fin 2) (e : E) : V :=
  if N.orientation σ e then N.right e else N.left e

/-- The directed displayed tree obtained by keeping the edge selected at each reticulation. -/
def displayedTree (σ : R → Fin 2) : Digraph V where
  Adj u v := ∃ e, N.Present σ e ∧ N.src σ e = u ∧ N.tgt σ e = v

/-- A finite directed graph is a rooted tree when its root has no parent, every other vertex
has exactly one parent, and every vertex is reachable from the root. -/
def IsRootedTree (D : Digraph V) (root : V) : Prop :=
  (∀ u, ¬D.Adj u root) ∧
  (∀ v, v ≠ root → ∃! u, D.Adj u v) ∧
  ∀ v, Relation.ReflTransGen D.Adj root v

/-- The unrooted skeleton induces a simple cycle on exactly the vertices in `s`. The cyclic
ordering is explicit, so this excludes chords. -/
def IsCycleVertexSet (s : Finset V) : Prop := by
  classical
  exact ∃ (k : ℕ) (hk : 3 ≤ k) (v : Fin k → V), Function.Injective v ∧
    s = Finset.univ.image v ∧
    ∀ i j, N.skeleton.Adj (v i) (v j) ↔
      j.val = (i.val + 1) % k ∨ i.val = (j.val + 1) % k

/-- `N` is a binary level-1 semi-directed phylogenetic network with its displayed-tree
orientations. Its skeleton is simple, leaves have degree one, internal vertices have degree
three, its cycles are pairwise vertex-disjoint and indexed by their unique reticulation, and
deleting one incoming edge at each reticulation gives a rooted tree with the same leaves. -/
def IsLevelOne : Prop :=
  (∀ e, N.left e ≠ N.right e) ∧
  (∀ e f, ((N.left e = N.left f ∧ N.right e = N.right f) ∨
      (N.left e = N.right f ∧ N.right e = N.left f)) → e = f) ∧
  Function.Injective N.leaf ∧
  (∀ v, Nat.card {e // N.left e = v ∨ N.right e = v} = 1 ↔ v ∈ Set.range N.leaf) ∧
  (∀ v, v ∉ Set.range N.leaf → Nat.card {e // N.left e = v ∨ N.right e = v} = 3) ∧
  Function.Injective N.reticulation ∧
  Function.Injective (fun p : R × Fin 2 => N.incoming p.1 p.2) ∧
  (∀ r i, N.left (N.incoming r i) = N.reticulation r ∨
    N.right (N.incoming r i) = N.reticulation r) ∧
  (∀ r i, N.left (N.incoming r i) ∈ N.cycleVertices r ∧
    N.right (N.incoming r i) ∈ N.cycleVertices r) ∧
  (∀ r, N.reticulation r ∈ N.cycleVertices r) ∧
  (∀ r s, N.reticulation s ∈ N.cycleVertices r → s = r) ∧
  (∀ r, N.IsCycleVertexSet (N.cycleVertices r)) ∧
  (∀ s, N.IsCycleVertexSet s → ∃! r, N.cycleVertices r = s) ∧
  (∀ r s, r ≠ s → Disjoint (N.cycleVertices r) (N.cycleVertices s)) ∧
  (∀ σ, IsRootedTree (N.displayedTree σ) (N.root σ)) ∧
  ∀ σ v, (∀ w, ¬(N.displayedTree σ).Adj v w) ↔ v ∈ Set.range N.leaf

/-- Every cycle of a level-1 network has length at least four. -/
def IsTriangleFree : Prop := ∀ r, 4 ≤ (N.cycleVertices r).card

/-- A leaf labeling is consistent when its labels sum to zero in the state group. -/
abbrev ConsistentLabel (X G : Type*) [Fintype X] [AddCommGroup G] :=
  {ξ : X → G // ∑ x, ξ x = 0}

/-- The group label induced on a present edge of a displayed tree: the sum of labels of all
leaves below its child endpoint. -/
def edgeLabel (G : Type*) [AddCommGroup G] (σ : R → Fin 2)
    (ξ : ConsistentLabel X G) (e : E) : G := by
  classical
  exact ∑ x : X, if Relation.ReflTransGen (N.displayedTree σ).Adj (N.tgt σ e) (N.leaf x)
    then ξ.1 x else 0

/-- Data identifying a finite type `O` with the orbits of a subgroup `B ≤ Aut(G)`. -/
structure OrbitData (G O : Type*) [AddCommGroup G] where
  B : AddSubgroup (AddAut G)
  orbit : G → O
  orbit_surjective : Function.Surjective orbit
  orbit_eq_iff : ∀ a b, orbit a = orbit b ↔ ∃ φ : B, φ.1 a = b

/-- The Fourier coordinate polynomial indexed by a consistent leaf labeling. It is the sum over
all displayed trees of the product of their present edge parameters. -/
def fourierCoordinate (G O : Type*) [AddCommGroup G] (M : OrbitData G O)
    (ξ : ConsistentLabel X G) : MvPolynomial (E × O) ℂ := by
  classical
  exact ∑ σ : R → Fin 2, ∏ e : E,
    if N.Present σ e then MvPolynomial.X (e, M.orbit (N.edgeLabel G σ ξ e)) else 1

/-- The Fourier parameterization of the group-based model on `N`. -/
def fourierParam (G O : Type*) [AddCommGroup G] (M : OrbitData G O)
    (w : E × O → ℂ) (ξ : ConsistentLabel X G) : ℂ :=
  MvPolynomial.eval w (N.fourierCoordinate G O M ξ)

/-- The affine group-based network variety is represented by the vanishing ideal of the image of
its Fourier parameterization. -/
def varietyIdeal (G O : Type*) [AddCommGroup G] (M : OrbitData G O) :
    Ideal (MvPolynomial (ConsistentLabel X G) ℂ) :=
  MvPolynomial.vanishingIdeal ℂ (Set.range (N.fourierParam G O M))

/-- Affine dimension of the network variety, as the Krull dimension of its coordinate ring. -/
def varietyDimension (G O : Type*) [AddCommGroup G] (M : OrbitData G O) : WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial (ConsistentLabel X G) ℂ ⧸ N.varietyIdeal G O M)

/-- Number of cycles of length at least five. -/
def longCycleCount : ℕ := Nat.card {r : R // 5 ≤ (N.cycleVertices r).card}

/-- Number of four-cycles. -/
def fourCycleCount : ℕ := Nat.card {r : R // (N.cycleVertices r).card = 4}

/-- Number of three-cycles. -/
def threeCycleCount : ℕ := Nat.card {r : R // (N.cycleVertices r).card = 3}

/-- Orbit data for the CFN model: the state group is `ZMod 2` and the automorphism subgroup is
trivial, so each state is its own orbit. -/
def cfnOrbitData : OrbitData (ZMod 2) (ZMod 2) where
  B := ⊥
  orbit := id
  orbit_surjective := Function.surjective_id
  orbit_eq_iff := by
    intro a b
    simp

/-- **Dimensions of level-1 group-based phylogenetic network varieties.**

1. If `N` is a triangle-free binary level-1 semi-directed phylogenetic network, `G` is a
finite abelian state group of order at least three, and `O` is the set of orbits of a subgroup
of `Aut(G)`, then the affine dimension is
`(Nat.card O - 1) * (Nat.card E - Nat.card R) + 1`.
2. For the CFN model on any binary level-1 network, the affine dimension is the number of edges
minus the number of cycles of length at least five, twice the number of four-cycles, and three
times the number of three-cycles, plus one.

Here `E` indexes the edges and `R` indexes the pairwise vertex-disjoint cycles by their unique
reticulations. The variety is the Zariski closure of the Fourier parameterization's image, encoded
by its vanishing ideal; its affine dimension is the Krull dimension of the coordinate ring.

Source: E. Gross, R. Krone and S. Martin, "Dimensions of Level-1 Group-Based Phylogenetic
Networks", Bulletin of Mathematical Biology 86 (2024), article 77, Theorems 1 and 2,
https://doi.org/10.1007/s11538-024-01314-z. -/
public theorem_wanted dimension_levelOne_groupBased_network_varieties :
    (∀ (X V E R G O : Type*) [Fintype X] [Fintype V] [Fintype E] [Fintype R]
        [Fintype G] [Fintype O] [AddCommGroup G],
      ∀ (N : NetworkData X V E R) (M : OrbitData G O),
        N.IsLevelOne → N.IsTriangleFree → 3 ≤ Fintype.card G →
          N.varietyDimension G O M =
            ((Nat.card O - 1) * (Nat.card E - Nat.card R) + 1 : ℕ)) ∧
    (∀ (X V E R : Type*) [Fintype X] [Fintype V] [Fintype E] [Fintype R],
      ∀ N : NetworkData X V E R, N.IsLevelOne →
        N.varietyDimension (ZMod 2) (ZMod 2) cfnOrbitData =
          (Nat.card E - (N.longCycleCount + 2 * N.fourCycleCount + 3 * N.threeCycleCount) + 1 : ℕ))

end NetworkData

end WantedExt.Biology.Level1GroupBasedDimensionWanted
