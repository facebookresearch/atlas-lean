/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Domains.Chemistry.BenzenoidsFullerenes.BenzenoidFullereneModels

/-!
# Gutman's benzenoid Kekulé parity theorem

In a benzenoid system every cycle alternating with respect to a Kekulé structure has length
`≡ 2 (mod 4)`, so all Kekulé structures have the same parity and the adjacency determinant is
`det A = (-1)^(n/2) K²`.

## Interior of a cycle

For a cycle `Z` of a benzenoid system, a lattice hexagon `s = (a, b)` lies inside `Z` when the
horizontal ray from its centre to the right crosses `Z` an odd number of times. The ray crosses
exactly the vertical edges shared by the hexagons `(a + t, b)` and `(a + t + 1, b)`, `t ≥ 0`,
so this is a parity count of edges of `Z` (Jordan curve theorem for lattice cycles). A vertex
lies strictly inside `Z` when it is not on `Z` and lies on a hexagon inside `Z`. The adjacency
matrix `A` is the Hückel matrix with `α = 0`, `β = 1`.

Source: S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Springer,
1988, https://doi.org/10.1007/978-3-662-00892-8.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Chemistry.BenzenoidsFullerenes

open Domains.Chemistry.BenzenoidsFullerenes

/-- The `t`-th vertical lattice edge crossed by the horizontal ray to the right from the centre
of the hexagon `s = (a, b)`: the edge shared by the hexagons `(a + t, b)` and
`(a + t + 1, b)`, in column `2 (a + t + 1) - b` between rows `b` and `b + 1`. -/
def rayEdge (s : ℤ × ℤ) (t : ℕ) : Sym2 (ℤ × ℤ) :=
  s((2 * (s.1 + (t : ℤ) + 1) - s.2, s.2), (2 * (s.1 + (t : ℤ) + 1) - s.2, s.2 + 1))

/-- The lattice hexagon `s` lies inside the closed walk `Z` of `B` (used for cycles): the
horizontal ray from its centre crosses an odd number of edges of `Z`. -/
def Encloses (B : BenzenoidSystem) {u : B.Vertex} (Z : B.graph.Walk u u) (s : ℤ × ℤ) : Prop :=
  Odd (Set.ncard {t : ℕ | rayEdge s t ∈ Z.edges.map (Sym2.map Subtype.val)})

/-- The vertices of `B` strictly inside the cycle `Z`: off `Z` and on a hexagon inside `Z`. -/
def innerVertices (B : BenzenoidSystem) {u : B.Vertex} (Z : B.graph.Walk u u) : Set B.Vertex :=
  {v | v ∉ Z.support ∧ ∃ s : ℤ × ℤ, Encloses B Z s ∧ v.1 ∈ hexagonVertices s}

/-- A cycle `Z` is `M`-alternating for a perfect matching `M` when every vertex of `Z` is
matched along an edge of `Z`; equivalently the edges of `Z` lie alternately in `M` and outside
`M`. -/
def IsAlternatingCycle (B : BenzenoidSystem) (M : B.graph.Subgraph) {u : B.Vertex}
    (Z : B.graph.Walk u u) : Prop :=
  ∀ v ∈ Z.support, ∃ w : B.Vertex, M.Adj v w ∧ s(v, w) ∈ Z.edges

open BenzenoidSystem

/-- Gutman, part 1: a benzenoid system with `n` vertices, `h` hexagons and `nᵢ` internal
vertices has `n = 4 h + 2 - nᵢ`, and every cycle `Z` has length
`|Z| = 4 h(Z) + 2 - 2 nᵢ(Z)`, where `h(Z)` and `nᵢ(Z)` count the hexagons and the vertices
strictly inside `Z`.

Source: Cyvin and Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Springer, 1988,
https://doi.org/10.1007/978-3-662-00892-8. -/
public theorem_wanted gutman_vertex_count (B : BenzenoidSystem) :
    (B.vertices.card : ℤ) = 4 * B.hexagons.card + 2 - Set.ncard {v : B.Vertex | B.IsInternal v} ∧
      ∀ (u : B.Vertex) (Z : B.graph.Walk u u), Z.IsCycle →
        (Z.length : ℤ) = 4 * Set.ncard {s : ℤ × ℤ | Encloses B Z s} + 2 -
          2 * Set.ncard (innerVertices B Z)

/-- Gutman, part 2: if `Z` is a cycle alternating for a Kekulé structure `M`, then the number of
vertices strictly inside `Z` is even and `|Z| ≡ 2 (mod 4)`.

Source: Cyvin and Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Springer, 1988,
https://doi.org/10.1007/978-3-662-00892-8. -/
public theorem_wanted gutman_alternating_cycle (B : BenzenoidSystem) (M : B.graph.Subgraph)
    (hM : M.IsPerfectMatching) (u : B.Vertex) (Z : B.graph.Walk u u) (hZ : Z.IsCycle)
    (halt : IsAlternatingCycle B M Z) :
    Even (Set.ncard (innerVertices B Z)) ∧ Z.length % 4 = 2

/-- Gutman, part 3 (cycles): for Kekulé structures `M₁`, `M₂`, every edge of `M₁ △ M₂` lies on
a cycle all of whose edges lie in `M₁ △ M₂`, and every such cycle has length `≡ 2 (mod 4)`.

Source: Cyvin and Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Springer, 1988,
https://doi.org/10.1007/978-3-662-00892-8. -/
public theorem_wanted gutman_symmDiff_cycles (B : BenzenoidSystem) (M₁ M₂ : B.graph.Subgraph)
    (h₁ : M₁.IsPerfectMatching) (h₂ : M₂.IsPerfectMatching) :
    (∀ e ∈ symmDiff M₁.edgeSet M₂.edgeSet, ∃ (u : B.Vertex) (Z : B.graph.Walk u u),
      Z.IsCycle ∧ e ∈ Z.edges ∧ ∀ e' ∈ Z.edges, e' ∈ symmDiff M₁.edgeSet M₂.edgeSet) ∧
    ∀ (u : B.Vertex) (Z : B.graph.Walk u u), Z.IsCycle →
      (∀ e' ∈ Z.edges, e' ∈ symmDiff M₁.edgeSet M₂.edgeSet) → Z.length % 4 = 2

/-- Gutman, part 3 (signs): number the black vertices by `β` and the white vertices by `ω`. If
the Kekulé structures `M₁` and `M₂` match `β i` with `ω (σ₁ i)` and with `ω (σ₂ i)`
respectively, then the permutations `σ₁` and `σ₂` have the same sign.

Source: Cyvin and Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Springer, 1988,
https://doi.org/10.1007/978-3-662-00892-8. -/
public theorem_wanted gutman_kekule_sign (B : BenzenoidSystem) (m : ℕ)
    (β : Fin m ≃ {v : B.Vertex // IsBlack v.1}) (ω : Fin m ≃ {v : B.Vertex // ¬ IsBlack v.1})
    (M₁ M₂ : B.graph.Subgraph) (h₁ : M₁.IsPerfectMatching) (h₂ : M₂.IsPerfectMatching)
    (σ₁ σ₂ : Equiv.Perm (Fin m)) (hσ₁ : ∀ i, M₁.Adj (β i).1 (ω (σ₁ i)).1)
    (hσ₂ : ∀ i, M₂.Adj (β i).1 (ω (σ₂ i)).1) :
    Equiv.Perm.sign σ₁ = Equiv.Perm.sign σ₂

/-- Gutman, part 4: either `n` is even or `K(B) = 0`; the adjacency (Hückel, `α = 0`, `β = 1`)
determinant is `(-1)^(n/2) K(B)²` for even `n` and `0` for odd `n`; in particular `0` is a
Hückel eigenvalue (the adjacency matrix has a nonzero real null vector) exactly when `B` has no
Kekulé structure.

Source: Cyvin and Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Springer, 1988,
https://doi.org/10.1007/978-3-662-00892-8. -/
public theorem_wanted gutman_det_adjMatrix (B : BenzenoidSystem) [DecidableRel B.graph.Adj] :
    (Even B.vertices.card ∨ kekuleCount B.graph = 0) ∧
      (Even B.vertices.card → (B.graph.adjMatrix ℤ).det =
        (-1) ^ (B.vertices.card / 2) * (kekuleCount B.graph : ℤ) ^ 2) ∧
      (¬ Even B.vertices.card → (B.graph.adjMatrix ℤ).det = 0) ∧
      ((∃ x : B.Vertex → ℝ, x ≠ 0 ∧ (B.graph.adjMatrix ℝ).mulVec x = 0) ↔
        kekuleCount B.graph = 0)

end WantedExt.Chemistry.BenzenoidsFullerenes
