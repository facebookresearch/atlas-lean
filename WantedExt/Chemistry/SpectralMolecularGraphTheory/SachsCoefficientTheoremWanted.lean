/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import MathlibExt.Combinatorics.SimpleGraph.MatchingPolynomial

/-! # Sachs' coefficient theorem for molecular characteristic polynomials -/

@[expose] public section

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

/-- A **Sachs subgraph**: a subgraph `S` of `G` each of whose connected components is a single
edge `K₂` or a cycle `C_ℓ` with `ℓ ≥ 3`. Equivalently, every vertex of `S` has degree `2` in `S`,
or has degree `1` in `S` with its unique neighbour also of degree `1`: the first kind of vertex
fills the cycle components (a finite simple graph that is `2`-regular on a component is a cycle of
length at least `3`), the second the `K₂` components. The empty subgraph is a Sachs subgraph.

Source: H. Sachs, *Beziehungen zwischen den in einem Graphen enthaltenen Kreisen und seinem
charakteristischen Polynom*, Publ. Math. Debrecen 11 (1964) 119–134,
https://doi.org/10.5486/pmd.1964.11.1-4.15. -/
def IsSachsSubgraph {V : Type*} {G : SimpleGraph V} (S : G.Subgraph) : Prop :=
  ∀ v ∈ S.verts, (S.neighborSet v).ncard = 2 ∨
    ((S.neighborSet v).ncard = 1 ∧ ∀ w : V, S.Adj v w → (S.neighborSet w).ncard = 1)

/-- The number `c(S)` of connected components of a subgraph `S`, viewed as a graph on its own
vertex set.

Source: Sachs, Publ. Math. Debrecen 11 (1964) 119–134,
https://doi.org/10.5486/pmd.1964.11.1-4.15. -/
noncomputable def sachsComponentCount {V : Type*} {G : SimpleGraph V} (S : G.Subgraph) : ℕ :=
  Nat.card S.coe.ConnectedComponent

/-- The number `r(S)` of cycle components of a subgraph `S`: components all of whose vertices
have degree `2` in `S`. For a Sachs subgraph these are exactly its components `C_ℓ`, `ℓ ≥ 3`.

Source: Sachs, Publ. Math. Debrecen 11 (1964) 119–134,
https://doi.org/10.5486/pmd.1964.11.1-4.15. -/
noncomputable def sachsCycleCount {V : Type*} {G : SimpleGraph V} (S : G.Subgraph) : ℕ :=
  Nat.card {C : S.coe.ConnectedComponent //
    ∀ v : S.verts, S.coe.connectedComponentMk v = C → (S.neighborSet v).ncard = 2}

/-- **Sachs' coefficient theorem.** Let `G` be a finite simple graph with `n` vertices, adjacency
matrix `A` and `φ(G, x) = det (x I - A) = ∑_{k=0}^{n} a_k x^(n-k)`, so `a_k` is the coefficient of
`x ^ (n - k)` in `(G.adjMatrix ℤ).charpoly`. For `0 ≤ k ≤ n`,
`a_k = ∑_{S ∈ 𝒮_k} (-1)^(c(S)) 2^(r(S))`, the sum over the Sachs subgraphs `S` of `G` with exactly
`k` vertices (`𝒮_0` consists of the empty subgraph), `c(S)` the number of components and `r(S)`
the number of cycle components. The sum is a `finsum` over the finitely many subgraphs of `G`.

The statement holds for every `n`, including the empty graph, so the source's `n ≥ 1` is not
needed.

Sources: H. Sachs, *Beziehungen zwischen den in einem Graphen enthaltenen Kreisen und seinem
charakteristischen Polynom*, Publ. Math. Debrecen 11(1–4) (1964) 119–134,
https://doi.org/10.5486/pmd.1964.11.1-4.15; Ivan Gutman and Oskar E. Polansky, *Mathematical
Concepts in Organic Chemistry*, Springer, 1986, https://doi.org/10.1007/978-3-642-70982-1. -/
public theorem_wanted sachs_coeff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    k ≤ Fintype.card V →
      (G.adjMatrix ℤ).charpoly.coeff (Fintype.card V - k) =
        ∑ᶠ (S : G.Subgraph) (_ : IsSachsSubgraph S ∧ S.verts.ncard = k),
          (-1 : ℤ) ^ sachsComponentCount S * 2 ^ sachsCycleCount S

/-- **Sachs' theorem, low-order coefficients.** With `a_k` the coefficient of `x ^ (n - k)` in
`det (x I - A)`: `a_0 = 1`; `a_1 = 0` when `n ≥ 1`; `a_2 = -|E|` when `n ≥ 2`; and `a_3 = -2 t` when
`n ≥ 3`, where `t` is the number of triangles (`3`-cliques) of `G`.

Sources: Sachs, Publ. Math. Debrecen 11(1–4) (1964) 119–134,
https://doi.org/10.5486/pmd.1964.11.1-4.15; Gutman and Polansky, *Mathematical Concepts in
Organic Chemistry*, Springer, 1986, https://doi.org/10.1007/978-3-642-70982-1. -/
public theorem_wanted sachs_coeff_low {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℤ).charpoly.coeff (Fintype.card V) = 1 ∧
      (1 ≤ Fintype.card V → (G.adjMatrix ℤ).charpoly.coeff (Fintype.card V - 1) = 0) ∧
      (2 ≤ Fintype.card V →
        (G.adjMatrix ℤ).charpoly.coeff (Fintype.card V - 2) = -(G.edgeFinset.card : ℤ)) ∧
      (3 ≤ Fintype.card V →
        (G.adjMatrix ℤ).charpoly.coeff (Fintype.card V - 3) = -2 * ((G.cliqueFinset 3).card : ℤ))

/-- **Sachs' theorem for forests.** If `G` is a forest (acyclic), its Sachs subgraphs are its
matchings, so the odd coefficients vanish, `a_{2j+1} = 0` for `2 j + 1 ≤ n`, and
`a_{2j} = (-1)^j m(G, j)` for `2 j ≤ n`, where `m(G, j)` is the number of matchings of `G` with `j`
edges; hence `φ(G, x)` equals the matching polynomial `SimpleGraph.matchingPolynomial`.

Sources: Sachs, Publ. Math. Debrecen 11(1–4) (1964) 119–134,
https://doi.org/10.5486/pmd.1964.11.1-4.15; Gutman and Polansky, *Mathematical Concepts in
Organic Chemistry*, Springer, 1986, https://doi.org/10.1007/978-3-642-70982-1. -/
public theorem_wanted sachs_forest {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsAcyclic →
      (∀ j : ℕ, 2 * j + 1 ≤ Fintype.card V →
        (G.adjMatrix ℤ).charpoly.coeff (Fintype.card V - (2 * j + 1)) = 0) ∧
      (∀ j : ℕ, 2 * j ≤ Fintype.card V →
        (G.adjMatrix ℤ).charpoly.coeff (Fintype.card V - 2 * j) =
          (-1 : ℤ) ^ j * (Nat.card {M : G.Subgraph // M.IsMatching ∧ M.edgeSet.ncard = j} : ℤ)) ∧
      G.matchingPolynomial = (G.adjMatrix ℤ).charpoly

end WantedExt.Chemistry.SpectralMolecularGraphTheory
