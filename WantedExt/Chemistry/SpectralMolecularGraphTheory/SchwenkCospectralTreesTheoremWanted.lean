/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! # Schwenk's theorem on cospectral trees -/

@[expose] public section

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

open Polynomial

open Classical in
/-- The adjacency characteristic polynomial `det (x I - A(T))` of a graph on `Fin n`, over `ℤ`
(adjacency decided classically; the polynomial does not depend on the decision procedure).

Source: Allen J. Schwenk, *Almost all trees are cospectral*, in *New Directions in the Theory of
Graphs* (F. Harary, ed.), Academic Press, 1973, 275–307. -/
noncomputable def finAdjCharpoly {n : ℕ} (T : SimpleGraph (Fin n)) : ℤ[X] :=
  (T.adjMatrix ℤ).charpoly

/-- `𝒯_n`: the isomorphism classes of trees on `n` vertices, each represented as the set of all
trees on the vertex set `Fin n` isomorphic to a given tree.

Source: Schwenk, *Almost all trees are cospectral*, Academic Press, 1973, 275–307. -/
def treeIsoClasses (n : ℕ) : Set (Set (SimpleGraph (Fin n))) :=
  {C | ∃ T : SimpleGraph (Fin n), T.IsTree ∧ C = {T' | Nonempty (T' ≃g T)}}

/-- `𝒞_n ⊆ 𝒯_n`: the isomorphism classes `[T]` of trees on `n` vertices for which some tree
`T' ≇ T` on `n` vertices has the same adjacency characteristic polynomial.

Source: Schwenk, *Almost all trees are cospectral*, Academic Press, 1973, 275–307. -/
def cospectralTreeIsoClasses (n : ℕ) : Set (Set (SimpleGraph (Fin n))) :=
  {C | C ∈ treeIsoClasses n ∧ ∃ T ∈ C, ∃ T' : SimpleGraph (Fin n),
    T'.IsTree ∧ IsEmpty (T' ≃g T) ∧ finAdjCharpoly T' = finAdjCharpoly T}

/-- **Schwenk's theorem: almost all trees are cospectral.** The proportion `|𝒞_n| / |𝒯_n|` of
isomorphism classes of `n`-vertex trees that have a non-isomorphic cospectral mate tends to `1` as
`n → ∞`. Since `𝒞_n ⊆ 𝒯_n`, this is stated without division: for every `k ≥ 1`, eventually
`k (|𝒯_n| - |𝒞_n|) < |𝒯_n|`, i.e. `1 - |𝒞_n| / |𝒯_n| < 1 / k`.

Sources: Allen J. Schwenk, *Almost all trees are cospectral*, in *New Directions in the Theory of
Graphs* (F. Harary, ed.), Academic Press, 1973, 275–307; Ivan Gutman and Oskar E. Polansky,
*Mathematical Concepts in Organic Chemistry*, Springer, 1986,
https://doi.org/10.1007/978-3-642-70982-1. -/
public theorem_wanted schwenk_almost_all_trees_cospectral :
    ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      k * (Nat.card (treeIsoClasses n) - Nat.card (cospectralTreeIsoClasses n)) <
        Nat.card (treeIsoClasses n)

/-- **The smallest cospectral trees.** There are two non-isomorphic trees on `8` vertices with
common adjacency characteristic polynomial `x⁸ - 7 x⁶ + 9 x⁴`, and for `n ≤ 7` no tree on `n`
vertices has a non-isomorphic cospectral mate (`𝒞_n = ∅`).

Sources: Schwenk, *Almost all trees are cospectral*, Academic Press, 1973, 275–307; Gutman and
Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986,
https://doi.org/10.1007/978-3-642-70982-1. -/
public theorem_wanted smallest_cospectral_trees :
    (∃ T T' : SimpleGraph (Fin 8), T.IsTree ∧ T'.IsTree ∧ IsEmpty (T ≃g T') ∧
      finAdjCharpoly T = X ^ 8 - 7 * X ^ 6 + 9 * X ^ 4 ∧
      finAdjCharpoly T' = X ^ 8 - 7 * X ^ 6 + 9 * X ^ 4) ∧
    ∀ n : ℕ, n ≤ 7 → cospectralTreeIsoClasses n = ∅

end WantedExt.Chemistry.SpectralMolecularGraphTheory
