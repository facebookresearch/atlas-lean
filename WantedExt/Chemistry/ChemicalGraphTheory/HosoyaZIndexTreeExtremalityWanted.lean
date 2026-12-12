/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Hosoya's `Z`-index tree extremality theorem

Among trees with `n` vertices, the Hosoya index (the total number of matchings, the empty one
included) is minimized exactly by the star, with value `n`, and maximized exactly by the path,
with value the Fibonacci number `F_{n+1}`.
-/

@[expose] public section

namespace WantedExt.Chemistry.ChemicalGraphTheory

/-- **Hosoya index.** For a finite simple graph `G` on `Fin n`, let `m(G, k)` be the number of
`k`-matchings of `G` (sets of `k` pairwise disjoint edges), counted as the matching subgraphs
`M` of `G` (`SimpleGraph.Subgraph.IsMatching`: every vertex of `M` has exactly one neighbour in
`M`, so `M` is determined by its edge set) with `k` edges; `m(G, 0) = 1` (the empty matching).
The Hosoya index is `Z(G) = ∑_{k ≥ 0} m(G, k)`; since `m(G, k) = 0` for `2 k > n`, the sum is
taken over `0 ≤ k ≤ n`.

Sources: Haruo Hosoya, *Topological Index. A Newly Proposed Quantity Characterizing the
Topological Nature of Structural Isomers of Saturated Hydrocarbons*, Bulletin of the Chemical
Society of Japan 44(9) (1971) 2332–2339, https://doi.org/10.1246/bcsj.44.2332. -/
noncomputable def hosoyaMatchingIndex {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  ∑ k ∈ Finset.range (n + 1),
    Nat.card {M : G.Subgraph // M.IsMatching ∧ M.edgeSet.ncard = k}

/-- **Hosoya index of the star.** For every vertex `r` of `Fin n` (so `n ≥ 1`), the star
`SimpleGraph.starGraph r = K_{1, n - 1}` has Hosoya index `Z(K_{1, n - 1}) = n`: the empty
matching and the `n - 1` single edges.

Sources: Ivan Gutman and Oskar E. Polansky, *Mathematical Concepts in Organic Chemistry*,
Springer, 1986, https://doi.org/10.1007/978-3-642-70982-1. -/
public theorem_wanted hosoyaMatchingIndex_starGraph (n : ℕ) (r : Fin n) :
    hosoyaMatchingIndex (SimpleGraph.starGraph r) = n

/-- **Hosoya index of the path.** The path `P_n` on `Fin n` (`SimpleGraph.pathGraph n`) has
Hosoya index `Z(P_n) = F_{n+1}`, where `F_1 = F_2 = 1` and `F_{j+1} = F_j + F_{j-1}` are the
Fibonacci numbers (`Nat.fib`, with `Nat.fib 0 = 0`).

Sources: Haruo Hosoya, *Topological Index. A Newly Proposed Quantity Characterizing the
Topological Nature of Structural Isomers of Saturated Hydrocarbons*, Bulletin of the Chemical
Society of Japan 44(9) (1971) 2332–2339, https://doi.org/10.1246/bcsj.44.2332. -/
public theorem_wanted hosoyaMatchingIndex_pathGraph (n : ℕ) :
    hosoyaMatchingIndex (SimpleGraph.pathGraph n) = Nat.fib (n + 1)

/-- **Hosoya's `Z`-index tree extremality theorem.** For every tree `T` on `Fin n` (so `n ≥ 1`),

`n = Z(K_{1, n - 1}) ≤ Z(T) ≤ Z(P_n) = F_{n+1}`,

where `Z` is the Hosoya index (the number of matchings, the empty one included) and `F_{n+1}`
the Fibonacci number with `F_1 = F_2 = 1` (the values for the star and the path are
`hosoyaMatchingIndex_starGraph` and `hosoyaMatchingIndex_pathGraph`). For `n ≥ 4`, equality on
the left holds if and only if `T` is isomorphic to the star `K_{1, n - 1}` (to
`SimpleGraph.starGraph c` for some vertex `c`), and equality on the right if and only if `T` is
isomorphic to the path `P_n`. For `n ≤ 3` the star and the path coincide, and `T` is isomorphic
to both, with `Z = 1, 2, 3`.

Sources: Haruo Hosoya, *Topological Index. A Newly Proposed Quantity Characterizing the
Topological Nature of Structural Isomers of Saturated Hydrocarbons*, Bulletin of the Chemical
Society of Japan 44(9) (1971) 2332–2339, https://doi.org/10.1246/bcsj.44.2332; Ivan Gutman and
Oskar E. Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986,
https://doi.org/10.1007/978-3-642-70982-1. -/
public theorem_wanted extremal_hosoyaMatchingIndex_of_isTree (n : ℕ) (T : SimpleGraph (Fin n))
    (hT : T.IsTree) :
    n ≤ hosoyaMatchingIndex T ∧ hosoyaMatchingIndex T ≤ Nat.fib (n + 1) ∧
      (4 ≤ n → (hosoyaMatchingIndex T = n ↔
        ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c))) ∧
      (4 ≤ n → (hosoyaMatchingIndex T = Nat.fib (n + 1) ↔
        Nonempty (T ≃g SimpleGraph.pathGraph n))) ∧
      (n ≤ 3 → (∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c)) ∧
        Nonempty (T ≃g SimpleGraph.pathGraph n) ∧
        hosoyaMatchingIndex T = n ∧ hosoyaMatchingIndex T = Nat.fib (n + 1))

end WantedExt.Chemistry.ChemicalGraphTheory
