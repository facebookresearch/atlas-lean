/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.MinimumWienerConnectorDefs
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Entringer–Jackson–Snyder extremal Wiener index theorem for trees

Among trees with `n` vertices the Wiener index lies between `(n - 1)²` and `binom(n + 1, 3)`;
the star is the unique minimizer and the path the unique maximizer, up to isomorphism.
-/

@[expose] public section

namespace WantedExt.Chemistry.ChemicalGraphTheory

open MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector (wienerIndex)

/-- **Wiener index of the star.** For every vertex `r` of `Fin n` (so `n ≥ 1`), the star graph
`SimpleGraph.starGraph r`, in which `r` is adjacent to every other vertex and there are no other
edges, is the star `S_n = K_{1, n - 1}`, and its Wiener index
`W(S_n) = ∑_{u < v} d(u, v)` (`wienerIndex (starGraph r) Finset.univ`) equals `(n - 1)²`.

Sources: Roger C. Entringer, D. E. Jackson and D. A. Snyder, *Distance in graphs*,
Czechoslovak Mathematical Journal 26(2) (1976) 283–296,
https://doi.org/10.21136/cmj.1976.101401. -/
public theorem_wanted wienerIndex_starGraph (n : ℕ) (r : Fin n) :
    wienerIndex (SimpleGraph.starGraph r) Finset.univ = (n - 1) ^ 2

/-- **Wiener index of the path.** The path `P_n` on `Fin n` (`SimpleGraph.pathGraph n`, with
`i` adjacent to `i + 1`) has Wiener index `W(P_n) = binom(n + 1, 3)`, and
`binom(n + 1, 3) = (n - 1) n (n + 1) / 6`, stated without division as
`6 binom(n + 1, 3) = (n - 1) n (n + 1)` (natural-number subtraction is harmless here, both
sides being `0` for `n = 0`).

Sources: Roger C. Entringer, D. E. Jackson and D. A. Snyder, *Distance in graphs*,
Czechoslovak Mathematical Journal 26(2) (1976) 283–296,
https://doi.org/10.21136/cmj.1976.101401. -/
public theorem_wanted wienerIndex_pathGraph (n : ℕ) :
    wienerIndex (SimpleGraph.pathGraph n) Finset.univ = (n + 1).choose 3 ∧
      6 * (n + 1).choose 3 = (n - 1) * n * (n + 1)

/-- **Entringer–Jackson–Snyder extremal Wiener index theorem for trees.** Let `T` be a tree on
`Fin n` (so `n ≥ 1`) with Wiener index `W(T) = ∑_{u < v} d(u, v)`, the sum over unordered pairs
of distinct vertices of the path distance (`wienerIndex T Finset.univ`). Then

`(n - 1)² = W(S_n) ≤ W(T) ≤ W(P_n) = binom(n + 1, 3)`

(the values of `W(S_n)` and `W(P_n)` are `wienerIndex_starGraph` and `wienerIndex_pathGraph`).
For `n ≥ 4`, equality on the left holds if and only if `T` is isomorphic to the star
`K_{1, n - 1}` (to `SimpleGraph.starGraph c` for some vertex `c`), and equality on the right if
and only if `T` is isomorphic to the path `P_n`. For `n ≤ 3` there is exactly one tree up to
isomorphism, which is both the star and the path, and both bounds are equalities (with values
`0, 1, 4` for `n = 1, 2, 3`).

Sources: Roger C. Entringer, D. E. Jackson and D. A. Snyder, *Distance in graphs*,
Czechoslovak Mathematical Journal 26(2) (1976) 283–296,
https://doi.org/10.21136/cmj.1976.101401; Harry Wiener, *Structural Determination of Paraffin
Boiling Points*, Journal of the American Chemical Society 69(1) (1947) 17–20,
https://doi.org/10.1021/ja01193a005. -/
public theorem_wanted extremal_wienerIndex_of_isTree (n : ℕ) (T : SimpleGraph (Fin n))
    (hT : T.IsTree) :
    (n - 1) ^ 2 ≤ wienerIndex T Finset.univ ∧
      wienerIndex T Finset.univ ≤ (n + 1).choose 3 ∧
      (4 ≤ n → (wienerIndex T Finset.univ = (n - 1) ^ 2 ↔
        ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c))) ∧
      (4 ≤ n → (wienerIndex T Finset.univ = (n + 1).choose 3 ↔
        Nonempty (T ≃g SimpleGraph.pathGraph n))) ∧
      (n ≤ 3 → (∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c)) ∧
        Nonempty (T ≃g SimpleGraph.pathGraph n) ∧
        wienerIndex T Finset.univ = (n - 1) ^ 2 ∧
        wienerIndex T Finset.univ = (n + 1).choose 3)

end WantedExt.Chemistry.ChemicalGraphTheory
