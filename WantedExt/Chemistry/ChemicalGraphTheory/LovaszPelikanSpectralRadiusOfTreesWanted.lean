/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Lovász–Pelikán spectral radius extremal theorem for trees

Every tree on `n` vertices has adjacency spectral radius between `2 cos(π / (n + 1))`, attained
only by the path, and `√(n - 1)`, attained only by the star.
-/

@[expose] public section

namespace WantedExt.Chemistry.ChemicalGraphTheory

/-- **Largest adjacency eigenvalue.** For a finite simple graph `G` on `Fin n`, the largest
eigenvalue `λ_1(G)` of its real symmetric adjacency matrix (`SimpleGraph.adjMatrix ℝ`), the
supremum over `i` of the eigenvalues `Matrix.IsHermitian.eigenvalues i`, which is their maximum
when `n ≥ 1` (for `n = 0` the supremum of the empty family is `0` by convention). By
Perron–Frobenius it is the adjacency spectral radius.

Sources: L. Lovász and J. Pelikán, *On the eigenvalues of trees*, Periodica Mathematica
Hungarica 3(1–2) (1973) 175–182, https://doi.org/10.1007/bf02018473. -/
noncomputable def largestAdjacencyEigenvalue {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : ℝ :=
  ⨆ i : Fin n, (G.isHermitian_adjMatrix ℝ).eigenvalues i

/-- **Largest eigenvalue of the path.** For `n ≥ 1` the path `P_n` on `Fin n`
(`SimpleGraph.pathGraph n`) has `λ_1(P_n) = 2 cos(π / (n + 1))`.

Sources: L. Lovász and J. Pelikán, *On the eigenvalues of trees*, Periodica Mathematica
Hungarica 3(1–2) (1973) 175–182, https://doi.org/10.1007/bf02018473. -/
public theorem_wanted largestAdjacencyEigenvalue_pathGraph (n : ℕ) (hn : 1 ≤ n) :
    largestAdjacencyEigenvalue (SimpleGraph.pathGraph n) = 2 * Real.cos (Real.pi / ((n : ℝ) + 1))

/-- **Largest eigenvalue of the star.** For every vertex `r` of `Fin n` (so `n ≥ 1`), the star
`SimpleGraph.starGraph r = K_{1, n - 1}` has `λ_1(K_{1, n - 1}) = √(n - 1)`.

Sources: L. Lovász and J. Pelikán, *On the eigenvalues of trees*, Periodica Mathematica
Hungarica 3(1–2) (1973) 175–182, https://doi.org/10.1007/bf02018473. -/
public theorem_wanted largestAdjacencyEigenvalue_starGraph (n : ℕ) (r : Fin n) :
    largestAdjacencyEigenvalue (SimpleGraph.starGraph r) = Real.sqrt ((n : ℝ) - 1)

/-- **Lovász–Pelikán spectral radius extremal theorem for trees.** Let `T` be a tree on `Fin n`
(so `n ≥ 1`) and `λ_1(T)` the largest eigenvalue of its adjacency matrix. Then

`2 cos(π / (n + 1)) = λ_1(P_n) ≤ λ_1(T) ≤ λ_1(K_{1, n - 1}) = √(n - 1)`

(the values for the path and the star are `largestAdjacencyEigenvalue_pathGraph` and
`largestAdjacencyEigenvalue_starGraph`). For `n ≥ 4`, equality on the left holds if and only if
`T` is isomorphic to the path `P_n`, and equality on the right if and only if `T` is isomorphic
to the star `K_{1, n - 1}` (to `SimpleGraph.starGraph c` for some vertex `c`). For `n ≤ 3` the
two trees coincide, `T` is isomorphic to both, and both bounds are equalities (with values
`0, 1, √2` for `n = 1, 2, 3`).

Sources: L. Lovász and J. Pelikán, *On the eigenvalues of trees*, Periodica Mathematica
Hungarica 3(1–2) (1973) 175–182, https://doi.org/10.1007/bf02018473. -/
public theorem_wanted lovasz_pelikan_largestAdjacencyEigenvalue_of_isTree (n : ℕ)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) :
    2 * Real.cos (Real.pi / ((n : ℝ) + 1)) ≤ largestAdjacencyEigenvalue T ∧
      largestAdjacencyEigenvalue T ≤ Real.sqrt ((n : ℝ) - 1) ∧
      (4 ≤ n → (largestAdjacencyEigenvalue T = 2 * Real.cos (Real.pi / ((n : ℝ) + 1)) ↔
        Nonempty (T ≃g SimpleGraph.pathGraph n))) ∧
      (4 ≤ n → (largestAdjacencyEigenvalue T = Real.sqrt ((n : ℝ) - 1) ↔
        ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c))) ∧
      (n ≤ 3 → Nonempty (T ≃g SimpleGraph.pathGraph n) ∧
        (∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c)) ∧
        largestAdjacencyEigenvalue T = 2 * Real.cos (Real.pi / ((n : ℝ) + 1)) ∧
        largestAdjacencyEigenvalue T = Real.sqrt ((n : ℝ) - 1))

end WantedExt.Chemistry.ChemicalGraphTheory
