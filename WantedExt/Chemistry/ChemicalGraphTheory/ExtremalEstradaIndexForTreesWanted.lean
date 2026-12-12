/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Deng's extremal Estrada index theorem for trees

Among trees with `n` vertices, the Estrada index `∑_i e^{λ_i}` of the adjacency spectrum is
minimized uniquely by the path and maximized uniquely by the star.
-/

@[expose] public section

namespace WantedExt.Chemistry.ChemicalGraphTheory

/-- **Estrada index.** For a finite simple graph `G` on `Fin n` with adjacency eigenvalues
`λ_1, …, λ_n` listed with multiplicity (`Matrix.IsHermitian.eigenvalues` of the real symmetric
adjacency matrix `SimpleGraph.adjMatrix ℝ`), the Estrada index `EE(G) = ∑_i e^{λ_i}`, which is
the trace of the matrix exponential `e^A`.

Sources: Hanyuan Deng, *A proof of a conjecture on the Estrada index*, MATCH Communications in
Mathematical and in Computer Chemistry 62 (2009) 599–606. -/
noncomputable def estradaSpectralIndex {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ℝ :=
  ∑ i : Fin n, Real.exp ((G.isHermitian_adjMatrix ℝ).eigenvalues i)

/-- **Estrada index of the path.** The path `P_n` on `Fin n` (`SimpleGraph.pathGraph n`) has
`EE(P_n) = ∑_{j = 1}^{n} exp(2 cos(π j / (n + 1)))` (written with `j + 1` for
`j = 0, …, n - 1`); both sides are `0` for `n = 0`.

Sources: Hanyuan Deng, *A proof of a conjecture on the Estrada index*, MATCH Communications in
Mathematical and in Computer Chemistry 62 (2009) 599–606. -/
public theorem_wanted estradaSpectralIndex_pathGraph (n : ℕ) :
    estradaSpectralIndex (SimpleGraph.pathGraph n) =
      ∑ j ∈ Finset.range n, Real.exp (2 * Real.cos (Real.pi * ((j : ℝ) + 1) / ((n : ℝ) + 1)))

/-- **Estrada index of the star.** For `n ≥ 2` and every vertex `r` of `Fin n`, the star
`SimpleGraph.starGraph r = K_{1, n - 1}` has `EE(K_{1, n - 1}) = n - 2 + 2 cosh √(n - 1)`
(its adjacency eigenvalues are `±√(n - 1)` and `0` with multiplicity `n - 2`).

Sources: Kinkar Ch. Das and Sang-Gu Lee, *On the Estrada index conjecture*, Linear Algebra and
its Applications 431(8) (2009) 1351–1359, https://doi.org/10.1016/j.laa.2009.05.007. -/
public theorem_wanted estradaSpectralIndex_starGraph (n : ℕ) (r : Fin n) (hn : 2 ≤ n) :
    estradaSpectralIndex (SimpleGraph.starGraph r) =
      (n : ℝ) - 2 + 2 * Real.cosh (Real.sqrt ((n : ℝ) - 1))

/-- **Deng's extremal Estrada index theorem for trees.** For every tree `T` on `Fin n` (so
`n ≥ 1`) and every vertex `r`,

`EE(P_n) ≤ EE(T) ≤ EE(K_{1, n - 1})`,

where `EE` is the Estrada index, `P_n` the path `SimpleGraph.pathGraph n` and `K_{1, n - 1}`
the star `SimpleGraph.starGraph r` (all centres give isomorphic stars; the closed forms are
`estradaSpectralIndex_pathGraph` and `estradaSpectralIndex_starGraph`). For `n ≥ 4`, equality
on the left holds if and only if `T` is isomorphic to `P_n`, and equality on the right if and
only if `T` is isomorphic to `K_{1, n - 1}` (to `SimpleGraph.starGraph c` for some vertex `c`).
For `n ≤ 3` the path and the star coincide, and `T` is isomorphic to both.

Sources: Hanyuan Deng, *A proof of a conjecture on the Estrada index*, MATCH Communications in
Mathematical and in Computer Chemistry 62 (2009) 599–606; Kinkar Ch. Das and Sang-Gu Lee,
*On the Estrada index conjecture*, Linear Algebra and its Applications 431(8) (2009) 1351–1359,
https://doi.org/10.1016/j.laa.2009.05.007. -/
public theorem_wanted extremal_estradaSpectralIndex_of_isTree (n : ℕ) (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] (r : Fin n) (hT : T.IsTree) :
    estradaSpectralIndex (SimpleGraph.pathGraph n) ≤ estradaSpectralIndex T ∧
      estradaSpectralIndex T ≤ estradaSpectralIndex (SimpleGraph.starGraph r) ∧
      (4 ≤ n → (estradaSpectralIndex T = estradaSpectralIndex (SimpleGraph.pathGraph n) ↔
        Nonempty (T ≃g SimpleGraph.pathGraph n))) ∧
      (4 ≤ n → (estradaSpectralIndex T = estradaSpectralIndex (SimpleGraph.starGraph r) ↔
        ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c))) ∧
      (n ≤ 3 → Nonempty (T ≃g SimpleGraph.pathGraph n) ∧
        ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c))

end WantedExt.Chemistry.ChemicalGraphTheory
