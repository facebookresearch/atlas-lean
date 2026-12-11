/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EquiangularLines.Multiplicity
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The upper bound for graphs with a positive semidefinite Gram form

Let $\mu > 0$ and let $G$ be a graph of maximum degree at most $\Delta$ whose matrix
$\mu I - A_G + J/2$ is positive semidefinite of rank at most $d$. Either $|V(G)|$ exceeds
$d + 1$ by at most $\varepsilon |V(G)|$ plus a constant, or the largest adjacency eigenvalue of
$G$ is at most $\mu$, some graph has spectral radius exactly $\mu$, and
$|V(G)|(k - 1) \le k(d - 1)$ for every lower bound $k$ on the number of vertices of such graphs.

Source: Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, *Equiangular lines with a fixed
angle*, Ann. of Math. (2) 194 (2021), 729–743, proof of Theorem 1.2 in Section 3.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.EquiangularLines

open Matrix

/-- **Upper bound from the Gram form.** Let $\mu > 0$, $\Delta \in \mathbb{N}$, $\varepsilon > 0$,
and let $k \in \mathbb{N}$ be such that every simple graph whose adjacency matrix has spectral
radius $\mu$ has at least $k$ vertices. There is $C \in \mathbb{N}$ such that every finite simple
graph $G$ of maximum degree at most $\Delta$ whose matrix $\mu I - A_G + J/2$ is positive
semidefinite of rank at most $d$ satisfies $|V| \le d + 1 + \varepsilon |V| + C$, or else
$|V|(k - 1) \le k(d - 1)$ and some simple graph has spectral radius $\mu$.

Source: Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, *Equiangular lines with a fixed
angle*, Ann. of Math. (2) 194 (2021), proof of Theorem 1.2 (this two-case form is derived
here from that proof). -/
theorem exists_card_le_of_gramForm {μ : ℝ} (hμ : 0 < μ) (Δ : ℕ) {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    (hk : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      spectralRadius ℝ (H.adjMatrix ℝ) = ENNReal.ofReal μ → k ≤ m) :
    ∃ C : ℕ, ∀ (d : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (∀ v, G.degree v ≤ Δ) → (gramForm G μ).PosSemidef →
      (gramForm G μ).rank ≤ d →
      (Fintype.card V : ℝ) ≤ d + 1 + ε * Fintype.card V + C ∨
        ((Fintype.card V : ℝ) * (k - 1) ≤ k * ((d : ℝ) - 1) ∧
          ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj),
            spectralRadius ℝ (H.adjMatrix ℝ) = ENNReal.ofReal μ) := by
  sorry

end MathlibExt.Combinatorics.EquiangularLines
