/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EquiangularLines.GraphSpectrum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Sublinear eigenvalue multiplicity in connected bounded-degree graphs

Fix $\Delta, p \in \mathbb{N}$ and $\mu > 0$. If a connected graph $G$ on $n$ vertices has maximum
degree at most $\Delta$, and every subspace on which $x^\top A_G x > \mu\, x^\top x$ for all
nonzero $x$ has dimension at most $p$ (that is, $A_G$ has at most $p$ eigenvalues greater than
$\mu$), then the multiplicity of $\mu$ as an eigenvalue of $A_G$ is $o(n)$.

This is the form of Theorem 2.2 of Jiang–Tidor–Yao–Zhang–Zhao used in the proof of their main
theorem; the source proves the sharper bound $O_{\Delta,p}(n / \log\log n)$ by the same argument
(deleting an $r_1$-net and the vertices with large local spectral radius, then counting closed
walks of length $2 r_2$), and the $o(n)$ form needs only fixed radii $r_1$, $r_2$.

Source: Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, *Equiangular lines with a fixed
angle*, Ann. of Math. (2) 194 (2021), 729–743, Section 4.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.EquiangularLines

open Matrix

/-- **Sublinear eigenvalue multiplicity.** Fix $\Delta, p \in \mathbb{N}$, $\mu > 0$ and
$\varepsilon > 0$. There is $n_0$ such that for every connected finite simple graph $G$ with at
least $n_0$ vertices and maximum degree at most $\Delta$, in which every subspace $W$ with
$x^\top A_G x > \mu\, x^\top x$ for all nonzero $x \in W$ has dimension at most $p$, one has
$\dim\ker(\mu I - A_G) \le \varepsilon\, |V(G)|$.

Source: Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, *Equiangular lines with a fixed
angle*, Ann. of Math. (2) 194 (2021), Theorem 2.2 (the source proves the bound
$O_{\Delta,p}(n/\log\log n)$; this $o(n)$ form is derived here by the same argument). -/
theorem exists_finrank_ker_le (Δ p : ℕ) {μ : ℝ} (hμ : 0 < μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → (∀ v, G.degree v ≤ Δ) →
      (∀ W : Submodule ℝ (V → ℝ),
        (∀ x ∈ W, x ≠ 0 → μ * (x ⬝ᵥ x) < adjQuad G x) → Module.finrank ℝ W ≤ p) →
      n₀ ≤ Fintype.card V →
      (Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (μ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ))) :
        ℝ) ≤ ε * Fintype.card V := by
  sorry

end MathlibExt.Combinatorics.EquiangularLines
