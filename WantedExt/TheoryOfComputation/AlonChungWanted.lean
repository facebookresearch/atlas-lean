/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.RotationMap

@[expose] public section

namespace AlonChung

open Matrix MathlibExt.Combinatorics
open EndpointMapMultigraph (indicator)

/-- **Induced edges and average degree in a spectral expander (Alon–Chung).**
In an `(N, D, lam)`-graph, a vertex set of density `α` spans at most
`D * N * (α^2 + lam * α * (1 - α)) / 2` induced edges, counted by the convention below.
For a nonempty set, its average induced degree differs from `α * D` by at most
`lam * D * (1 - α)`.

The vertex type is finite and nonempty, `N = |V|`, and the rotation map has degree
`D = |L|`, which may be zero. The spectral hypothesis is `lam ≥ 0` and
`‖A x‖₂ ≤ D * lam * ‖x‖₂` for every mean-zero vector `x`, as expressed by
`IsNDLambdaGraph`; no upper bound on `lam` is required.

The page's count `e(S, S) = 1_Sᵀ A 1_S` is the number of internal ports, including fixed
ports. The induced edge count `E` is half this count: a fixed port (a half-loop) counts as
half an edge, and a two-port loop counts as one edge. For nonempty `S`, the average induced
degree is `2 * E / |S|`, with degrees counted by internal ports in the same convention.

Source: N. Alon and F. R. K. Chung, "Explicit construction of linear sized tolerant networks",
Discrete Mathematics 72(1–3):15–19, 1988, Lemma 2.3, gives the discrepancy for ordinary
undirected edges in adjacency-eigenvalue units.
https://doi.org/10.1016/0012-365X(88)90189-6.

Source: S. Hoory, N. Linial, and A. Wigderson, "Expander graphs and their applications",
Bulletin of the American Mathematical Society 43(4):439–561, 2006, Section 2.4, gives the
mixing lemma and normalized spectral parameter.
https://doi.org/10.1090/S0273-0979-06-01126-8. -/
theorem_wanted alon_chung {V L : Type*} [Fintype V] [Nonempty V] [Fintype L]
    [DecidableEq V] (G : RotationMap V L) (lam : ℝ) (hG : G.IsNDLambdaGraph lam)
    (S : Finset V) :
    let N : ℝ := (Fintype.card V : ℝ)
    let D : ℝ := (Fintype.card L : ℝ)
    let α : ℝ := (S.card : ℝ) / N
    let E : ℝ := (indicator S ⬝ᵥ (G.adjMatrix *ᵥ indicator S)) / 2
    E ≤ (1 / 2 : ℝ) * D * N * (α ^ 2 + lam * α * (1 - α)) ∧
      (S.Nonempty → |2 * E / (S.card : ℝ) - α * D| ≤ lam * D * (1 - α))

end AlonChung
