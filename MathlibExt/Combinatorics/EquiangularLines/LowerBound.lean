/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EquiangularLines.GraphSpectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The lower-bound construction

Let $\mu > 0$ and let $H$ be a graph on $k$ vertices with spectral radius $\mu$. For $d \ge 1$,
the disjoint union of $\lfloor (d-1)/(k-1) \rfloor$ copies of $H$ and enough isolated vertices
to reach $(d - 1) + \lfloor (d-1)/(k-1) \rfloor$ vertices has a positive semidefinite matrix
$\mu I - A_G + J/2$ of rank at most $d$.

Source: Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, *Equiangular lines with a fixed
angle*, Ann. of Math. (2) 194 (2021), 729–743, Proposition 3.2.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.EquiangularLines

open Matrix

/-- **Lower-bound graphs.** Let $\mu > 0$, let $H$ be a simple graph on $k$ vertices whose
adjacency matrix has spectral radius $\mu$, and let $d \ge 1$. There is a finite simple graph $G$
on $(d - 1) + \lfloor (d-1)/(k-1) \rfloor$ vertices whose matrix $\mu I - A_G + J/2$ is positive
semidefinite of rank at most $d$.

Source: Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, *Equiangular lines with a fixed
angle*, Ann. of Math. (2) 194 (2021), Proposition 3.2. -/
theorem exists_graph_gramForm_of_spectralRadius {μ : ℝ} (hμ : 0 < μ) {k : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hH : spectralRadius ℝ (H.adjMatrix ℝ) = ENNReal.ofReal μ) {d : ℕ} (hd : 1 ≤ d) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = (d - 1) + (d - 1) / (k - 1) ∧ (gramForm G μ).PosSemidef ∧
        (gramForm G μ).rank ≤ d := by
  sorry

end MathlibExt.Combinatorics.EquiangularLines
