/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.RamanujanDefinitions

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

-- The finite Ramanujan API tests eigenvalue values and supplies connectedness.
example {d : ℕ} (h : G.IsRamanujan d) (i : V)
    (hd : (G.isHermitian_adjMatrix (R := ℝ)).eigenvalues i ≠ (d : ℝ))
    (hneg : (G.isHermitian_adjMatrix (R := ℝ)).eigenvalues i ≠ -(d : ℝ)) :
    G.Connected ∧ |(G.isHermitian_adjMatrix (R := ℝ)).eigenvalues i| ≤
      2 * Real.sqrt ((d : ℝ) - 1) :=
  ⟨h.1, h.2.2 i hd hneg⟩

-- The bipartite API needs only an interior rank, even if its eigenvalue is `d` or `-d`.
example {d : ℕ} (h : G.IsBipartiteRamanujan d) (i : Fin (Fintype.card V))
    (hi : 0 < i.val) (hj : i.val + 1 < Fintype.card V) :
    |(G.isHermitian_adjMatrix (R := ℝ)).eigenvalues₀ i| ≤ 2 * Real.sqrt ((d : ℝ) - 1) :=
  h.2.2 i hi hj

-- On at most two vertices neither rank can be strictly between the extremal ranks.
example {d : ℕ} (hreg : G.IsRegularOfDegree d) (hbi : G.IsBipartite)
    (hcard : Fintype.card V ≤ 2) : G.IsBipartiteRamanujan d := by
  refine ⟨hreg, hbi, ?_⟩
  intro i hi hj
  omega

end SimpleGraph
