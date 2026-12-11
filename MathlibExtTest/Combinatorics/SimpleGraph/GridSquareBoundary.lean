/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Combinatorics.SimpleGraph.GridSquareBoundary

open SimpleGraph SimpleGraph.GridSquare Finset

-- Enumerate outside neighbours using the path-product adjacency, not the four-strip formula.
private def near {n : ℕ} (x y : Fin n × Fin n) : Bool :=
  decide (((x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val) ∧ x.2 = y.2) ∨
    ((x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val) ∧ x.1 = y.1))

private theorem near_spec {n : ℕ} (x y : Fin n × Fin n) :
    near x y = true ↔ (pathGraph n □ pathGraph n).Adj x y := by
  simp [near, boxProd_adj, pathGraph_adj]

private def outside {n : ℕ} (S : Finset (Fin n × Fin n)) :=
  univ.filter (fun p ↦ p ∉ S ∧ ∃ q ∈ S, near q p)

#guard (square 0 2).card = 0
#guard (outside (square 0 2)).card = 0
#guard (outside (square 1 0)).card = 4
#guard (square 3 1).card = 9 && (outside (square 3 1)).card = 12
#guard ((4, 2) : Fin 6 × Fin 6) ∈ outside (square 3 1)
#guard ((4, 4) : Fin 6 × Fin 6) ∉ outside (square 3 1)

example : ((pathGraph 6 □ pathGraph 6).externalNeighborSet (square 3 1)).ncard = 12 :=
  (square_counts 3 1 (by decide)).2

example (M : ℕ) : ∃ n ≥ M, ¬(pathGraph n □ pathGraph n).IsUniformVertexExpander (1 / 10) :=
  arbitrarily_large_bad_grids _ (by norm_num) M
