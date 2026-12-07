/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Finite

namespace SimpleGraph

open Classical in
/-- Every finite simple graph of maximum degree `Δ` has a `d`-defective colouring with
`⌈(Δ + 1) / (d + 1)⌉` available colours: each vertex has at most `d` neighbours of its own
colour. Here `d : ℕ` expresses the nonnegative integer defect bound, and natural-number
division `(Δ + d + 1) / (d + 1)` equals this ceiling since `d + 1 > 0`.

The palette `Fin k` is a relabelling of `{1, …, k}`; every colour need not be used.
For `d = 0`, the neighbour bound is precisely proper colouring. Connectedness and distinct
polynomially bounded vertex identifiers describe the distributed setting and are unnecessary
for this existence result, which holds for every finite simple graph, including the empty graph.

Sources: L. Lovász, "On decomposition of graphs", Studia Scientiarum Mathematicarum
Hungarica 1 (1966); F. Kuhn, "Weak Graph Colorings: Distributed Algorithms and Applications",
SPAA 2009. -/
theorem_wanted exists_defectiveColoring (V : Type*) [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    ∃ c : V → Fin ((G.maxDegree + d + 1) / (d + 1)), ∀ v : V,
      ((G.neighborFinset v).filter fun u => c u = c v).card ≤ d

end SimpleGraph
