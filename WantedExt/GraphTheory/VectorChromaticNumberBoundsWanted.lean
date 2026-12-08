/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import MathlibExt.Combinatorics.SimpleGraph.VectorColoring

/-!
# Bounds on the vector chromatic numbers

The vector and strict vector chromatic numbers lie between the clique number and the
chromatic number.
-/

@[expose] public section

namespace SimpleGraph

/-- For a finite simple graph with at least one edge, the clique number, the vector and
strict vector chromatic numbers, and the chromatic number satisfy
`ω(G) ≤ χ_v(G) ≤ χ_sv(G) ≤ χ(G)`. The chromatic number is Mathlib's `chromaticNumber`
(in `ℕ∞`), finite for a finite graph, read here via `ENat.toNat`.

Source: D. Karger, R. Motwani, M. Sudan, "Approximate Graph Coloring by Semidefinite
Programming", Journal of the ACM 45 (1998), https://arxiv.org/abs/cs/9812008. -/
theorem_wanted vectorChromaticNumber_bounds {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hE : ∃ i j, G.Adj i j) :
    (G.cliqueNum : ℝ) ≤ G.vectorChromaticNumber ∧
      G.vectorChromaticNumber ≤ G.strictVectorChromaticNumber ∧
      G.strictVectorChromaticNumber ≤ (G.chromaticNumber.toNat : ℝ)

end SimpleGraph
