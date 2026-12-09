/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.LovaszTheta
public import MathlibExt.Combinatorics.SimpleGraph.VectorColoring

/-!
# Strict vector chromatic number and the Lovász theta function

For a finite simple graph with at least one edge, the strict vector chromatic number
equals the Lovász theta function of its complement.
-/

@[expose] public section

namespace SimpleGraph

/-- For a finite simple graph with at least one edge, the strict vector chromatic number
equals the Lovász theta function of the complement: `χ_sv(G) = ϑ(Ḡ)`.

Source: D. Karger, R. Motwani, M. Sudan, "Approximate Graph Coloring by Semidefinite
Programming", Journal of the ACM 45 (1998), Theorem 8.1, https://arxiv.org/abs/cs/9812008. -/
theorem_wanted strictVectorChromaticNumber_eq_lovaszTheta_compl {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hE : ∃ i j, G.Adj i j) :
    G.strictVectorChromaticNumber =
      MathlibExt.Combinatorics.SimpleGraph.LovaszTheta.lovaszTheta Gᶜ

end SimpleGraph
