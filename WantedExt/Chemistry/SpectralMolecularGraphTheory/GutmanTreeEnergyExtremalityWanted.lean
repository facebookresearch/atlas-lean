/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Domains.Chemistry.SpectralMolecularGraphTheory.SpectralInvariants

/-! # Gutman's tree energy extremality theorem -/

@[expose] public section

open Domains.Chemistry.SpectralMolecularGraphTheory

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

/-- **Gutman's tree energy extremality theorem.** Write `K_{1,n-1}` for the star
`completeBipartiteGraph (Fin 1) (Fin (n - 1))` and `P_n` for the path `SimpleGraph.pathGraph n`,
and `E(G) = ∑ |λ_i|` for the energy. For `n ≥ 1`:

* `E(K_{1,n-1}) = 2 √(n - 1)` and `E(P_n) = ∑_{j=1}^{n} |2 cos (π j / (n + 1))|`;
* every tree `T` on `n` vertices satisfies `E(K_{1,n-1}) ≤ E(T) ≤ E(P_n)`;
* for `n ≥ 4`, `E(T) = E(K_{1,n-1})` iff `T ≅ K_{1,n-1}`, and `E(T) = E(P_n)` iff `T ≅ P_n`;
* for `n ≤ 3` the star and the path coincide (are isomorphic).

The adjacency decidability instances of the star and the path are taken as arguments; the energy
does not depend on them.

Sources: Ivan Gutman, *Acyclic systems with extremal Hückel π-electron energy*, Theor. Chim. Acta
45(2) (1977) 79–87, https://doi.org/10.1007/bf00552542; Ivan Gutman and Oskar E. Polansky,
*Mathematical Concepts in Organic Chemistry*, Springer, 1986,
https://doi.org/10.1007/978-3-642-70982-1. -/
public theorem_wanted gutman_tree_energy_extremality (n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin (n - 1))).Adj]
    [DecidableRel (SimpleGraph.pathGraph n).Adj] :
    1 ≤ n →
      graphEnergy (completeBipartiteGraph (Fin 1) (Fin (n - 1))) =
          2 * Real.sqrt ((n : ℝ) - 1) ∧
        graphEnergy (SimpleGraph.pathGraph n) =
          ∑ j ∈ Finset.Icc 1 n, |2 * Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1))| ∧
        (∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
          T.IsTree → Fintype.card V = n →
            graphEnergy (completeBipartiteGraph (Fin 1) (Fin (n - 1))) ≤ graphEnergy T ∧
            graphEnergy T ≤ graphEnergy (SimpleGraph.pathGraph n) ∧
            (4 ≤ n →
              (graphEnergy T = graphEnergy (completeBipartiteGraph (Fin 1) (Fin (n - 1))) ↔
                Nonempty (T ≃g completeBipartiteGraph (Fin 1) (Fin (n - 1)))) ∧
              (graphEnergy T = graphEnergy (SimpleGraph.pathGraph n) ↔
                Nonempty (T ≃g SimpleGraph.pathGraph n)))) ∧
        (n ≤ 3 →
          Nonempty (completeBipartiteGraph (Fin 1) (Fin (n - 1)) ≃g SimpleGraph.pathGraph n))

end WantedExt.Chemistry.SpectralMolecularGraphTheory
