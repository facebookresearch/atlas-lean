/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Domains.Chemistry.SpectralMolecularGraphTheory.SpectralInvariants

/-! # McClelland's upper bound on graph and π-electron energy -/

@[expose] public section

open Domains.Chemistry.SpectralMolecularGraphTheory

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

/-- **McClelland's bounds on graph energy.** Let `G` be a finite simple graph with `n` vertices,
`m` edges, adjacency matrix `A` and energy `E(G) = ∑ |λ_i|`. Then
`√(2 m + n (n - 1) |det A|^(2/n)) ≤ E(G) ≤ √(2 m n)`, with the real power `|det A|^(2/n)`.

* Equality in the upper bound holds iff `m = 0` or `G ≅ (n/2) K₂`, a perfect matching (every
  vertex has degree exactly `1`, which forces `n` even).
* Equality in the lower bound holds iff `n ≤ 2`, or `m = 0`, or `G ≅ (n/2) K₂`.

For `n = 0` both sides vanish (Lean reads `|det A|^(2/0)` as `1` but `n (n - 1) = 0`), so the
source's `n ≥ 1` is not needed.

Sources: B. J. McClelland, *Properties of the Latent Roots of a Matrix: The Estimation of
π-Electron Energies*, J. Chem. Phys. 54(2) (1971) 640–643, https://doi.org/10.1063/1.1674889;
Ivan Gutman and Oskar E. Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986,
https://doi.org/10.1007/978-3-642-70982-1. -/
public theorem_wanted mcclelland_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Real.sqrt (2 * (G.edgeFinset.card : ℝ) +
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
          |(G.adjMatrix ℝ).det| ^ ((2 : ℝ) / (Fintype.card V : ℝ))) ≤ graphEnergy G ∧
      graphEnergy G ≤ Real.sqrt (2 * (G.edgeFinset.card : ℝ) * (Fintype.card V : ℝ)) ∧
      (graphEnergy G = Real.sqrt (2 * (G.edgeFinset.card : ℝ) * (Fintype.card V : ℝ)) ↔
        G.edgeFinset.card = 0 ∨ G.IsRegularOfDegree 1) ∧
      (Real.sqrt (2 * (G.edgeFinset.card : ℝ) +
          (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
            |(G.adjMatrix ℝ).det| ^ ((2 : ℝ) / (Fintype.card V : ℝ))) = graphEnergy G ↔
        Fintype.card V ≤ 2 ∨ G.edgeFinset.card = 0 ∨ G.IsRegularOfDegree 1)

end WantedExt.Chemistry.SpectralMolecularGraphTheory
