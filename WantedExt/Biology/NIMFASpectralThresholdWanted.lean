/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.LevinsNetwork
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Domains.Biology.NIMFASpectralThresholdNimfaSpectralThreshold

/-!
# NIMFA equations and their spectral epidemic threshold

The N-intertwined mean-field approximation (NIMFA) of SIS epidemics on a graph, stated as the
network Levins model `LevinsNetwork.IsSolution (β • A) (fun _ => δ)`: its equations and steady
states. The theorem `nimfa_spectral_threshold` is proved in
`Domains.Biology.NIMFASpectralThresholdNimfaSpectralThreshold`.
-/

@[expose] public section

namespace WantedExt.Biology.NIMFASpectralThresholdWanted

open Filter Topology Matrix MathlibExt.Biology.Ecology

open Classical in
/-- **NIMFA equations and their steady states.** For a finite simple undirected graph with
adjacency matrix `A`, infection rate `β > 0` and recovery rate
`δ > 0`, put `τ = β / δ`. The NIMFA system is `LevinsNetwork.IsSolution (β • A) (fun _ => δ)`
(the network Levins model with colonization matrix `β • A` and extinction rates `δ`): a
function `v` solves it if and only if, for every `t ≥ 0` and every node `i`,
`v̇ᵢ = -δ vᵢ + β (1 - vᵢ) ∑ⱼ aᵢⱼ vⱼ`. Every equilibrium `E` satisfies
`Eᵢ = 1 - 1 / (1 + τ ∑ⱼ aᵢⱼ Eⱼ)` for every `i`.

Solutions are defined for all nonnegative times, with the two-sided derivative of
`LevinsNetwork.IsSolution` at every `t ≥ 0`, including `t = 0`.

Source: B. Prasse and P. Van Mieghem, "Time-dependent solution of the NIMFA equations around
the epidemic threshold", Journal of Mathematical Biology 81 (2020), 1299–1355,
https://doi.org/10.1007/s00285-020-01542-6, Section 1 (Definition 1 and equation (1), the
homogeneous NIMFA (4), and the steady state of Definition 2, equation (3)). -/
theorem_wanted nimfa_equations {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (β δ : ℝ) (hβ : 0 < β) (hδ : 0 < δ) :
    let A := G.adjMatrix ℝ
    let C := β • A
    let e := fun _ : V => δ
    let τ := β / δ
    (∀ v : ℝ → V → ℝ, LevinsNetwork.IsSolution C e v ↔
      ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => v s i)
        (-δ * v t i + β * (1 - v t i) * ∑ j, A i j * v t j) t) ∧
    (∀ E : V → ℝ, LevinsNetwork.field C e E = 0 →
      ∀ i, E i = 1 - 1 / (1 + τ * ∑ j, A i j * E j))

end WantedExt.Biology.NIMFASpectralThresholdWanted
