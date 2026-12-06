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

/-!
# NIMFA equations and their spectral epidemic threshold

The N-intertwined mean-field approximation (NIMFA) of SIS epidemics on a graph, stated as the
network Levins model `LevinsNetwork.IsSolution (β • A) (fun _ => δ)`: its equations and steady
states, and its threshold at `τ = β / δ = 1 / λ₁`.
-/

@[expose] public section

namespace WantedExt.Biology.NIMFASpectralThresholdWanted

open Filter Topology Matrix MathlibExt.Biology.Ecology

open Classical in
/-- **NIMFA equations and their steady states.** For a finite connected simple undirected graph
with at least two vertices and adjacency matrix `A`, infection rate `β > 0` and recovery rate
`δ > 0`, put `τ = β / δ`. The NIMFA system is `LevinsNetwork.IsSolution (β • A) (fun _ => δ)`
(the network Levins model with colonization matrix `β • A` and extinction rates `δ`): a
function `v` solves it if and only if, for every `t ≥ 0` and every node `i`,
`v̇ᵢ = -δ vᵢ + β (1 - vᵢ) ∑ⱼ aᵢⱼ vⱼ`. Every nonzero equilibrium `E` in the cube `[0, 1]ⁿ`
satisfies `Eᵢ = 1 - 1 / (1 + τ ∑ⱼ aᵢⱼ Eⱼ)` for every `i`.

Solutions are defined for all nonnegative times, with the two-sided derivative of
`LevinsNetwork.IsSolution` at every `t ≥ 0`, including `t = 0`.

Sources: B. Prasse and P. Van Mieghem, "Time-dependent solution of the NIMFA equations around
the epidemic threshold", Journal of Mathematical Biology (2020),
https://doi.org/10.1007/s00285-020-01542-6;
P. Van Mieghem, J. Omic and R. Kooij, "Virus spread in networks", IEEE/ACM Transactions on
Networking 17 (2009), 1–14; A. Lajmanovich and J. A. Yorke, "A deterministic model for gonorrhea
in a nonhomogeneous population", Mathematical Biosciences 28 (1976), 221–236. -/
theorem_wanted nimfa_equations {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (β δ : ℝ) (hβ : 0 < β) (hδ : 0 < δ) :
    let A := G.adjMatrix ℝ
    let C := β • A
    let e := fun _ : V => δ
    let τ := β / δ
    (∀ v : ℝ → V → ℝ, LevinsNetwork.IsSolution C e v ↔
      ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => v s i)
        (-δ * v t i + β * (1 - v t i) * ∑ j, A i j * v t j) t) ∧
    (∀ E : V → ℝ, (∀ i, E i ∈ Set.Icc (0 : ℝ) 1) → E ≠ 0 →
      LevinsNetwork.field C e E = 0 →
      ∀ i, E i = 1 - 1 / (1 + τ * ∑ j, A i j * E j))

open Classical in
/-- **Spectral epidemic threshold of the NIMFA equations.** For a finite connected simple
undirected graph with at least two vertices and adjacency matrix `A`, infection rate `β > 0` and
recovery rate `δ > 0`, put `τ = β / δ` and `τc = 1 / λ₁`, where `λ₁` is the adjacency spectral
radius, and let the NIMFA system be `LevinsNetwork.IsSolution (β • A) (fun _ => δ)`. Then
`λ₁ > 0` is an eigenvalue of `A` and every eigenvalue has real part at most `λ₁`. At and below
`τc`, zero is the only equilibrium in the cube `[0, 1]ⁿ` and attracts every solution starting
in the cube. Above `τc`, a unique interior equilibrium attracts every nonzero cube-starting
solution, and zero is Lyapunov unstable, even relative to the cube. For a `k`-regular graph,
`λ₁ = k` and the endemic equilibrium has every coordinate `1 - 1 / (τ * k)`.

The reciprocal threshold assumes at least two vertices, excluding the connected isolated
singleton whose adjacency spectral radius is zero. Solutions are defined for all nonnegative
times, with the two-sided derivative of `LevinsNetwork.IsSolution` at every `t ≥ 0`. Instability is
expressed by solutions from arbitrarily small nonzero initial infections leaving a fixed
neighborhood of zero in the finite-dimensional sup norm.

Sources: B. Prasse and P. Van Mieghem, "Time-dependent solution of the NIMFA equations around
the epidemic threshold", Journal of Mathematical Biology (2020),
https://doi.org/10.1007/s00285-020-01542-6;
P. Van Mieghem, J. Omic and R. Kooij, "Virus spread in networks", IEEE/ACM Transactions on
Networking 17 (2009), 1–14; A. Lajmanovich and J. A. Yorke, "A deterministic model for gonorrhea
in a nonhomogeneous population", Mathematical Biosciences 28 (1976), 221–236. -/
theorem_wanted nimfa_spectral_threshold {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (β δ : ℝ) (hβ : 0 < β) (hδ : 0 < δ) :
    let A := G.adjMatrix ℝ
    let C := β • A
    let e := fun _ : V => δ
    let τ := β / δ
    let ρ := (spectralRadius ℂ (A.map (algebraMap ℝ ℂ))).toReal
    let τc := 1 / ρ
    (0 < ρ ∧ (ρ : ℂ) ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) ∧
      ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), μ.re ≤ ρ) ∧
    (τ ≤ τc →
      (∀ E : V → ℝ, (∀ i, E i ∈ Set.Icc (0 : ℝ) 1) →
        (LevinsNetwork.field C e E = 0 ↔ E = 0)) ∧
      ∀ v : ℝ → V → ℝ, LevinsNetwork.IsSolution C e v →
        (∀ i, v 0 i ∈ Set.Icc (0 : ℝ) 1) → Tendsto v atTop (𝓝 0)) ∧
    (τc < τ →
      (∃ E : V → ℝ, (∀ i, E i ∈ Set.Ioo (0 : ℝ) 1) ∧
        LevinsNetwork.field C e E = 0 ∧
        (∀ E' : V → ℝ, (∀ i, E' i ∈ Set.Icc (0 : ℝ) 1) → E' ≠ 0 →
          LevinsNetwork.field C e E' = 0 → E' = E) ∧
        (∀ v : ℝ → V → ℝ, LevinsNetwork.IsSolution C e v →
          (∀ i, v 0 i ∈ Set.Icc (0 : ℝ) 1) → v 0 ≠ 0 → Tendsto v atTop (𝓝 E)) ∧
        ∀ k : ℕ, G.IsRegularOfDegree k → ∀ i, E i = 1 - 1 / (τ * k)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η →
        ∃ v : ℝ → V → ℝ, LevinsNetwork.IsSolution C e v ∧
          (∀ i, v 0 i ∈ Set.Icc (0 : ℝ) 1) ∧ v 0 ≠ 0 ∧ ‖v 0‖ < η ∧
          ∃ t : ℝ, 0 ≤ t ∧ ε ≤ ‖v t‖) ∧
    (∀ k : ℕ, G.IsRegularOfDegree k → ρ = k)

end WantedExt.Biology.NIMFASpectralThresholdWanted
