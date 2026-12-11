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
public import Domains.Biology.Epidemiology.NIMFASpectralThresholdNimfaEquations

/-!
# NIMFA equations and their spectral epidemic threshold

The N-intertwined mean-field approximation (NIMFA) of SIS epidemics on a graph, stated as the
network Levins model `LevinsNetwork.IsSolution (β • A) (fun _ => δ)`: the spectral facts about
its colonization matrix `β • A`. The theorem `nimfa_equations` is proved in
`Domains.Biology.NIMFASpectralThresholdNimfaEquations`.
-/

@[expose] public section

namespace WantedExt.Biology.NIMFASpectralThresholdWanted

open Filter Topology Matrix MathlibExt.Biology.Ecology

open Classical in
/-- **Spectral epidemic threshold of the NIMFA equations.** For a finite connected simple
undirected graph with at least two vertices and adjacency matrix `A`, infection rate `β > 0` and
recovery rate `δ > 0`, put `τ = β / δ` and let `ρ` be the adjacency spectral radius. Then
`ρ > 0` is an eigenvalue of `A` and every eigenvalue has real part at most `ρ`; the NIMFA
colonization matrix `β • A` is irreducible; the persistence number of the network Levins model
`LevinsNetwork.IsSolution (β • A) (fun _ => δ)`, its basic reproduction number, is `τ * ρ`; and
for a `k`-regular graph `ρ = k`.

The graph has at least two vertices, excluding the connected isolated singleton whose adjacency
spectral radius is zero.

Source: B. Prasse and P. Van Mieghem, "Time-dependent solution of the NIMFA equations around
the epidemic threshold", Journal of Mathematical Biology 81 (2020), 1299–1355,
https://doi.org/10.1007/s00285-020-01542-6, Section 1 (`R₀ = ρ(S⁻¹B)` for NIMFA (1), with
`S = δ I` and `B = β A` for homogeneous NIMFA (4)). -/
theorem_wanted nimfa_spectral_threshold {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (β δ : ℝ) (hβ : 0 < β) (hδ : 0 < δ) :
    let A := G.adjMatrix ℝ
    let C := β • A
    let e := fun _ : V => δ
    let τ := β / δ
    let ρ := (spectralRadius ℂ (A.map (algebraMap ℝ ℂ))).toReal
    (0 < ρ ∧ (ρ : ℂ) ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) ∧
      ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), μ.re ≤ ρ) ∧
    C.IsIrreducible ∧
    LevinsNetwork.persistenceNumber C e = τ * ρ ∧
    (∀ k : ℕ, G.IsRegularOfDegree k → ρ = k)

end WantedExt.Biology.NIMFASpectralThresholdWanted
