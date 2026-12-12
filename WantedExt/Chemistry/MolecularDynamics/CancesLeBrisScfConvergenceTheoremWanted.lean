/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Matrix

/-!
# Cancès–Le Bris convergence theorem for Roothaan and optimal-damping SCF iterations

For discretized Hartree–Fock, the Roothaan iteration decreases a two-state energy, so
`‖D_{k+2} - D_k‖ → 0` and its even/odd limit points are either an aufbau solution or a two-state
oscillation; the optimal damping algorithm decreases the energy and its limit points are aufbau
solutions.

## Conventions

* An orthonormal real basis of `N_b` spin orbitals is fixed, so density matrices are real
  symmetric matrices indexed by `Fin Nb`, with `⟨A, B⟩ = tr(AB)` and Frobenius norm
  `‖A‖ = √(∑ A_{ij}²)`.
* `𝒫_N = {D = Dᵀ, D² = D, tr D = N}` and `𝒞_N = {D = Dᵀ, 0 ≤ D ≤ I, tr D = N}`.
* `F(D) = h + G(D)`, `E(D) = tr(hD) + ½ tr(G(D) D)`,
  `ℰ(D, D') = tr(hD) + tr(hD') + tr(G(D) D')`.
* `IsAufbauProjector F P γ` says that `P ∈ 𝒫_N` commutes with `F`, and for some level `μ`,
  `F ≤ μ` on `ran P` and `F ≥ μ + γ` on `ker P`. For `γ > 0` this holds exactly when the ordered
  eigenvalues satisfy `ε_{N+1}(F) - ε_N(F) ≥ γ` and `P = Φ(F)` is the projector onto the
  eigenvectors of `ε_1, …, ε_N`; so the hypotheses below encode both the iteration
  `D_{k+1} = Φ(F(D_k))` and the uniform gap assumption.

## Sources

* Eric Cancès and Claude Le Bris, *On the convergence of SCF algorithms for the Hartree-Fock
  equations*, ESAIM: Mathematical Modelling and Numerical Analysis 34 (2000) 749–774,
  https://doi.org/10.1051/m2an:2000102.
-/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.MolecularDynamics

open Filter Topology Matrix

variable {Nb : ℕ}

/-- The Frobenius norm `‖A‖ = √(∑ A_{ij}²)`, i.e. `√(tr(AᵀA))`. -/
def frobNorm (A : Matrix (Fin Nb) (Fin Nb) ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, A i j ^ 2)

/-- The set `𝒫_N` of rank-`N` orthogonal projectors (pure-state density matrices). -/
def projectorSet (Nb N : ℕ) : Set (Matrix (Fin Nb) (Fin Nb) ℝ) :=
  {D | D.IsSymm ∧ D * D = D ∧ D.trace = N}

/-- The set `𝒞_N = {D = Dᵀ, 0 ≤ D ≤ I, tr D = N}`, the convex hull of `𝒫_N`. -/
def mixedStateSet (Nb N : ℕ) : Set (Matrix (Fin Nb) (Fin Nb) ℝ) :=
  {D | D.IsSymm ∧ D.PosSemidef ∧ (1 - D).PosSemidef ∧ D.trace = N}

/-- `P` is the aufbau projector of `F` with gap at least `γ` (see the module docstring). -/
def IsAufbauProjector (N : ℕ) (F P : Matrix (Fin Nb) (Fin Nb) ℝ) (γ : ℝ) : Prop :=
  P ∈ projectorSet Nb N ∧ F * P = P * F ∧ ∃ μ : ℝ, ∀ v : Fin Nb → ℝ,
    (P *ᵥ v = v → v ⬝ᵥ (F *ᵥ v) ≤ μ * (v ⬝ᵥ v)) ∧
    (P *ᵥ v = 0 → (μ + γ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (F *ᵥ v))

/-- The Fock matrix `F(D) = h + G(D)`. -/
def fockMatrix (h : Matrix (Fin Nb) (Fin Nb) ℝ)
    (G : Matrix (Fin Nb) (Fin Nb) ℝ →ₗ[ℝ] Matrix (Fin Nb) (Fin Nb) ℝ)
    (D : Matrix (Fin Nb) (Fin Nb) ℝ) : Matrix (Fin Nb) (Fin Nb) ℝ :=
  h + G D

/-- The Hartree–Fock energy `E(D) = tr(hD) + ½ tr(G(D) D)`. -/
def hfEnergy (h : Matrix (Fin Nb) (Fin Nb) ℝ)
    (G : Matrix (Fin Nb) (Fin Nb) ℝ →ₗ[ℝ] Matrix (Fin Nb) (Fin Nb) ℝ)
    (D : Matrix (Fin Nb) (Fin Nb) ℝ) : ℝ :=
  (h * D).trace + (1 / 2 : ℝ) * (G D * D).trace

/-- The two-state energy `ℰ(D, D') = tr(hD) + tr(hD') + tr(G(D) D')`. -/
def twoStateEnergy (h : Matrix (Fin Nb) (Fin Nb) ℝ)
    (G : Matrix (Fin Nb) (Fin Nb) ℝ →ₗ[ℝ] Matrix (Fin Nb) (Fin Nb) ℝ)
    (D D' : Matrix (Fin Nb) (Fin Nb) ℝ) : ℝ :=
  (h * D).trace + (h * D').trace + (G D * D').trace

/-- `D ∈ 𝒫_N` is an aufbau solution: `F(D)` has a gap between levels `N` and `N + 1` and
`D = Φ(F(D))`. -/
def IsAufbauSolution (N : ℕ) (h : Matrix (Fin Nb) (Fin Nb) ℝ)
    (G : Matrix (Fin Nb) (Fin Nb) ℝ →ₗ[ℝ] Matrix (Fin Nb) (Fin Nb) ℝ)
    (D : Matrix (Fin Nb) (Fin Nb) ℝ) : Prop :=
  ∃ γ > 0, IsAufbauProjector N (fockMatrix h G D) D γ

/-- **Cancès–Le Bris, Roothaan iteration.** Let `1 ≤ N < N_b`, `h` symmetric, `G` linear on
symmetric matrices with `tr(G(D) D') = tr(G(D') D)` (for Hartree–Fock,
`G(D)_{ij} = ∑_{kl} ((ij|kl) - (il|kj)) D_{kl}`). Let `D₀ ∈ 𝒫_N` and `D_{k+1} = Φ(F(D_k))` with
uniform gap `ε_{N+1}(F(D_k)) - ε_N(F(D_k)) ≥ γ > 0`. Then
`ℰ(D_{k+1}, D_{k+2}) ≤ ℰ(D_k, D_{k+1}) - γ ‖D_{k+2} - D_k‖² / 2`, `∑_k ‖D_{k+2} - D_k‖² < ∞`,
`‖D_{k+2} - D_k‖ → 0`, and every limit point `(D̄, D̄')` of `(D_{2k}, D_{2k+1})` satisfies
`D̄' = Φ(F(D̄))`, `D̄ = Φ(F(D̄'))`; if `D̄ = D̄'` it is an aufbau solution.

Sources: Eric Cancès and Claude Le Bris, *On the convergence of SCF algorithms for the
Hartree-Fock equations*, ESAIM: M2AN 34 (2000) 749–774, https://doi.org/10.1051/m2an:2000102. -/
public theorem_wanted cances_le_bris_roothaan (N : ℕ) (hN : 1 ≤ N) (hNb : N < Nb)
    (h : Matrix (Fin Nb) (Fin Nb) ℝ) (hh : h.IsSymm)
    (G : Matrix (Fin Nb) (Fin Nb) ℝ →ₗ[ℝ] Matrix (Fin Nb) (Fin Nb) ℝ)
    (hGsymm : ∀ D, D.IsSymm → (G D).IsSymm)
    (hGtr : ∀ D D', D.IsSymm → D'.IsSymm → (G D * D').trace = (G D' * D).trace)
    (γ : ℝ) (hγ : 0 < γ) (D : ℕ → Matrix (Fin Nb) (Fin Nb) ℝ) (hD0 : D 0 ∈ projectorSet Nb N)
    (hstep : ∀ k, IsAufbauProjector N (fockMatrix h G (D k)) (D (k + 1)) γ) :
    (∀ k, twoStateEnergy h G (D (k + 1)) (D (k + 2)) ≤
      twoStateEnergy h G (D k) (D (k + 1)) - γ * frobNorm (D (k + 2) - D k) ^ 2 / 2) ∧
    Summable (fun k => frobNorm (D (k + 2) - D k) ^ 2) ∧
    Tendsto (fun k => frobNorm (D (k + 2) - D k)) atTop (𝓝 0) ∧
    ∀ Dbar Dbar' : Matrix (Fin Nb) (Fin Nb) ℝ,
      MapClusterPt (Dbar, Dbar') atTop (fun k => (D (2 * k), D (2 * k + 1))) →
        IsAufbauProjector N (fockMatrix h G Dbar) Dbar' γ ∧
        IsAufbauProjector N (fockMatrix h G Dbar') Dbar γ ∧
        (Dbar = Dbar' → IsAufbauSolution N h G Dbar)

/-- **Cancès–Le Bris, optimal damping algorithm.** Under the same assumptions on `h` and `G`,
let `D̃₀ ∈ 𝒞_N`; given `D̃_k`, let `D_{k+1} = Φ(F(D̃_k))`, let `t_k ∈ [0, 1]` minimize
`t ↦ E((1 - t) D̃_k + t D_{k+1})` and `D̃_{k+1} = (1 - t_k) D̃_k + t_k D_{k+1}`, with uniform gap
`γ > 0` for `F(D̃_k)`. Then `E(D̃_{k+1}) ≤ E(D̃_k)`, and every limit point of `(D̃_k)` lies in
`𝒫_N` and is an aufbau solution.

Sources: Eric Cancès and Claude Le Bris, *On the convergence of SCF algorithms for the
Hartree-Fock equations*, ESAIM: M2AN 34 (2000) 749–774, https://doi.org/10.1051/m2an:2000102. -/
public theorem_wanted cances_le_bris_optimal_damping (N : ℕ) (hN : 1 ≤ N) (hNb : N < Nb)
    (h : Matrix (Fin Nb) (Fin Nb) ℝ) (hh : h.IsSymm)
    (G : Matrix (Fin Nb) (Fin Nb) ℝ →ₗ[ℝ] Matrix (Fin Nb) (Fin Nb) ℝ)
    (hGsymm : ∀ D, D.IsSymm → (G D).IsSymm)
    (hGtr : ∀ D D', D.IsSymm → D'.IsSymm → (G D * D').trace = (G D' * D).trace)
    (γ : ℝ) (hγ : 0 < γ) (Dt D : ℕ → Matrix (Fin Nb) (Fin Nb) ℝ) (t : ℕ → ℝ)
    (hDt0 : Dt 0 ∈ mixedStateSet Nb N)
    (hstep : ∀ k, IsAufbauProjector N (fockMatrix h G (Dt k)) (D (k + 1)) γ)
    (ht : ∀ k, t k ∈ Set.Icc (0 : ℝ) 1)
    (htmin : ∀ k, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      hfEnergy h G ((1 - t k) • Dt k + t k • D (k + 1)) ≤
        hfEnergy h G ((1 - s) • Dt k + s • D (k + 1)))
    (hDt : ∀ k, Dt (k + 1) = (1 - t k) • Dt k + t k • D (k + 1)) :
    (∀ k, hfEnergy h G (Dt (k + 1)) ≤ hfEnergy h G (Dt k)) ∧
    ∀ Dl : Matrix (Fin Nb) (Fin Nb) ℝ, MapClusterPt Dl atTop Dt →
      Dl ∈ projectorSet Nb N ∧ IsAufbauSolution N h G Dl

end WantedExt.Chemistry.MolecularDynamics
