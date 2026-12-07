/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import MathlibExt.LinearAlgebra.Matrix.PerronFrobenius
public import Mathlib.Analysis.ODE.Basic

/-! # Global stability of the SIS patch endemic equilibrium with equal migration rates -/

@[expose] public section

namespace WantedExt.Biology.SISPatchGlobalStabilityWanted

open Filter Topology

/-- The migration matrix: off-diagonal entries are `a_jk`, and each diagonal entry
is the negative sum of the other entries in its row. -/
noncomputable def migrationMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun j k => if j = k then -∑ r ∈ Finset.univ.erase j, A j r else A j k

/-- The vector field with components
`-β_j s_j i_j / (s_j + i_j) + γ_j i_j + ν ∑_{k ≠ j} (a_kj s_k - a_jk s_j)` for `s_j` and
`β_j s_j i_j / (s_j + i_j) - γ_j i_j + ν ∑_{k ≠ j} (a_kj i_k - a_jk i_j)` for `i_j`.
At an empty patch, `s_j = i_j = 0`, division by zero gives the continuous extension
of the incidence term on nonnegative states, namely zero. -/
noncomputable def field {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β γ : ι → ℝ) (ν : ℝ) (A : Matrix ι ι ℝ)
    (z : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  (fun j => -(β j * z.1 j * z.2 j / (z.1 j + z.2 j)) + γ j * z.2 j +
      ν * ∑ k ∈ Finset.univ.erase j, (A k j * z.1 k - A j k * z.1 j),
    fun j => β j * z.1 j * z.2 j / (z.1 j + z.2 j) - γ j * z.2 j +
      ν * ∑ k ∈ Finset.univ.erase j, (A k j * z.2 k - A j k * z.2 j))

/-- Nonnegative susceptible and infectious populations with total population one. -/
def Feasible {ι : Type*} [Fintype ι] (z : (ι → ℝ) × (ι → ℝ)) : Prop :=
  (∀ j, 0 ≤ z.1 j ∧ 0 ≤ z.2 j) ∧ ∑ j, (z.1 j + z.2 j) = 1

/-- A forward SIS trajectory in the normalized feasible state space. -/
def IsSolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β γ : ι → ℝ) (ν : ℝ) (A : Matrix ι ι ℝ)
    (z : ℝ → (ι → ℝ) × (ι → ℝ)) : Prop :=
  IsIntegralCurveOn z (fun _ => field β γ ν A) (Set.Ici 0) ∧
    ∀ t, 0 ≤ t → Feasible (z t)

/-- **Global stability of the SIS patch endemic equilibrium with equal migration rates.**
For finitely many, nonempty patches, positive transmission and recovery rates, a symmetric
irreducible connectivity matrix, common migration rate `ν > 0`, and `R₀ > 1`, there is a
unique normalized endemic equilibrium with every infectious coordinate strictly positive.
Forward solutions exist in the feasible region for every initial state with some infection;
the equilibrium is Lyapunov stable relative to these states and attracts every such solution.

Total population is normalized to one, as in the disease-free state `(1/ℓ, 0)`.
The common migration rate is positive; allowing zero would disconnect the patch dynamics.
Initially empty patches use the continuous extension specified by `field`.
The library's positive-transfer convention gives `R₀ = R0 Λ (Γ - νD)`, which is
`ρ(-Λ (νD - Γ)⁻¹)` in the source's notation.

Sources: T. Yeo, "Stochastic and deterministic SIS patch model" (2020),
Proposition 3.1, Lemmas 3.1–3.3 and Theorem 3.3,
https://doi.org/10.48550/arXiv.2007.07583;
L. J. S. Allen, B. M. Bolker, Y. Lou and A. L. Nevai,
"Asymptotic profiles of the steady states for an SIS epidemic patch model",
SIAM J. Appl. Math. 67 (2007). -/
theorem_wanted exists_endemic_globallyStable {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (β γ : ι → ℝ) (ν : ℝ) (A : Matrix ι ι ℝ)
    (hβ : ∀ j, 0 < β j) (hγ : ∀ j, 0 < γ j) (hν : 0 < ν)
    (hsymm : A.transpose = A) (hirr : A.IsIrreducible)
    (hR0 : 1 < MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
      (Matrix.diagonal β) (Matrix.diagonal γ - ν • migrationMatrix A)) :
    ∃ e : (ι → ℝ) × (ι → ℝ), Feasible e ∧ (∀ j, 0 < e.2 j) ∧ field β γ ν A e = 0 ∧
      (∀ e' : (ι → ℝ) × (ι → ℝ), Feasible e' → e'.2 ≠ 0 →
        field β γ ν A e' = 0 → e' = e) ∧
      (∀ z₀ : (ι → ℝ) × (ι → ℝ), Feasible z₀ → z₀.2 ≠ 0 →
        ∃ z : ℝ → (ι → ℝ) × (ι → ℝ), z 0 = z₀ ∧
          IsSolution β γ ν A z) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ z : ℝ → (ι → ℝ) × (ι → ℝ),
        IsSolution β γ ν A z → (z 0).2 ≠ 0 → dist (z 0) e < δ →
            ∀ t, 0 ≤ t → dist (z t) e < ε) ∧
      ∀ z : ℝ → (ι → ℝ) × (ι → ℝ),
        IsSolution β γ ν A z → (z 0).2 ≠ 0 → Tendsto z atTop (𝓝 e)

end WantedExt.Biology.SISPatchGlobalStabilityWanted
