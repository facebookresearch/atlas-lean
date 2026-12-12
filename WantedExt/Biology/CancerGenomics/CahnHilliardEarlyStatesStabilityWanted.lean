/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.CahnHilliardEarlyStatesStability

/-! # Quantitative continuous dependence of weak early-tumour trajectories -/

@[expose] public section

namespace Domains.Biology.CancerGenomics.CahnHilliardEarlyStatesWanted

open MeasureTheory
open Domains.Biology.CancerGenomics.CahnHilliardEarlyStates
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open scoped ENNReal NNReal

set_option autoImplicit false

/-- **Continuous dependence of two weak solutions on their initial data.** Fix the system data
satisfying A1–A6 (`StandingAssumptions`). For A8, take the continuous representatives of `P`
and `h` bounded and globally Lipschitz: the bound on `h` is already in A6, and the extra
hypotheses give the bound on `P` and a Lipschitz constant for each function. No second
derivatives of `P` or `h` are required.

For each radius `R` there is one constant `K > 0` for all pairs of actual weak solutions
(`IsWeakSolution`) with initial phase in `V = H¹(Ω)` with norm at most `R` and initial nutrient
in `H = L²(Ω)` with norm at most `R` (A7 and the bound on individual norms). There are no
box constraints on their initial data. Then the sum of the differences in
`H¹(0,T;W*) ∩ L∞(0,T;H) ∩ L²(0,T;W)` for phase, `L²(0,T;H)` for chemical potential, and
`H¹(0,T;V*) ∩ L∞(0,T;H) ∩ L²(0,T;V)` for nutrient is at most `K` times the **sum of the two
initial `L²(Ω)` errors**. Here `W` is homogeneous Neumann `H²(Ω)` with the Laplacian graph norm;
the two time-derivative terms use the spatial duals, not `H`. `K` depends on system data and
the radius, not on the difference of the initial data. The statement does not extend the
forward map to initial phase data merely in `L²(Ω)`.

Source: A. Agosti, E. Beretta, C. Cavaterra, M. Fornoni and E. Rocca, *Identifying early tumour
states in a Cahn–Hilliard–reaction–diffusion model*, [arXiv:2409.15925v1](https://arxiv.org/abs/2409.15925v1),
§3, assumptions A1–A8, Theorems 3.2–3.3, especially equations (3.5)–(3.6) and the spatial
norm conventions before A1. -/
public theorem_wanted weakSolution_continuousDependence {n : ℕ} (d : Data n)
    (hA : StandingAssumptions d) (hP_bound : ∃ B : ℝ, ∀ y, |d.P y| ≤ B)
    (hP_lip : ∃ L : ℝ≥0, LipschitzWith L d.P) (hh_lip : ∃ L : ℝ≥0, LipschitzWith L d.h) :
    ∀ R : ℝ≥0, ∃ K : ℝ≥0, 0 < K ∧
      ∀ {φ₀₁ φ₀₂ σ₀₁ σ₀₂ : E n → ℝ} {Dφ₀₁ Dφ₀₂ : Fin n → E n → ℝ}
        {φ₁ μ₁ σ₁ φ₂ μ₂ σ₂ : ℝ → E n → ℝ},
        IsWeakGradient d.Ω φ₀₁ Dφ₀₁ → IsWeakGradient d.Ω φ₀₂ Dφ₀₂ →
        MemLp σ₀₁ 2 (volume.restrict d.Ω) → MemLp σ₀₂ 2 (volume.restrict d.Ω) →
        spatialH1Norm d.Ω φ₀₁ Dφ₀₁ ≤ (R : ℝ≥0∞) →
        spatialH1Norm d.Ω φ₀₂ Dφ₀₂ ≤ (R : ℝ≥0∞) →
        spatialL2Norm d.Ω σ₀₁ ≤ (R : ℝ≥0∞) → spatialL2Norm d.Ω σ₀₂ ≤ (R : ℝ≥0∞) →
        IsWeakSolution d φ₀₁ σ₀₁ φ₁ μ₁ σ₁ → IsWeakSolution d φ₀₂ σ₀₂ φ₂ μ₂ σ₂ →
        weakStabilityNorm d.Ω d.T (φ₁ - φ₂) (μ₁ - μ₂) (σ₁ - σ₂) ≤
          (K : ℝ≥0∞) * (spatialL2Norm d.Ω (φ₀₁ - φ₀₂) + spatialL2Norm d.Ω (σ₀₁ - σ₀₂))

end Domains.Biology.CancerGenomics.CahnHilliardEarlyStatesWanted
