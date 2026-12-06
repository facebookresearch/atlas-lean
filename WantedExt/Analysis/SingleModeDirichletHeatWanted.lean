/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import MathlibExt.Analysis.ODE.DirichletSineEigenfunctions

@[expose] public section

namespace MathlibExt.Analysis.SingleModeDirichletHeatWanted

open MathlibExt.Analysis.ODE.GreensOperator (sineBasisFun)
open MathlibExt.Analysis.ODE.DirichletSineEigenfunctions (dirichletLaplacianEigenvalue)

/-- **Single-mode solution of the Dirichlet heat equation.** For diffusivity `κ > 0`
    and interval length `ℓ > 0`, the first Dirichlet sine mode, with the `√2`
    normalization removed, is `u(t, x) = exp(-κπ²t/ℓ²) sin(πx/ℓ)`.
    For `t ≥ 0` it is twice continuously differentiable in space and satisfies
    `u_t = κ u_xx` on `[0, ℓ]`, `u(t, 0) = u(t, ℓ) = 0`, and
    `u(0, x) = sin(πx/ℓ)`. Taking `ℓ = 1` gives the nondimensional solution
    `exp(-κπ²t) sin(πx)` on `[0, 1]`. This states one exact solution.

    Source: J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*,
    version 6.11, Section 4.6, separation of variables and the heat equation,
    https://www.jirka.org/diffyqs/. -/
public theorem_wanted single_mode_solution (κ ℓ : ℝ) (hκ : 0 < κ) (hℓ : 0 < ℓ) :
    let u : ℝ → ℝ → ℝ := fun t x =>
      Real.exp (-κ * dirichletLaplacianEigenvalue 1 * t / ℓ ^ 2) *
        (sineBasisFun 1 (x / ℓ) / Real.sqrt 2)
    (∀ t x : ℝ, u t x =
      Real.exp (-κ * Real.pi ^ 2 * t / ℓ ^ 2) * Real.sin (Real.pi * x / ℓ)) ∧
    (∀ t : ℝ, 0 ≤ t → ContDiff ℝ 2 (u t) ∧
      ∀ x : ℝ, x ∈ Set.Icc 0 ℓ →
        HasDerivAt (fun s => u s x) (κ * iteratedDeriv 2 (u t) x) t) ∧
    (∀ t : ℝ, 0 ≤ t → u t 0 = 0 ∧ u t ℓ = 0) ∧
    (∀ x : ℝ, x ∈ Set.Icc 0 ℓ → u 0 x = Real.sin (Real.pi * x / ℓ))

end MathlibExt.Analysis.SingleModeDirichletHeatWanted
