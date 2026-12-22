/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.MichaelisMenten
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Eigenvalue-ratio criterion against quasi-steady-state reduction

For the irreversible Michaelis–Menten mechanism `E + S ⇌ C → E + P` with total enzyme `e₀`, the
reduced system in substrate `s` and complex `c` has the stationary point `(0, 0)`. The ratio of the
two eigenvalues of its linearization there measures timescale separation; it is bounded below by
`δ` exactly when an explicit polynomial inequality in the rate constants holds.

## References

* J. Eilertsen, S. Schnell and S. Walcher, *On the anti-quasi-steady-state conditions of enzyme
  kinetics*, Mathematical Biosciences 350 (2022), 108870,
  <https://doi.org/10.1016/j.mbs.2022.108870>; preprint arXiv:2112.04098, §3, Lemma 1,
  Proposition 1 and Remark 2.
-/

@[expose] public section

namespace WantedExt.Biology.MichaelisMentenAntiQSSWanted

open Polynomial
open MathlibExt.Biology.Dynamics.MichaelisMenten

/-- The reduced Michaelis–Menten vector field in the coordinates `(s, c)`: the mass-action rates
of substrate and complex with the free enzyme eliminated by the conservation law `e = e₀ - c`,
that is `s' = -k₁ (e₀ - c) s + k₋₁ c` and `c' = k₁ (e₀ - c) s - (k₋₁ + k₂) c`, where the
argument `km₁` is the rate constant `k₋₁` of the reverse reaction `C → E + S`. -/
def substrateComplexField (k₁ km₁ k₂ e₀ : ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![substrateRate k₁ km₁ (p 0) (p 1) (e₀ - p 1), complexRate k₁ km₁ k₂ (p 0) (p 1) (e₀ - p 1)]

/-- The matrix with rows `(-k₁ e₀, k₋₁)` and `(k₁ e₀, -(k₋₁ + k₂))`, the Jacobian of
`substrateComplexField` at the stationary point `(0, 0)`. -/
def substrateComplexJacobian (k₁ km₁ k₂ e₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(k₁ * e₀), km₁; k₁ * e₀, -(km₁ + k₂)]

/-- **Eigenvalue-ratio criterion against quasi-steady-state reduction.** Let `k₁, k₂, e₀ > 0`
and `k₋₁ ≥ 0` (the argument `km₁`) be the rate constants and the total enzyme of the irreversible
Michaelis–Menten mechanism `E + S ⇌ C → E + P`, and put `σ₁ = k₋₁ + k₂ + k₁ e₀` and
`σ₂ = k₁ k₂ e₀`. Then

* (the general lemma) for every real `2 × 2` matrix `A` whose characteristic polynomial is
  `(τ - μ₁)(τ - μ₂)` with real `μ₁, μ₂` of the same sign (`μ₁ μ₂ > 0`) and `|μ₁| ≤ |μ₂|`, and
  every `0 < δ ≤ 1`, `μ₁ / μ₂ ≥ δ` if and only if
  `det A / ((-tr A)² - 2 det A) ≥ δ / (1 + δ²)`, where `-tr A` and `det A` are the coefficients
  of `τ` and `1` in the characteristic polynomial;
* `(0, 0)` is a stationary point of the reduced vector field `substrateComplexField`, and its
  derivative there is the matrix `substrateComplexJacobian`, whose characteristic polynomial is
  `τ² + σ₁ τ + σ₂`;
* this polynomial is `(τ + ℓ₁)(τ + ℓ₂)` for some real `0 < ℓ₁ ≤ ℓ₂`, so the eigenvalues
  `-ℓ₁, -ℓ₂` are real and negative;
* for any such `ℓ₁, ℓ₂` and every `0 < δ ≤ 1`,
  `ℓ₁ / ℓ₂ ≥ δ` if and only if `k₁ k₂ e₀ ≥ δ / (1 + δ²) · ((k₋₁ + k₂ + k₁ e₀)² - 2 k₁ k₂ e₀)`,
  and `ℓ₁ / ℓ₂ ≤ δ` if and only if the reverse inequality `≤` holds;
* `ℓ₁ = ℓ₂`, the largest possible ratio, if and only if `k₁ e₀ = k₂` and `k₋₁ = 0`.

The source's informal reading, that a small ratio `ℓ₁ / ℓ₂` corresponds to a small value of
`K e₀ / (K_M + e₀)²` with `K = k₂ / k₁` and `K_M = (k₋₁ + k₂) / k₁`, and that no
quasi-steady-state reduction can be valid otherwise, is not part of this statement.

Source: Eilertsen, Schnell and Walcher (2022), Lemma 1, Proposition 1 and Remark 2
(arXiv:2112.04098, §3). -/
theorem_wanted eigenvalue_ratio_criterion {k₁ km₁ k₂ e₀ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁)
    (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    (∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (μ₁ μ₂ δ : ℝ), A.charpoly = (X - C μ₁) * (X - C μ₂) →
      0 < μ₁ * μ₂ → |μ₁| ≤ |μ₂| → 0 < δ → δ ≤ 1 →
      (δ ≤ μ₁ / μ₂ ↔ δ / (1 + δ ^ 2) ≤ A.det / ((-A.trace) ^ 2 - 2 * A.det))) ∧
    substrateComplexField k₁ km₁ k₂ e₀ 0 = 0 ∧
    HasFDerivAt (substrateComplexField k₁ km₁ k₂ e₀)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (substrateComplexJacobian k₁ km₁ k₂ e₀))) 0 ∧
    (substrateComplexJacobian k₁ km₁ k₂ e₀).charpoly =
      X ^ 2 + C (km₁ + k₂ + k₁ * e₀) * X + C (k₁ * k₂ * e₀) ∧
    (∃ ℓ₁ ℓ₂ : ℝ, 0 < ℓ₁ ∧ ℓ₁ ≤ ℓ₂ ∧
      (substrateComplexJacobian k₁ km₁ k₂ e₀).charpoly = (X + C ℓ₁) * (X + C ℓ₂)) ∧
    ∀ ℓ₁ ℓ₂ : ℝ, 0 < ℓ₁ → ℓ₁ ≤ ℓ₂ →
      (substrateComplexJacobian k₁ km₁ k₂ e₀).charpoly = (X + C ℓ₁) * (X + C ℓ₂) →
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        (δ ≤ ℓ₁ / ℓ₂ ↔ δ / (1 + δ ^ 2) * ((km₁ + k₂ + k₁ * e₀) ^ 2 - 2 * (k₁ * k₂ * e₀)) ≤
          k₁ * k₂ * e₀) ∧
        (ℓ₁ / ℓ₂ ≤ δ ↔ k₁ * k₂ * e₀ ≤
          δ / (1 + δ ^ 2) * ((km₁ + k₂ + k₁ * e₀) ^ 2 - 2 * (k₁ * k₂ * e₀)))) ∧
      (ℓ₁ = ℓ₂ ↔ k₁ * e₀ = k₂ ∧ km₁ = 0)

end WantedExt.Biology.MichaelisMentenAntiQSSWanted
