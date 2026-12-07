/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.PlanarStability
public import MathlibExt.Algebra.Polynomial.RouthHurwitzCubic
public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Fractional Routh–Hurwitz conditions in low dimension

Stability conditions `|arg λ| > απ/2` for the roots of low-degree real
polynomials arising from fractional-order epidemic models.
-/

@[expose] public section

namespace WantedExt.Biology.FractionalRouthHurwitzWanted

/-- Fractional-order stability of a real polynomial `P` at order `α`: every
complex root `z` of `P` satisfies `|arg z| > α * π / 2`, with Mathlib's convention
`Complex.arg 0 = 0`.

Source: E. Ahmed, A. S. Elgazzar, "On fractional order differential equations
model for nonlocal epidemics", Physica A 379 (2007) 607–614, Section 2, Eq. (2) for
all roots of Eq. (3). -/
def IsFractionallyStable (α : ℝ) (P : Polynomial ℝ) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z P = 0 → |Complex.arg z| > α * Real.pi / 2

/-- **Fractional Routh–Hurwitz conditions in low dimension.** Let `α ∈ [0, 1)`
and let `P(λ) = λⁿ + a₁λⁿ⁻¹ + ⋯ + aₙ` have real coefficients. All roots of `P`
satisfy `|arg λ| > απ/2` under the following conditions.

1. `n = 1`: iff `a₁ > 0`.
2. `n = 2`: iff `a₁ > 0` and `a₂ > 0`, or `a₁ = 0 < a₂`, or `a₁ < 0`,
   `a₁² < 4a₂` and `|arctan (√(4a₂ - a₁²) / a₁)| > απ/2`.
3. `n = 3` with `D(P) > 0`: iff `a₁ > 0`, `a₃ > 0` and `a₃ < a₁a₂`.
4. `n = 3` with `D(P) < 0`: if `a₁ ≥ 0`, `a₂ ≥ 0`, `a₃ > 0` and `α < 2/3`
   (hence `α < 1`).
5. `n = 3` with `D(P) < 0`: if `a₁ > 0`, `a₂ > 0` and `a₁a₂ = a₃`, for all
   `α ∈ [0, 1)`.
6. Any `n`: `aₙ > 0` (the constant term of a monic `P`) is necessary.

Here `D(P) = 18a₁a₂a₃ + (a₁a₂)² - 4a₃a₁³ - 4a₂³ - 27a₃²` is the discriminant `Cubic.discr` of
the monic cubic `P(λ) = λ³ + a₁λ² + a₂λ + a₃`.

The Routh–Hurwitz conditions are those of
`MetaMathlibExt.routhHurwitzCubic_iff` (cubic) and
`MathlibExt.Biology.Dynamics.PlanarStability.isLinearlyStable_iff` (planar).

Source: E. Ahmed, A. S. Elgazzar, "On fractional order differential equations
model for nonlocal epidemics", Physica A 379 (2007) 607–614, Section 2,
Eqs. (2)–(8), Definition 1 and Proposition 1,
https://doi.org/10.1016/j.physa.2007.01.010.

The source does not prove the case `a₁ = 0 < a₂` of item 2: its
Proposition 1(ii) names only the Routh–Hurwitz conditions and its Eq. (5). -/
theorem_wanted fractional_routh_hurwitz_low_dim :
    (∀ (a₁ α : ℝ), 0 ≤ α → α < 1 →
      (IsFractionallyStable α (Polynomial.X + Polynomial.C a₁) ↔ 0 < a₁))
    ∧ (∀ (a₁ a₂ α : ℝ), 0 ≤ α → α < 1 →
      (IsFractionallyStable α
        (Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₂) ↔
        ((0 < a₁ ∧ 0 < a₂) ∨ (a₁ = 0 ∧ 0 < a₂) ∨
          (a₁ < 0 ∧ a₁ ^ 2 < 4 * a₂ ∧
            |Real.arctan (Real.sqrt (4 * a₂ - a₁ ^ 2) / a₁)| > α * Real.pi / 2))))
    ∧ (∀ (a₁ a₂ a₃ α : ℝ), 0 ≤ α → α < 1 → 0 < (⟨1, a₁, a₂, a₃⟩ : Cubic ℝ).discr →
      (IsFractionallyStable α
        (Polynomial.X ^ 3 + Polynomial.C a₁ * Polynomial.X ^ 2 +
          Polynomial.C a₂ * Polynomial.X + Polynomial.C a₃) ↔
        (0 < a₁ ∧ 0 < a₃ ∧ a₃ < a₁ * a₂)))
    ∧ (∀ (a₁ a₂ a₃ α : ℝ), 0 ≤ α → α < 2 / 3 →
      (⟨1, a₁, a₂, a₃⟩ : Cubic ℝ).discr < 0 → 0 ≤ a₁ → 0 ≤ a₂ → 0 < a₃ →
      IsFractionallyStable α
        (Polynomial.X ^ 3 + Polynomial.C a₁ * Polynomial.X ^ 2 +
          Polynomial.C a₂ * Polynomial.X + Polynomial.C a₃))
    ∧ (∀ (a₁ a₂ a₃ : ℝ), (⟨1, a₁, a₂, a₃⟩ : Cubic ℝ).discr < 0 → 0 < a₁ → 0 < a₂ →
      a₁ * a₂ = a₃ → ∀ (α : ℝ), 0 ≤ α → α < 1 →
      IsFractionallyStable α
        (Polynomial.X ^ 3 + Polynomial.C a₁ * Polynomial.X ^ 2 +
          Polynomial.C a₂ * Polynomial.X + Polynomial.C a₃))
    ∧ (∀ (P : Polynomial ℝ) (α : ℝ), 0 ≤ α → α < 1 → P.Monic →
      IsFractionallyStable α P → 0 < P.coeff 0)

end WantedExt.Biology.FractionalRouthHurwitzWanted
