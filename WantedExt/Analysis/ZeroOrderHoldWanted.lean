/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Analysis.ODE.Duhamel

@[expose] public section

open scoped Matrix Matrix.Norms.Operator

namespace MathlibExt.Analysis.ZeroOrderHoldWanted

/-- **Zero-order-hold sampling of a linear time-invariant system.** For matrices over
`ℝ` or `ℂ` with finite state and input index types and a real sampling period `δ > 0`,
suppose `x` is continuous on `[0, ∞)` and satisfies `x'(t) = A x(t) + B uₖ` on each
closed sampling interval, with one-sided derivatives at its endpoints. Derivatives
from adjacent intervals need not agree at an input switch.

Set `F = exp (δ • A)`, `H = ∫ s in 0..δ, exp (s • A)`, and `G = H * B`.
Then the samples satisfy `x((k + 1)δ) = F x(kδ) + G uₖ`. Also
`H = ∫ s in 0..δ, exp ((δ - s) • A)` and `A * H = F - 1`;
if `A = 0`, then `G = δ • B`; if `A` is invertible, then
`G = A⁻¹ * (F - 1) * B`. Here `H` is the coefficient `A^(δ)` and `1` is the identity matrix.
The sampling recurrence uses
`MathlibExt.Analysis.ODE.DuhamelWanted.duhamel_variation_of_constants` on each interval.

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
2nd ed., Texts in Applied Mathematics 6, Springer, 1998, §2.10, Definition 2.10.1 (p. 72),
and §3.4, formula (3.10) and the associated coefficient identities (pp. 99–100).
https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf -/
public theorem_wanted zero_order_hold_sampling
    {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (δ : ℝ) (hδ : 0 < δ)
    (u : ℕ → m → 𝕜) (x : ℝ → n → 𝕜)
    (hx : ContinuousOn x (Set.Ici 0))
    (hode : ∀ (k : ℕ) (t : ℝ),
      t ∈ Set.Icc ((k : ℝ) * δ) (((k : ℝ) + 1) * δ) →
      HasDerivWithinAt x (A *ᵥ x t + B *ᵥ u k)
        (Set.Icc ((k : ℝ) * δ) (((k : ℝ) + 1) * δ)) t) :
    let F := NormedSpace.exp (δ • A)
    let H := ∫ s in 0..δ, NormedSpace.exp (s • A)
    let G := H * B
    (∀ k : ℕ, x (((k : ℝ) + 1) * δ) = F *ᵥ x ((k : ℝ) * δ) + G *ᵥ u k) ∧
      H = (∫ s in 0..δ, NormedSpace.exp ((δ - s) • A)) ∧
      A * H = F - 1 ∧
      (A = 0 → G = δ • B) ∧
      (IsUnit A → G = A⁻¹ * (F - 1) * B)

end MathlibExt.Analysis.ZeroOrderHoldWanted
