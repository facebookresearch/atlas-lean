/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Analysis.LaplaceTransform.ExponentialBound

open MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator

namespace LaplaceTransform

/-- **Laplace transform of the matrix exponential and of a linear system's state.**
For a finite complex matrix with `‖exp (t • A)‖ ≤ M exp (αt)` on nonnegative time,
where `M ≥ 1`, the matrix exponential has absolutely convergent Laplace transform
`(sI - A)⁻¹` for `α < s.re`, and `sI - A` is invertible.
For input locally Bochner integrable on `[0, ∞)` with `‖u t‖ ≤ K exp (βt)` and `K ≥ 0`,
the variation-of-constants state satisfies
`‖x t‖ ≤ M (‖x₀‖ + K ‖B‖ t) exp (max α β * t)` for `t ≥ 0`.
On `max α β < s.re`, the input and state transforms converge absolutely and
`x̂ = (sI - A)⁻¹ (x₀ + B û)`. The output `y = Cx + Du` has transform
`ŷ = C x̂ + D û`; at zero initial state this is `(C (sI - A)⁻¹ B + D) û`.
Vectors use the supremum norm and matrices its compatible induced operator norm.
The finite index types allow rectangular input and output channels. Inputs are defined
on all real times, but only their restriction to the closed nonnegative ray is used.

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
2nd ed., Springer, 1998, §7.4, pp. 332–334, for exponential-growth Laplace transforms,
the derivative rule, and the zero-state transfer identity. The resolvent identity,
nonzero-initial-state identity, and explicit state bound follow by integration and
variation of constants. -/
theorem_wanted laplace_matrixExp_and_state
    {n m p : Type*} [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (A : Matrix n n ℂ) (M α : ℝ) (hM : 1 ≤ M)
    (hA : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ M * Real.exp (α * t)) :
    (∀ s : ℂ, α < s.re →
      IsUnit (s • (1 : Matrix n n ℂ) - A) ∧
      HasLaplace (fun t : ℝ => NormedSpace.exp (t • A)) s
        (s • (1 : Matrix n n ℂ) - A)⁻¹) ∧
    (∀ (B : Matrix n m ℂ) (x₀ : n → ℂ) (u : ℝ → m → ℂ) (K β : ℝ),
      0 ≤ K → LocallyIntegrableOn u (Ici 0) →
      (∀ t : ℝ, 0 ≤ t → ‖u t‖ ≤ K * Real.exp (β * t)) →
      let x := fun t : ℝ => NormedSpace.exp (t • A) *ᵥ x₀ +
        ∫ τ in 0..t, NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ u τ)
      (∀ t : ℝ, 0 ≤ t →
        ‖x t‖ ≤ M * (‖x₀‖ + K * ‖B‖ * t) * Real.exp (max α β * t)) ∧
      ∀ s : ℂ, max α β < s.re →
        let R := (s • (1 : Matrix n n ℂ) - A)⁻¹
        LaplaceConvergent u s ∧
        HasLaplace x s (R *ᵥ (x₀ + B *ᵥ laplace u s)) ∧
        ∀ (C : Matrix p n ℂ) (D : Matrix p m ℂ),
          HasLaplace (fun t => C *ᵥ x t + D *ᵥ u t) s
            (C *ᵥ laplace x s + D *ᵥ laplace u s) ∧
          (x₀ = 0 → HasLaplace (fun t => C *ᵥ x t + D *ᵥ u t) s
            ((C * R * B + D) *ᵥ laplace u s)))

end LaplaceTransform
