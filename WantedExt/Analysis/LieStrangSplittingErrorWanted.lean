/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Normed.Algebra.OperatorSplittingError

@[expose] public section

open NormedSpace
open MathlibExt.Analysis.Normed.Algebra.OperatorSplittingError
open scoped Matrix.Norms.Operator

namespace WantedExt.Analysis.LieStrangSplittingErrorWanted

/-- **Local and global errors of Lie and Strang splitting for fixed real matrices.**
Use the operator norm induced by the vector sup norm on a fixed, positive finite
dimension. For matrices with `‖A‖ + ‖B‖ ≤ M`, common positive constants `C` and `h₀`
bound the corrected Lie remainder and the Strang error by `C * |h| ^ 3`.
The quadratic Lie coefficient is the half-commutator and vanishes exactly when
`A * B = B * A`. On each bounded positive-step time grid, the global errors are
bounded by `C_T * h` and `C_T * h ^ 2`. The constants are chosen before the matrices,
steps and iteration counts; taking `M = ‖A‖ + ‖B‖` gives the fixed-matrix estimates
with constants depending only on the matrix norms and, globally, the final time.

The exponential norm bounds hold for every real step. Commuting generators give
exact steps and iterates. For nonzero steps the leading Lie term acting on a state
is nonzero whenever the commutator does not kill that state. Commutation of the
exponentials at one isolated step is not a hypothesis of generator commutation.
These estimates do not assert bounds uniform under spatial-mesh refinement or
results for unbounded differential operators, nonlinear reactions or incompatible
boundary domains.

Source: D. Lanser and J. G. Verwer, *Analysis of operator splitting for
advection–diffusion–reaction problems from air pollution modelling*, Journal of
Computational and Applied Mathematics 111 (1999), 201–216, §2, equations (3) and (10),
<https://ir.cwi.nl/pub/1206/1206D.pdf>. -/
theorem_wanted matrix_lie_strang_splitting_errors {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (M : ℝ) (hM : 0 ≤ M) :
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧
      (∀ (A B : Matrix ι ι ℝ) (h : ℝ), ‖A‖ + ‖B‖ ≤ M → |h| ≤ h₀ →
        ‖lieStep A B h - exp (h • (A + B)) -
          (h ^ 2 / 2) • (A * B - B * A)‖ ≤ C * |h| ^ 3 ∧
        ‖strangStep A B h - exp (h • (A + B))‖ ≤ C * |h| ^ 3) ∧
      (∀ T : ℝ, 0 < T → ∃ C_T : ℝ, 0 < C_T ∧
        ∀ (A B : Matrix ι ι ℝ) (h : ℝ) (n : ℕ),
          ‖A‖ + ‖B‖ ≤ M → 0 < h → h ≤ h₀ → (n : ℝ) * h ≤ T →
          ‖lieStep A B h ^ n - exp (((n : ℝ) * h) • (A + B))‖ ≤ C_T * h ∧
          ‖strangStep A B h ^ n - exp (((n : ℝ) * h) • (A + B))‖ ≤ C_T * h ^ 2) ∧
      (∀ A B : Matrix ι ι ℝ,
        lieCoefficient A B = (1 / 2 : ℝ) • (A * B - B * A) ∧
        (lieCoefficient A B = 0 ↔ A * B = B * A) ∧
        (∀ h : ℝ,
          ‖exp (h • A)‖ ≤ Real.exp (|h| * ‖A‖) ∧
          ‖exp (h • B)‖ ≤ Real.exp (|h| * ‖B‖)) ∧
        (A * B = B * A → ∀ (h : ℝ) (n : ℕ),
          lieStep A B h = exp (h • (A + B)) ∧
          strangStep A B h = exp (h • (A + B)) ∧
          lieStep A B h ^ n = exp (((n : ℝ) * h) • (A + B)) ∧
          strangStep A B h ^ n = exp (((n : ℝ) * h) • (A + B))) ∧
        (∀ (h : ℝ) (u : ι → ℝ), h ≠ 0 → (A * B - B * A).mulVec u ≠ 0 →
          ((h ^ 2 / 2) • (A * B - B * A)).mulVec u ≠ 0))

end WantedExt.Analysis.LieStrangSplittingErrorWanted
