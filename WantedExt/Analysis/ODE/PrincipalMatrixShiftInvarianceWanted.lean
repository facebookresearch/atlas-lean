/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Shift invariance of the principal matrix solution of a periodic linear system

Let `A : ℝ → ℝⁿˣⁿ` be continuous and `T`-periodic with `T > 0`, and for `t₀ : ℝ` write
`Π(·, t₀)` for the principal matrix solution of `ẋ = A(t)x` at `t₀`. Shifting both
arguments by the period changes nothing: `Π(t + T, t₀ + T) = Π(t, t₀)` for all `t, t₀`.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrix
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

namespace MathlibExt.Analysis.ODE.PrincipalMatrixShiftInvarianceWanted

/-- **Shift invariance of the principal matrix solution of a periodic linear system.**
Let `n ≥ 1`, let `T > 0`, and let `A : ℝ → ℝⁿˣⁿ` be continuous and `T`-periodic. If `Φ₁`
is the principal matrix solution at `t₀` and `Φ₂` the one at `t₀ + T`, then
`Φ₂ (t + T) = Φ₁ t` for every `t`. This is Teschl, *Ordinary Differential Equations and
Dynamical Systems*, Lemma 3.14 (author's preliminary version,
<https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf>). -/
theorem_wanted principal_matrix_solution_shift_invariant_of_periodic
    {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (hn : 1 ≤ n) (hT : 0 < T)
    (hA : Continuous A) (hper : Function.Periodic A T)
    (t₀ : ℝ)
    {Φ₁ Φ₂ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hΦ₁0 : Φ₁ t₀ = 1) (hΦ₁ : ∀ t, HasDerivAt Φ₁ (A t * Φ₁ t) t)
    (hΦ₂0 : Φ₂ (t₀ + T) = 1) (hΦ₂ : ∀ t, HasDerivAt Φ₂ (A t * Φ₂ t) t)
    (t : ℝ) :
    Φ₂ (t + T) = Φ₁ t

end MathlibExt.Analysis.ODE.PrincipalMatrixShiftInvarianceWanted
