/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Wanted: vanishing forcing of a stable system, and finite cost under detectability

Discrete-time stability under vanishing perturbations, after Sontag, *Mathematical Control
Theory*, 2nd ed., Springer, 1998, Section 7.3. A convergent linear system driven by forcing
tending to zero has every trajectory tending to zero; hence a detectable system whose
output-plus-control cost is summable has its state tending to zero.
-/

open Filter Matrix
open scoped Topology

@[expose] public section

namespace MathlibExt.Analysis.Control.VanishingForcingWanted

/-- **Vanishing forcing of a stable system, and finite cost under detectability** (E. D. Sontag,
*Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Springer,
1998 (https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf),
Section 7.3: Lemma 7.3.2 and Proposition 7.3.3, p. 328, and the observer argument in the
proof of Lemma 7.3.4, p. 329). Discrete time throughout.
First, if `M ∈ ℂ^{n×n}` is convergent and `x(k+1) = M x(k) + v(k)` with `v(k) → 0`, then
`x(k) → 0`, for every initial state `x(0)`. Second, let `A ∈ ℝ^{n×n}`, `B ∈ ℝ^{n×m}`,
`C ∈ ℝ^{q×n}`, and let `R ∈ ℝ^{m×m}` be positive definite; suppose `(C, A)` is detectable,
i.e. some `L` makes `A + LC` convergent. If `x(k+1) = A x(k) + B u(k)` and
`∑_{k ≥ 0} (‖C x(k)‖² + u(k)ᵀ R u(k)) < ∞`, then `x(k) → 0`.
A matrix is convergent when its powers tend to zero, as in Sontag, Appendix C.5,
Definition C.5.2. The finite sum is stated as `Summable`, and `R ≻ 0` as `Matrix.PosDef`. -/
theorem_wanted tendsto_zero_of_vanishing_forcing_and_detectable_finite_cost :
    (∀ {n : Type*} [Fintype n] [DecidableEq n]
      (M : Matrix n n ℂ) (x v : ℕ → n → ℂ),
      Tendsto (fun k : ℕ => M ^ k) atTop (𝓝 0) →
      (∀ k, x (k + 1) = M.mulVec (x k) + v k) →
      Tendsto v atTop (𝓝 0) →
      Tendsto x atTop (𝓝 0)) ∧
    (∀ {n m q : Type*} [Fintype n] [Fintype m] [Fintype q]
      [DecidableEq n] [DecidableEq m] [DecidableEq q]
      (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
      (R : Matrix m m ℝ) (hR : R.PosDef)
      (x : ℕ → n → ℝ) (u : ℕ → m → ℝ),
      (∃ L : Matrix n q ℝ, Tendsto (fun k : ℕ => (A + L * C) ^ k) atTop (𝓝 0)) →
      (∀ k, x (k + 1) = A.mulVec (x k) + B.mulVec (u k)) →
      Summable (fun k => ‖C.mulVec (x k)‖ ^ 2 + (u k) ⬝ᵥ (R.mulVec (u k))) →
      Tendsto x atTop (𝓝 0))

end MathlibExt.Analysis.Control.VanishingForcingWanted
