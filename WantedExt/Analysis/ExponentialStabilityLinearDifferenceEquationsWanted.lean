/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import MathlibExt.LinearAlgebra.Matrix.JordanNormalForm

@[expose] public section

namespace WantedExt.Analysis.ExponentialStabilityLinearDifferenceEquationsWanted

open Filter
open scoped Topology

/-- **Exponential stability of linear difference equations.** For a finite square matrix
over the real or complex numbers, the following are equivalent: every complex eigenvalue
has modulus less than one; the powers have a uniform exponential bound in any fixed
matrix norm; every trajectory `A ^ k * x` tends to zero; and every solution of
`ξ (k + 1) = A * ξ k` tends to zero. The exponential-bound condition is independent of
the norm. Every positive rate below one and strictly above all eigenvalue moduli is
admissible.

Sontag, Proposition C.5.1(2), states that every solution of the real or complex
difference equation tends to zero if and only if every eigenvalue has modulus less than
one; the exponential bound, its independence of the norm and the admissible rates are
refinements of that equivalence.

`RCLike` covers both scalar fields; eigenvalues are taken after the canonical embedding
into `ℂ`, including for real matrices. A real seminorm separating zero represents an
arbitrary matrix norm, without requiring submultiplicativity. The eigenvalue-wise rate
condition also covers empty matrices, with no nonemptiness assumption.

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional
Systems*, 2nd ed., Springer, 1998, Appendix C.5, Proposition C.5.1(2) and its proof,
Definition C.5.2, pp. 491–492; the Jordan-power argument uses Appendix A.3, Lemma A.3.2. -/
theorem_wanted exponential_stability_linear_difference_equations
    {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (p : Seminorm ℝ (Matrix n n 𝕜))
    (hp : ∀ B : Matrix n n 𝕜, p B = 0 → B = 0) :
    let f : Module.End ℂ (n → ℂ) := Matrix.toLin' (A.map (RCLike.map 𝕜 ℂ))
    let schur := ∀ μ : ℂ, f.HasEigenvalue μ → ‖μ‖ < 1
    let exponential := fun q : Seminorm ℝ (Matrix n n 𝕜) ↦
      ∃ M r : ℝ, 0 < M ∧ 0 ≤ r ∧ r < 1 ∧ ∀ k : ℕ, q (A ^ k) ≤ M * r ^ k
    let trajectories := ∀ x : n → 𝕜,
      Tendsto (fun k : ℕ ↦ (A ^ k).mulVec x) atTop (𝓝 0)
    let solutions := ∀ ξ : ℕ → n → 𝕜,
      (∀ k : ℕ, ξ (k + 1) = A.mulVec (ξ k)) → Tendsto ξ atTop (𝓝 0)
    (schur ↔ exponential p) ∧
      (exponential p ↔ trajectories) ∧
      (trajectories ↔ solutions) ∧
      (∀ q : Seminorm ℝ (Matrix n n 𝕜),
        (∀ B : Matrix n n 𝕜, q B = 0 → B = 0) → (exponential p ↔ exponential q)) ∧
      (schur → ∀ r : ℝ, 0 < r → r < 1 →
        (∀ μ : ℂ, f.HasEigenvalue μ → ‖μ‖ < r) →
        ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, p (A ^ k) ≤ M * r ^ k)

end WantedExt.Analysis.ExponentialStabilityLinearDifferenceEquationsWanted
