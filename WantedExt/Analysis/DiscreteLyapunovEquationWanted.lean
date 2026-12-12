/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ExponentialStabilityLinearDifferenceEquations
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

namespace MathlibExt.Analysis.DiscreteLyapunovEquationWanted

open Matrix

/-- **Discrete Lyapunov equation for convergent matrices.** For a real square matrix
indexed by a finite type, the following are equivalent: every complex eigenvalue has
modulus less than one; for every real matrix `Q`, the equation `Aᵀ * P * A - P = Q`
has exactly one real matrix solution, which is positive definite when `Q` is negative
definite; and there exists a positive-definite `P` for which `Aᵀ * P * A - P` is
negative definite. Over `ℝ`, `Matrix.PosDef` includes symmetry; negative definiteness
of a matrix is expressed by positive definiteness of its negation.

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional
Systems*, 2nd ed., Springer, 1998, §5.7, Lemma/Exercise 5.7.19, parts 1–3, p. 231. -/
theorem_wanted discrete_lyapunov_equation {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    let convergent := ∀ μ : ℂ,
      Module.End.HasEigenvalue (Matrix.toLin' (A.map (RCLike.map ℝ ℂ))) μ → ‖μ‖ < 1
    let uniquelySolvable := ∀ Q : Matrix n n ℝ,
      (∃! P : Matrix n n ℝ, Aᵀ * P * A - P = Q) ∧
        ((-Q).PosDef → ∀ P : Matrix n n ℝ, Aᵀ * P * A - P = Q → P.PosDef)
    let certificate := ∃ P : Matrix n n ℝ,
      P.PosDef ∧ (-(Aᵀ * P * A - P)).PosDef
    (convergent ↔ uniquelySolvable) ∧ (uniquelySolvable ↔ certificate)

end MathlibExt.Analysis.DiscreteLyapunovEquationWanted
