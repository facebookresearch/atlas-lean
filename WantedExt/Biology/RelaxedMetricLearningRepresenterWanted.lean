/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! # Representer theorem for relaxed metric learning -/

@[expose] public section

namespace WantedExt.Biology.RelaxedMetricLearningRepresenterWanted

open scoped BigOperators Matrix.Norms.Frobenius

/-- The quadratic measurement `(x - y)ᵀ M (x - y)` for real gene vectors. -/
noncomputable def quadraticDistance {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (x y : Fin p → ℝ) : ℝ :=
  dotProduct (x - y) (M.mulVec (x - y))

/-- Squared Frobenius regularization plus the total training-pair slack penalty. -/
noncomputable def objective {n p : ℕ} (training : Finset (Fin n × Fin n)) (C : ℝ)
    (M : Matrix (Fin p) (Fin p) ℝ) (ζ : Fin n × Fin n → ℝ) : ℝ :=
  ‖M‖ ^ 2 + C * ∑ pair ∈ training, ζ pair

/-- The relaxed margin constraints on a symmetric matrix and nonnegative training slacks. -/
def IsFeasible {n p : ℕ} (x : Fin n → Fin p → ℝ)
    (interacting noninteracting : Finset (Fin n × Fin n))
    (M : Matrix (Fin p) (Fin p) ℝ) (γ : ℝ) (ζ : Fin n × Fin n → ℝ) : Prop :=
  M.IsSymm ∧
    (∀ pair ∈ interacting ∪ noninteracting, 0 ≤ ζ pair) ∧
    (∀ pair ∈ interacting,
      quadraticDistance M (x pair.1) (x pair.2) ≤ γ - 1 + ζ pair) ∧
    (∀ pair ∈ noninteracting,
      γ + 1 - ζ pair ≤ quadraticDistance M (x pair.1) (x pair.2))

/-- Every globally minimizing solution matrix of the relaxed metric-learning problem is a
real linear combination of the training-pair outer products
`(x i - x j) (x i - x j)ᵀ`. The finite training set is the disjoint union of interacting and
noninteracting pairs. Feasibility requires symmetry, nonnegative slacks and the two margin
inequalities; the positive-semidefinite constraint is dropped. The objective uses the squared
Frobenius norm. The statement allows any real penalty coefficient `C` and is conditional on a
global minimizer, without asserting that one exists.

Source: J.-P. Vert, J. Qiu and W. S. Noble, "A new pairwise kernel for biological network
inference with support vector machines", BMC Bioinformatics 8 (Suppl 10) (2007), S8,
https://doi.org/10.1186/1471-2105-8-S10-S8, section "Distance metric learning", Eqs. (8)–(9),
Theorem 1 and its proof's discussion of the relaxed problem. -/
public theorem_wanted exists_eq_sum_vecMulVec_of_minimizer (n p : ℕ)
    (x : Fin n → Fin p → ℝ) (interacting noninteracting : Finset (Fin n × Fin n))
    (hdisjoint : Disjoint interacting noninteracting) (C : ℝ)
    (M : Matrix (Fin p) (Fin p) ℝ) (γ : ℝ) (ζ : Fin n × Fin n → ℝ)
    (hfeasible : IsFeasible x interacting noninteracting M γ ζ)
    (hmin : ∀ (M' : Matrix (Fin p) (Fin p) ℝ) (γ' : ℝ) (ζ' : Fin n × Fin n → ℝ),
      IsFeasible x interacting noninteracting M' γ' ζ' →
        objective (interacting ∪ noninteracting) C M ζ ≤
          objective (interacting ∪ noninteracting) C M' ζ') :
    ∃ α : Fin n × Fin n → ℝ,
      M = ∑ pair ∈ interacting ∪ noninteracting,
        α pair • Matrix.vecMulVec (x pair.1 - x pair.2) (x pair.1 - x pair.2)

end WantedExt.Biology.RelaxedMetricLearningRepresenterWanted
