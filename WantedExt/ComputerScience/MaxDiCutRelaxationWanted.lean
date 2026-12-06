/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Optimization.MaxDiCutRelaxation
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace MathlibExt.Combinatorics.Optimization.GoemansWilliamson.MaxDiCut

open scoped NNReal

/-- A sign arc has score one exactly when its tail agrees with the reference and its
head disagrees (Goemans–Williamson, §7.3). -/
theorem arcScore_sign_eq_one_iff (y0 yi yj : ℝ)
    (h0 : y0 = 1 ∨ y0 = -1) (hi : yi = 1 ∨ yi = -1) (hj : yj = 1 ∨ yj = -1) :
    arcScore (y0 * yi) (y0 * yj) (yi * yj) = 1 ↔ yi = y0 ∧ yj ≠ y0 := by
  rcases h0 with h0 | h0 <;> rcases hi with hi | hi <;> rcases hj with hj | hj <;>
    norm_num [arcScore, h0, hi, hj]

/-- A solution of the MAX-DICUT vector relaxation (P″): maximize `vectorObjective w`
over unit vectors, including the reference `v none`. The vertex type is finite and
nonnegative weights are indexed by ordered pairs; zero weights encode absent arcs.
For the finite-dimensional program one may take `E = EuclideanSpace ℝ (Fin m)` with
`Fintype.card (Option V) ≤ m`.

Source: M. X. Goemans and D. P. Williamson, "Improved approximation algorithms for
maximum cut and satisfiability problems using semidefinite programming",
*Journal of the ACM* 42(6) (1995), 1115–1145, §7.3, program (P″). -/
def IsRelaxationSolution {V : Type*} [Fintype V] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : V → V → ℝ≥0) (v : Option V → E) : Prop :=
  (∀ k, ‖v k‖ = 1) ∧
    IsMaxOn (vectorObjective w) {u : Option V → E | ∀ k, ‖u k‖ = 1} v

/-- **The MAX-DICUT constant and its per-arc comparison.** The infimum `beta` is the
attained minimum of `(2 / π) * (2 * π - 3 * θ) / (1 + 3 * cos θ)` over
`0 ≤ θ < arccos (-1 / 3)`, and `0.79607 < beta`. For any three unit vectors `r`, `u`,
and `v`, the constant bounds the directed-arc relaxation contribution by the
random-hyperplane angle expression. This form also covers zero or negative arc scores.

The relaxation is `IsRelaxationSolution`; its ordered arc sum is
`vectorObjective_eq_sum`. For signs in `{−1, 1}` with membership determined by equality
to the reference sign, `sdpObjective_sign_eq_cutWeight` identifies the sign objective
with the outgoing cut weight. `sdpFeasible_gram` and `exists_unit_vectors_of_sdpFeasible`
identify unit vectors with positive semidefinite matrices of unit diagonal.

Source: M. X. Goemans and D. P. Williamson, "Improved approximation algorithms for
maximum cut and satisfiability problems using semidefinite programming",
*Journal of the ACM* 42(6) (1995), 1115–1145, §7.3, program (P″) and Lemma 7.3.2. -/
theorem_wanted beta_spec :
    IsLeast (betaRatio '' betaDomain) beta ∧ (0.79607 : ℝ) < beta ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (r u v : E) (hr : ‖r‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1),
        beta * arcScore (inner ℝ r u) (inner ℝ r v) (inner ℝ u v) ≤
          1 - (Real.arccos (inner ℝ r u) + Real.arccos (-(inner ℝ r v)) +
            Real.arccos (-(inner ℝ u v))) / (2 * Real.pi)

end MathlibExt.Combinatorics.Optimization.GoemansWilliamson.MaxDiCut

end
