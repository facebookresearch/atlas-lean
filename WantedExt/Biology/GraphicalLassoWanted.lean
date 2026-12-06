/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.GaussianGraphicalModel
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-! # Graphical lasso objective and optimality conditions -/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.GraphicalLassoWanted

open Matrix MathlibExt.Probability.Statistics.GaussianGraphicalModel

/-- Penalized Gaussian log-likelihood, counting every entry, including the diagonal. -/
noncomputable def objective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P S Θ : Matrix ι ι ℝ) : ℝ :=
  gaussLogLik S Θ - ∑ i, ∑ j, P i j * |Θ i j|

/-- A positive definite precision matrix globally maximizing the penalized log-likelihood. -/
def IsEstimate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P S Θ : Matrix ι ι ℝ) : Prop :=
  Θ.PosDef ∧ ∀ Θ' : Matrix ι ι ℝ, Θ'.PosDef → objective P S Θ' ≤ objective P S Θ

/-- The graphical lasso on a finite coordinate set, for any positive semidefinite empirical
covariance `S`, including singular `S`. The constant penalty `P i j = ρ > 0` gives
`gaussLogLik S Θ - ρ * ∑ i, ∑ j, |Θ i j|` and has a unique positive definite maximizer.
For symmetric nonnegative entrywise penalties, the objective is concave on the positive
definite cone, and optimality is equivalent to an entrywise absolute-value subgradient
certificate `Θ⁻¹ - S - P ⊙ Γ = 0`. Positive diagonal precision entries force
`(Θ⁻¹) i i = S i i + P i i`, hence equality with `S i i` when that entry is unpenalized.
No existence assertion is made for arbitrary penalties with unpenalized diagonals.

The optimization claims are deterministic; Gaussian sampling is not needed beyond the
positive semidefiniteness of the realized empirical covariance. The likelihood is profiled
over the mean, up to its sample-size factor and additive constants. The Gaussian interpretation
of precision zeros is supplied by `condIndepFun_iff_inv_apply_eq_zero`, with its measurability,
probability-measure and standard Borel hypotheses.

Source: J. Friedman, T. Hastie and R. Tibshirani, "Sparse inverse covariance estimation with
the graphical lasso", Biostatistics 9 (2008), 432–441, equations (2.1), (2.6) and
Remarks 2.1–2.2, https://doi.org/10.1093/biostatistics/kxm045. -/
public theorem_wanted existsUnique_isEstimate_and_optimality
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) (hS : S.PosSemidef) :
    (∀ ρ : ℝ, 0 < ρ → ∃! Θ : Matrix ι ι ℝ,
      IsEstimate (Matrix.of fun _ _ => ρ) S Θ) ∧
    (∀ P : Matrix ι ι ℝ, P.IsSymm → (∀ i j, 0 ≤ P i j) →
      ConcaveOn ℝ {Θ : Matrix ι ι ℝ | Θ.PosDef} (objective P S) ∧
      (∀ Θ : Matrix ι ι ℝ, Θ.PosDef →
        (IsEstimate P S Θ ↔ ∃ Γ : Matrix ι ι ℝ,
          (∀ i j, Θ i j ≠ 0 → Γ i j = Real.sign (Θ i j)) ∧
          (∀ i j, Θ i j = 0 → Γ i j ∈ Set.Icc (-1) 1) ∧
          Θ⁻¹ - S - P ⊙ Γ = 0)) ∧
      (∀ Θ : Matrix ι ι ℝ, IsEstimate P S Θ → ∀ i,
        0 < Θ i i ∧ Θ⁻¹ i i = S i i + P i i ∧
          (P i i = 0 → Θ⁻¹ i i = S i i)))

end WantedExt.Biology.GraphicalLassoWanted
