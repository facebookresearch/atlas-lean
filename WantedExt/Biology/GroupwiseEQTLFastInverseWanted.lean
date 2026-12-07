/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import MathlibExt.Probability.Distributions.Laplace

/-! # Fast covariance inversion for the group-wise eQTL latent model -/

@[expose] public section

namespace WantedExt.Biology.GroupwiseEQTLFastInverseWanted

open scoped Matrix

/-- The covariance of the group-wise eQTL latent model admits two successive Woodbury
inversions. Here `B` maps hidden groups to genes and `W` maps confounders to genes. The model's
independent Laplace entry priors use `ProbabilityTheory.laplaceMeasure`.

The positive residual noise scale `σ₂` is explicit to ensure that the covariance and the
matrices inverted below are nonsingular; no rank assumption on `B` or `W` is needed.
The expression inverts only an `m × m` matrix and an `h × h` matrix, replacing the direct
`n × n` covariance inversion when the numbers of groups and confounders are small.

Source: W. Cheng, Y. Shi, X. Zhang and W. Wang, "Fast and robust group-wise eQTL mapping using
sparse graphical models", BMC Bioinformatics 16 (2015), 2, Theorem 1 and Eqs. (12)–(13),
https://doi.org/10.1186/s12859-014-0421-z. -/
public theorem_wanted covariance_inv_eq (n m h : ℕ)
    (B : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin n) (Fin h) ℝ)
    (σ₁ σ₂ : ℝ) (hσ₂ : 0 < σ₂) :
    let covariance : Matrix (Fin n) (Fin n) ℝ :=
      σ₂ ^ 2 • 1 + σ₁ ^ 2 • (B * Bᵀ) + W * Wᵀ
    let T : Matrix (Fin n) (Fin n) ℝ :=
      (σ₂ ^ 2)⁻¹ •
        (1 - σ₁ ^ 2 •
          (B * (σ₂ ^ 2 • 1 + σ₁ ^ 2 • (Bᵀ * B))⁻¹ * Bᵀ))
    let S : Matrix (Fin h) (Fin h) ℝ := 1 + Wᵀ * T * W
    covariance⁻¹ = T - T * W * S⁻¹ * Wᵀ * T

end WantedExt.Biology.GroupwiseEQTLFastInverseWanted
