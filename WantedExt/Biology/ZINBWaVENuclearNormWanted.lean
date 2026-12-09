/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.ZINBWaVE
public import MathlibExt.LinearAlgebra.Matrix.LowRankRecovery
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Wanted: nuclear-norm form of the ZINB-WaVE factor penalty
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.ZINBWaVENuclearNormWanted

open Domains.Biology.Omics.ZINBWaVE (rowsSq)
open MathlibExt.LinearAlgebra.Matrix.LowRankRecovery (nuclearNorm)
open scoped Matrix MatrixOrder

/-- For real weights `s` and `t`, the factor penalty of real matrices `S` (`n × K`) and `T`
(`K × J`) is `(s ‖S‖_F² + t ‖T‖_F²) / 2`, where `‖·‖_F²` is the sum of squared entries
(`rowsSq _ none`). -/
def factorPenalty {n J K : ℕ} (s t : ℝ)
    (S : Matrix (Fin n) (Fin K) ℝ) (T : Matrix (Fin K) (Fin J) ℝ) : ℝ :=
  (s * rowsSq S none + t * rowsSq T none) / 2

/-- For a real scale `ε`, the balanced factor penalty of real matrices `W` (`n × K`) and `α`
(`K × J`) is `ε / 2 * (‖W‖_F² / n + ‖α‖_F² / J)`, where `n` and `J` are the numbers of cells and
genes and `‖·‖_F²` is the sum of squared entries (`rowsSq _ none`): the factor penalty with weight
`ε / n` on `W` and `ε / J` on `α`. -/
def balancedFactorPenalty {n J K : ℕ} (ε : ℝ)
    (W : Matrix (Fin n) (Fin K) ℝ) (α : Matrix (Fin K) (Fin J) ℝ) : ℝ :=
  ε / 2 * (rowsSq W none / (n : ℝ) + rowsSq α none / (J : ℝ))

/-- **Nuclear-norm form of the ZINB-WaVE factor penalty.** For every finite real
`n × J` matrix `R`, its nuclear norm is `tr (sqrt (Rᵀ R))`. For `s, t > 0`, the
minimum of `(s ‖S‖_F² + t ‖T‖_F²) / 2` over `R = S T` is
`sqrt (s t) * nuclearNorm R`. The minimum ranges over all finite factor widths
`K`; `IsLeast` asserts both attainment and the lower bound.

For any thin SVD `R = U diag(σ) V` with `min n J` directions, orthonormal columns
of `U`, orthonormal rows of `V`, and nonnegative singular values (zeros allowed),
the factors `(t/s)^(1/4) U diag(sqrt σ)` and
`(s/t)^(1/4) diag(sqrt σ) V` reconstruct `R` and attain this minimum.
For `n, J > 0` and `ε > 0`, the balanced penalty has minimum
`ε / sqrt (n J) * nuclearNorm R`, the specialization `s = ε/n`, `t = ε/J`.
It is attained by `W = (n/J)^(1/4) U diag(sqrt σ)` and
`α = (J/n)^(1/4) diag(sqrt σ) V`; for every direction `k`,
`(∑ i, W i k ^ 2)/n = (∑ j, α k j ^ 2)/J = σ k / sqrt (n J)`.
Here `rowsSq _ none` is the existing squared Frobenius norm and `CFC.sqrt` is
the positive semidefinite matrix square root.

Source: D. Risso, F. Perraudeau, S. Gribkova, S. Dudoit and J.-P. Vert,
"A general and flexible method for signal extraction from single-cell RNA-seq
data", Nature Communications 9 (2018), 284, Methods, Lemma 1 and Corollary 1,
https://doi.org/10.1038/s41467-017-02554-5, PMCID PMC5773593. -/
public theorem_wanted nuclear_norm_factor_penalty
    (n J : ℕ) (R : Matrix (Fin n) (Fin J) ℝ) :
    nuclearNorm R = Matrix.trace (CFC.sqrt (Rᵀ * R)) ∧
    (∀ (s t : ℝ), 0 < s → 0 < t →
      IsLeast {c : ℝ | ∃ (K : ℕ) (S : Matrix (Fin n) (Fin K) ℝ)
          (T : Matrix (Fin K) (Fin J) ℝ), R = S * T ∧ c = factorPenalty s t S T}
        (Real.sqrt (s * t) * nuclearNorm R)) ∧
    (∀ (ε : ℝ), 0 < n → 0 < J → 0 < ε →
      IsLeast {c : ℝ | ∃ (K : ℕ) (W : Matrix (Fin n) (Fin K) ℝ)
          (α : Matrix (Fin K) (Fin J) ℝ),
          R = W * α ∧ c = balancedFactorPenalty ε W α}
        (ε / Real.sqrt ((n : ℝ) * (J : ℝ)) * nuclearNorm R)) ∧
    (∀ (U : Matrix (Fin n) (Fin (min n J)) ℝ)
        (σ : Fin (min n J) → ℝ) (V : Matrix (Fin (min n J)) (Fin J) ℝ),
      (∀ k, 0 ≤ σ k) → Uᵀ * U = 1 → V * Vᵀ = 1 →
      R = U * Matrix.diagonal σ * V →
      (∀ (s t : ℝ), 0 < s → 0 < t →
        let S := (t / s) ^ (1 / 4 : ℝ) •
          (U * Matrix.diagonal (fun k => Real.sqrt (σ k)))
        let T := (s / t) ^ (1 / 4 : ℝ) •
          (Matrix.diagonal (fun k => Real.sqrt (σ k)) * V)
        R = S * T ∧ factorPenalty s t S T = Real.sqrt (s * t) * nuclearNorm R) ∧
      (∀ (ε : ℝ), 0 < n → 0 < J → 0 < ε →
        let W := ((n : ℝ) / (J : ℝ)) ^ (1 / 4 : ℝ) •
          (U * Matrix.diagonal (fun k => Real.sqrt (σ k)))
        let α := ((J : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ) •
          (Matrix.diagonal (fun k => Real.sqrt (σ k)) * V)
        R = W * α ∧
        balancedFactorPenalty ε W α =
          ε / Real.sqrt ((n : ℝ) * (J : ℝ)) * nuclearNorm R ∧
        ∀ k : Fin (min n J),
          (∑ i, W i k ^ 2) / (n : ℝ) = σ k / Real.sqrt ((n : ℝ) * (J : ℝ)) ∧
          (∑ j, α k j ^ 2) / (J : ℝ) = σ k / Real.sqrt ((n : ℝ) * (J : ℝ))))

end WantedExt.Biology.ZINBWaVENuclearNormWanted
