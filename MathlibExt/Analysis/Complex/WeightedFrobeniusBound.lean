/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic

/-!
# Frobenius bounds for weighted bilinear sums

For complex arrays `b : ρ → σ → ℂ`, `c : σ → τ → ℂ` and real weights `0 ≤ a s ≤ 1`,
`∑_{r,t} |∑_s a_s b_{rs} c_{st}|² ≤ (∑_{r,s} |b_{rs}|²) (∑_{s,t} |c_{st}|²)`: the Frobenius norm of
`B diag(a) C` is at most `‖B‖_F ‖C‖_F`, by Cauchy–Schwarz in `s` and `a_s² ≤ 1`.
-/

@[expose] public section

namespace Complex

open Finset in
/-- With weights `0 ≤ a s ≤ 1` over finite index sets,
`∑_{r,t} ‖∑_s a_s b_{rs} c_{st}‖² ≤ (∑ ‖b‖²) (∑ ‖c‖²)`. -/
theorem sum_norm_sum_ofReal_mul_mul_sq_le {ρ σ τ : Type*} [Fintype ρ] [Fintype σ] [Fintype τ]
    (a : σ → ℝ) (ha0 : ∀ s, 0 ≤ a s) (ha1 : ∀ s, a s ≤ 1)
    (b : ρ → σ → ℂ) (c : σ → τ → ℂ) :
    ∑ r : ρ, ∑ t : τ, ‖∑ s : σ, (a s : ℂ) * b r s * c s t‖ ^ 2 ≤
    (∑ r : ρ, ∑ s : σ, ‖b r s‖ ^ 2) * (∑ s : σ, ∑ t : τ, ‖c s t‖ ^ 2) := by
  have key : ∀ (r : ρ) (t : τ), ‖∑ s : σ, (a s : ℂ) * b r s * c s t‖ ^ 2 ≤
      (∑ s : σ, ‖b r s‖ ^ 2) * (∑ s : σ, ‖c s t‖ ^ 2) := by
    intro r t
    have h1 : ‖∑ s : σ, (a s : ℂ) * b r s * c s t‖ ≤
        ∑ s : σ, ‖(a s : ℂ) * b r s‖ * ‖c s t‖ := by
      calc ‖∑ s : σ, (a s : ℂ) * b r s * c s t‖
          ≤ ∑ s : σ, ‖(a s : ℂ) * b r s * c s t‖ := norm_sum_le _ _
        _ = ∑ s : σ, ‖(a s : ℂ) * b r s‖ * ‖c s t‖ := by
            congr 1; ext s; exact norm_mul _ _
    have h2 : (∑ s : σ, ‖(a s : ℂ) * b r s‖ * ‖c s t‖) ^ 2 ≤
        (∑ s : σ, ‖(a s : ℂ) * b r s‖ ^ 2) * (∑ s : σ, ‖c s t‖ ^ 2) := by
      exact Finset.sum_mul_sq_le_sq_mul_sq univ (fun s => ‖(↑(a s) : ℂ) * b r s‖) (fun s => ‖c s t‖)
    have h3 : ∑ s : σ, ‖(a s : ℂ) * b r s‖ ^ 2 ≤ ∑ s : σ, ‖b r s‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro s _
      have has_norm : ‖(↑(a s) : ℂ)‖ = a s := by
        simp [Complex.norm_real, abs_of_nonneg (ha0 s)]
      rw [norm_mul, has_norm]
      have ha1s : a s ≤ 1 := ha1 s
      have ha0s : 0 ≤ a s := ha0 s
      have : a s ^ 2 ≤ 1 := by nlinarith [sq_abs (a s)]
      calc (a s * ‖b r s‖) ^ 2 = a s ^ 2 * ‖b r s‖ ^ 2 := by ring
        _ ≤ 1 * ‖b r s‖ ^ 2 := by gcongr
        _ = ‖b r s‖ ^ 2 := one_mul _
    have h1sq : ‖∑ s : σ, (a s : ℂ) * b r s * c s t‖ ^ 2 ≤
        (∑ s : σ, ‖(a s : ℂ) * b r s‖ * ‖c s t‖) ^ 2 := by
      gcongr
    have h4 : (0 : ℝ) ≤ ∑ s : σ, ‖c s t‖ ^ 2 :=
      Finset.sum_nonneg (fun s _ => sq_nonneg (‖c s t‖))
    calc ‖∑ s : σ, (a s : ℂ) * b r s * c s t‖ ^ 2
        ≤ (∑ s : σ, ‖(a s : ℂ) * b r s‖ * ‖c s t‖) ^ 2 := h1sq
      _ ≤ (∑ s : σ, ‖(a s : ℂ) * b r s‖ ^ 2) * (∑ s : σ, ‖c s t‖ ^ 2) := h2
      _ ≤ (∑ s : σ, ‖b r s‖ ^ 2) * (∑ s : σ, ‖c s t‖ ^ 2) := by
          exact mul_le_mul_of_nonneg_right h3 h4
  calc ∑ r : ρ, ∑ t : τ, ‖∑ s : σ, (a s : ℂ) * b r s * c s t‖ ^ 2
      ≤ ∑ r : ρ, ∑ t : τ, ((∑ s : σ, ‖b r s‖ ^ 2) * (∑ s : σ, ‖c s t‖ ^ 2)) := by
        gcongr with r _ t _
        exact key r t
    _ = (∑ r : ρ, ∑ s : σ, ‖b r s‖ ^ 2) * (∑ s : σ, ∑ t : τ, ‖c s t‖ ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        congr 1
        rw [Finset.sum_comm]

end Complex
