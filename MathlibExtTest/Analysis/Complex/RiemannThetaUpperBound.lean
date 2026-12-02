/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.RiemannThetaUpperBound

open Complex Matrix
open scoped Real

variable {g : ℕ}

-- Under condition S. 3 the diagonal of `Im τ` is nondecreasing; `Y₀₀` is its smallest entry.
example {τ : Matrix (Fin 3) (Fin 3) ℂ} (h : Siegel.SiegelS3 τ) : (τ 0 0).im ≤ (τ 2 2).im :=
  h.im_diag_le (by decide)

example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.fundamentalDomain g) (hg : 0 < g)
    (i : Fin g) : (τ ⟨0, hg⟩ ⟨0, hg⟩).im ≤ (τ i i).im :=
  hτ.2.2.2.im_diag_le (Fin.le_def.mpr (Nat.zero_le _))

-- Under condition S. 3 the off-diagonal entries of `Im τ` are at most half the diagonal ones.
example {τ : Matrix (Fin 2) (Fin 2) ℂ} (hτ : τ ∈ Siegel.fundamentalDomain 2) :
    2 * |(τ 0 1).im| ≤ (τ 0 0).im :=
  hτ.2.2.2.two_mul_abs_im_le hτ.1.1 (by decide)

-- For `g = 1`, `ᵗv Y v = Y₀₀ v₀²`, so `c = 1` and `κ = Y₀₀` are admissible.
example {τ : Matrix (Fin 1) (Fin 1) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace 1) (z : Fin 1 → ℂ) :
    Siegel.thetaNorm τ z ^ 2 ≤
      (2 / (1 - Real.exp (-π * (1 * (τ 0 0).im)))) ^ (2 * 1) * (τ.map im).det ^ (1 / 2 : ℝ) := by
  have hκ : 0 < (τ 0 0).im := (Siegel.mem_upperHalfSpace_one_iff τ).mp hτ
  refine Siegel.thetaNorm_sq_le_of_diag hτ one_pos hκ (fun i ↦ ?_) (fun v ↦ ?_) z
  · fin_cases i
    exact le_rfl
  · simp [dotProduct, mulVec]
    nlinarith [sq_nonneg (v 0)]

-- On Siegel's fundamental domain the diagonal hypothesis is automatic.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hg : 0 < g) (hτ : τ ∈ Siegel.fundamentalDomain g)
    {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ v : Fin g → ℝ, c * ∑ i, (τ i i).im * v i ^ 2 ≤ v ⬝ᵥ (τ.map im) *ᵥ v)
    (m₁ m₂ : Fin g → ℝ) :
    Siegel.thetaNorm τ (τ *ᵥ (ofReal ∘ m₁) + ofReal ∘ m₂) ^ 2 ≤
      (2 / (1 - Real.exp (-π * (c * (τ ⟨0, hg⟩ ⟨0, hg⟩).im)))) ^ (2 * g) *
        (τ.map im).det ^ (1 / 2 : ℝ) :=
  Siegel.thetaNorm_sq_le_of_mem_fundamentalDomain hg hτ hc0 hc _
