/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.SiegelFirstMinimum

open Matrix

namespace Siegel

-- The square of the first minimum of `Im τ` is at least `√3 / 2` on `𝔉_g`.
example (g : ℕ) [NeZero g] {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ fundamentalDomain g) :
    √3 / 2 ≤ hτ.1.2.succMin 0 :=
  (sqrt_three_div_two_le_succMin_zero hτ hτ.1.2).1

-- In genus two, the bound for the nonzero vector `(1, -1)`: `y₀₀ - 2 y₀₁ + y₁₁ ≥ √3 / 2`.
example {τ : Matrix (Fin 2) (Fin 2) ℂ} (hτ : τ ∈ fundamentalDomain 2) :
    √3 / 2 ≤ (Int.cast ∘ ![(1 : ℤ), -1] : Fin 2 → ℝ) ⬝ᵥ (τ.map Complex.im) *ᵥ
      (Int.cast ∘ ![(1 : ℤ), -1]) :=
  (sqrt_three_div_two_le_succMin_zero hτ hτ.1.2).2 _ (by decide)

-- In genus one, `Im τ · n² ≥ √3 / 2` for every nonzero integer `n`.
example {τ : Matrix (Fin 1) (Fin 1) ℂ} (hτ : τ ∈ fundamentalDomain 1) (n : ℤ) (hn : n ≠ 0) :
    √3 / 2 ≤ (τ 0 0).im * n ^ 2 := by
  have h := (sqrt_three_div_two_le_succMin_zero hτ hτ.1.2).2 (fun _ ↦ n)
    (fun h ↦ hn (congrFun h 0))
  simpa [dotProduct, mulVec, sq, mul_comm, mul_left_comm, mul_assoc] using h

-- The bound is a positive lower bound for every value of `ᵗn Y n` at `n ≠ 0`.
example (g : ℕ) [NeZero g] {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ fundamentalDomain g)
    (n : Fin g → ℤ) (hn : n ≠ 0) :
    0 < (Int.cast ∘ n : Fin g → ℝ) ⬝ᵥ (τ.map Complex.im) *ᵥ (Int.cast ∘ n) :=
  lt_of_lt_of_le (by positivity) ((sqrt_three_div_two_le_succMin_zero hτ hτ.1.2).2 n hn)

end Siegel

#print axioms Siegel.sqrt_three_div_two_le_succMin_zero
