/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The mean minimizes the expected Bregman divergence

Let `φ` have a supporting-line slope `φ'` (`φ a + φ' a (b - a) ≤ φ b` for all `a`, `b`). For an integrable
random variable `Y` with mean `μ` (and `φ ∘ Y` integrable), the expected Bregman divergence
`E[φ(Y) - φ(x) - φ'(x) (Y - x)]` is minimized at `x = μ`.

## Main declarations

* `MeasureTheory.integral_bregman_mean_le`
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

/-- If `φ a + φ' a * (b - a) ≤ φ b` for all `a`, `b`, with `Y` and `φ(Y)` integrable and `E[Y] = μ`, then for every `x`,
`E[φ(Y) - φ(μ) - φ'(μ) (Y - μ)] ≤ E[φ(Y) - φ(x) - φ'(x) (Y - x)]`. -/
theorem integral_bregman_mean_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (φ : ℝ → ℝ) (φ' : ℝ → ℝ)
    (hY_int : Integrable Y P)
    (hφY_int : Integrable (fun ω => φ (Y ω)) P)
    (hfoc : ∀ a b : ℝ, φ a + φ' a * (b - a) ≤ φ b)
    (μ : ℝ) (hμ : ∫ ω, Y ω ∂P = μ)
    (x : ℝ) :
    ∫ ω, (φ (Y ω) - φ μ - φ' μ * (Y ω - μ)) ∂P ≤
    ∫ ω, (φ (Y ω) - φ x - φ' x * (Y ω - x)) ∂P := by
  have hInt : ∀ c, Integrable (fun ω => φ (Y ω) - φ c - φ' c * (Y ω - c)) P := by
    intro c
    apply Integrable.sub
    · exact hφY_int.sub (integrable_const _)
    · change Integrable (fun ω => φ' c * (Y ω - c)) P
      have heq : (fun ω => φ' c * (Y ω - c)) = fun ω => φ' c * Y ω - φ' c * c := by
        ext ω; ring
      rw [heq]
      exact (hY_int.const_mul _).sub (integrable_const _)
  suffices h : (0 : ℝ) ≤ (∫ ω, (φ (Y ω) - φ x - φ' x * (Y ω - x)) ∂P) -
    (∫ ω, (φ (Y ω) - φ μ - φ' μ * (Y ω - μ)) ∂P) by linarith
  rw [← integral_sub (hInt x) (hInt μ)]
  have heq : (fun ω => (φ (Y ω) - φ x - φ' x * (Y ω - x)) -
    (φ (Y ω) - φ μ - φ' μ * (Y ω - μ))) =
    fun ω => (φ μ - φ x + φ' x * x - φ' μ * μ) + (φ' μ - φ' x) * Y ω := by
    ext ω; ring
  rw [heq]
  have hI1 : Integrable (fun _ : Ω => (φ μ - φ x + φ' x * x - φ' μ * μ : ℝ)) P :=
    integrable_const _
  have hI2 : Integrable (fun ω => (φ' μ - φ' x) * Y ω) P := hY_int.const_mul _
  rw [integral_add hI1 hI2]
  have hc : ∫ _ : Ω, (φ μ - φ x + φ' x * x - φ' μ * μ : ℝ) ∂P =
      φ μ - φ x + φ' x * x - φ' μ * μ := by
    rw [integral_const]
    simp [probReal_univ]
  have hm : ∫ ω, (φ' μ - φ' x) * Y ω ∂P = (φ' μ - φ' x) * μ := by
    have : (fun ω => (φ' μ - φ' x) * Y ω) = fun ω => (φ' μ - φ' x) * Y ω := rfl
    rw [integral_const_mul, hμ]
  rw [hc, hm]
  linarith [hfoc x μ]

end MeasureTheory
