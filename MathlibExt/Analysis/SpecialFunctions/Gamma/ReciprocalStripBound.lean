/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# A bound for the reciprocal Gamma function on vertical strips

Off the real axis, the reflection formula `Γ(s) Γ(1 - s) = π / sin (π s)` gives
`‖1 / Γ(s)‖ = ‖Γ(1 - s)‖ ‖sin (π s)‖ / π`. Euler's integral bounds `‖Γ(1 - s)‖` by
`Γ(1 - Re s)`, which stays bounded while `1 - Re s` runs over a compact subinterval of
`[1/2, ∞)`, and `‖sin (π s)‖ ≤ e^{π |Im s|}`. This covers the part `Re s ≤ 1/2` of a strip. On
`|Im s| ≥ 1` the recursion `Γ(s) = (s - 1) Γ(s - 1)` gives `‖1 / Γ(s)‖ ≤ ‖1 / Γ(s - 1)‖`, which
reduces the rest of the strip to that part.
-/

namespace Complex

open Real MeasureTheory Set

-- `‖Γ(z)‖ ≤ Γ(Re z)` for `Re z > 0`, from Euler's integral.
private theorem norm_Gamma_le_Gamma_re {z : ℂ} (hz : 0 < z.re) : ‖Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Gamma_eq_integral hz, Real.Gamma_eq_integral hz, GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    norm_cpow_eq_rpow_re_of_pos hx]
  simp

-- `‖sin z‖ ≤ e^{|Im z|}`.
private theorem norm_sin_le_exp_abs_im (z : ℂ) : ‖sin z‖ ≤ Real.exp |z.im| := by
  have h1 : ‖cexp (-z * I)‖ ≤ Real.exp |z.im| := by
    rw [norm_exp]
    exact Real.exp_le_exp.2 (by simpa using le_abs_self z.im)
  have h2 : ‖cexp (z * I)‖ ≤ Real.exp |z.im| := by
    rw [norm_exp]
    exact Real.exp_le_exp.2 (by simpa using neg_le_abs z.im)
  rw [sin, norm_div, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
  have := norm_sub_le (cexp (-z * I)) (cexp (z * I))
  linarith

-- Off the real axis, `‖1 / Γ(s)‖ = ‖Γ(1 - s)‖ ‖sin (π s)‖ / π`, by the reflection formula.
private theorem norm_inv_Gamma_eq {s : ℂ} (hs : s.im ≠ 0) :
    ‖(Gamma s)⁻¹‖ = ‖Gamma (1 - s)‖ * ‖sin (π * s)‖ / π := by
  have hG : Gamma s ≠ 0 := by
    refine Gamma_ne_zero fun m h => hs ?_
    simpa using congrArg Complex.im h
  have hsin : sin (π * s) ≠ 0 := by
    rw [Ne, sin_eq_zero_iff]
    rintro ⟨k, hk⟩
    have := congrArg Complex.im hk
    exact hs (by simpa [Real.pi_ne_zero] using this)
  have h := Gamma_mul_Gamma_one_sub s
  have : (Gamma s)⁻¹ = Gamma (1 - s) * sin (π * s) / π := by
    field_simp
    rw [h]
    field_simp
  rw [this, norm_div, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]

-- The bound on `a ≤ Re s ≤ 1/2`, by the reflection formula.
private theorem exists_norm_inv_Gamma_le_of_re_le_half (a : ℝ) :
    ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ 1 / 2 → s.im ≠ 0 →
      ‖(Gamma s)⁻¹‖ ≤ C * Real.exp (π * |s.im|) := by
  have hcont : ContinuousOn Real.Gamma (Icc (1 / 2) (1 - a)) := fun x hx =>
    (Real.differentiableAt_Gamma fun m => by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith [hx.1]).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨B / π, fun s hsa hs2 hs0 => ?_⟩
  have hre : 0 < (1 - s).re := by simp; linarith
  have hG : ‖Gamma (1 - s)‖ ≤ B := by
    refine (norm_Gamma_le_Gamma_re hre).trans ((le_abs_self _).trans ?_)
    refine hB _ ⟨?_, ?_⟩ <;> simp <;> linarith
  have hsin : ‖sin (π * s)‖ ≤ Real.exp (π * |s.im|) := by
    refine (norm_sin_le_exp_abs_im _).trans (le_of_eq ?_)
    simp [abs_mul, abs_of_pos Real.pi_pos]
  rw [norm_inv_Gamma_eq hs0, div_mul_eq_mul_div, div_le_div_iff_of_pos_right Real.pi_pos]
  exact mul_le_mul hG hsin (norm_nonneg _) ((norm_nonneg _).trans hG)

/-- **Reciprocal Gamma bound on vertical strips.** For real numbers $\sigma_0$ and $\sigma_1$ there
is a constant $C$ such that $\lvert 1/\Gamma(s)\rvert \le C e^{\pi \lvert t\rvert}$ for every
$s = \sigma + it$ with $\sigma_0 \le \sigma \le \sigma_1$ and $\lvert t\rvert \ge 1$. -/
public theorem exists_norm_inv_Gamma_le_exp_mul_abs_im (σ₀ σ₁ : ℝ) :
    ∃ C, ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ σ₁ → 1 ≤ |s.im| →
      ‖(Gamma s)⁻¹‖ ≤ C * Real.exp (π * |s.im|) := by
  obtain ⟨C, hC⟩ := exists_norm_inv_Gamma_le_of_re_le_half (min σ₀ (-1 / 2))
  have key : ∀ k : ℕ, ∀ s : ℂ, min σ₀ (-1 / 2) ≤ s.re → s.re ≤ 1 / 2 + k → 1 ≤ |s.im| →
      ‖(Gamma s)⁻¹‖ ≤ C * Real.exp (π * |s.im|) := by
    intro k
    induction k with
    | zero =>
      intro s h1 h2 h3
      exact hC s h1 (by simpa using h2) (abs_pos.1 (one_pos.trans_le h3))
    | succ k ih =>
      intro s h1 h2 h3
      by_cases hk : s.re ≤ 1 / 2 + k
      · exact ih s h1 hk h3
      · replace hk := not_le.1 hk
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hs1 : s - 1 ≠ 0 := by
          intro h
          have := congrArg Complex.im h
          simp only [sub_im, one_im, sub_zero, zero_im] at this
          norm_num [this] at h3
        have hrec := ih (s - 1) (by rw [sub_re, one_re]; linarith [min_le_right σ₀ (-1 / 2)])
          (by rw [sub_re, one_re]; push_cast at h2; linarith) (by simpa using h3)
        have hGs : Gamma s = (s - 1) * Gamma (s - 1) := by
          rw [← Gamma_add_one _ hs1, sub_add_cancel]
        have hn : 1 ≤ ‖s - 1‖ := h3.trans (by simpa using abs_im_le_norm (s - 1))
        rw [hGs, mul_inv, norm_mul]
        simp only [sub_im, one_im, sub_zero] at hrec
        calc ‖(s - 1)⁻¹‖ * ‖(Gamma (s - 1))⁻¹‖ ≤ 1 * ‖(Gamma (s - 1))⁻¹‖ := by
              gcongr
              rw [norm_inv]
              exact inv_le_one_of_one_le₀ hn
          _ ≤ C * Real.exp (π * |s.im|) := by rw [one_mul]; exact hrec
  refine ⟨C, fun s h0 h1 h2 => key ⌈σ₁⌉₊ s ((min_le_left _ _).trans h0) ?_ h2⟩
  have := Nat.le_ceil σ₁
  linarith

end Complex
