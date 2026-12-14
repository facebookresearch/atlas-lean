/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Net decay rate of the latent reservoir under suppressive therapy

Under fully suppressive therapy the expected number of latently infected cells decays
exponentially at the net rate `δ = d_L + a - p`; a latency-reversing agent or an antiproliferative
therapy raises that rate, and halving the half-life means doubling it
(`latentReservoir_decay`).

Source: A. L. Hill, D. I. S. Rosenbloom, M. A. Nowak and R. F. Siliciano, "Insight into treatment
of HIV infection from viral dynamics models", Immunological Reviews 285 (2018), Section 3.1,
Equation 6, https://doi.org/10.1111/imr.12698.
-/

@[expose] public section

namespace MathlibExt.Biology.Epidemiology.LatentReservoir

open Real

/-- **Net decay rate of the latent reservoir under suppressive therapy.** Let the expected number
`L(t)` of latently infected cells satisfy `L' = p L - a L - d_L L` for all `t`, with
proliferation rate `p`, reactivation rate `a`, death rate `d_L` and `L(0) = L₀`, and let
`δ = d_L + a - p`. Then:

1. `L(t) = L₀ e^{-δ t}` for every `t`, and when `δ > 0` the half-life is `ln 2 / δ`:
   `L(ln 2 / δ) = L₀ / 2`;
2. multiplying the reactivation rate by `φ` gives the decay rate `δ + (φ - 1) a`, and reducing
   proliferation by the fraction `θ` gives `δ + θ p`;
3. when `δ > 0`, the half-life is halved, `ln 2 / δ' = (ln 2 / δ) / 2` for the new decay rate
   `δ'`, exactly when `φ = 1 + δ / a` (if `a > 0`), respectively `θ = δ / p` (if `p > 0`).

Source: A. L. Hill, D. I. S. Rosenbloom, M. A. Nowak and R. F. Siliciano, "Insight into treatment
of HIV infection from viral dynamics models", Immunological Reviews 285 (2018), Section 3.1
(Equation 6, Figure 7), https://doi.org/10.1111/imr.12698. -/
public theorem latentReservoir_decay (p a d_L L₀ : ℝ) (L : ℝ → ℝ)
    (hL : ∀ t, HasDerivAt L (p * L t - a * L t - d_L * L t) t) (h0 : L 0 = L₀) :
    (∀ t, L t = L₀ * exp (-(d_L + a - p) * t)) ∧
    (0 < d_L + a - p → L (log 2 / (d_L + a - p)) = L₀ / 2) ∧
    (∀ φ θ : ℝ, d_L + φ * a - p = (d_L + a - p) + (φ - 1) * a ∧
      d_L + a - (1 - θ) * p = (d_L + a - p) + θ * p) ∧
    (0 < d_L + a - p → 0 < a → ∀ φ : ℝ,
      (log 2 / (d_L + φ * a - p) = log 2 / (d_L + a - p) / 2 ↔ φ = 1 + (d_L + a - p) / a)) ∧
    (0 < d_L + a - p → 0 < p → ∀ θ : ℝ,
      (log 2 / (d_L + a - (1 - θ) * p) = log 2 / (d_L + a - p) / 2 ↔
        θ = (d_L + a - p) / p)) := by
  set δ := d_L + a - p with hδ
  -- `L(t) e^{δ t}` has derivative `0`, so it is constant.
  have hsol : ∀ t, L t = L₀ * exp (-δ * t) := by
    have hg : ∀ t, HasDerivAt (fun s => L s * exp (δ * s)) 0 t := by
      intro t
      have he : HasDerivAt (fun s => exp (δ * s)) (exp (δ * t) * δ) t := by
        simpa using ((hasDerivAt_id t).const_mul δ).exp
      convert (hL t).mul he using 1
      rw [hδ]
      ring
    have hconst : ∀ t, L t * exp (δ * t) = L 0 * exp (δ * 0) := fun t =>
      is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
        (fun s => (hg s).deriv) t 0
    intro t
    have := hconst t
    rw [h0, mul_zero, exp_zero, mul_one] at this
    have hexp : exp (-δ * t) = (exp (δ * t))⁻¹ := by rw [neg_mul, exp_neg]
    rw [hexp, ← this]
    field_simp
  -- Halving the half-life means doubling the decay rate.
  have hhalf : ∀ x : ℝ, 0 < δ → (log 2 / x = log 2 / δ / 2 ↔ x = 2 * δ) := by
    intro x hδ0
    have hl : 0 < log 2 := log_pos one_lt_two
    constructor
    · intro hx
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [div_zero] at hx
        have : 0 < log 2 / δ / 2 := by positivity
        linarith
      field_simp at hx
      nlinarith
    · rintro rfl
      field_simp
  refine ⟨hsol, fun hδ0 => ?_, fun φ θ => ⟨by ring, by ring⟩, fun hδ0 ha φ => ?_,
    fun hδ0 hp θ => ?_⟩
  · rw [hsol, show -δ * (log 2 / δ) = -log 2 by field_simp, exp_neg, exp_log two_pos]
    ring
  · rw [show d_L + φ * a - p = δ + (φ - 1) * a by rw [hδ]; ring, hhalf _ hδ0]
    constructor
    · intro h
      field_simp
      linarith
    · intro h
      rw [h]
      field_simp
      ring
  · rw [show d_L + a - (1 - θ) * p = δ + θ * p by rw [hδ]; ring, hhalf _ hδ0]
    constructor
    · intro h
      field_simp
      linarith
    · intro h
      rw [h]
      field_simp
      ring

end MathlibExt.Biology.Epidemiology.LatentReservoir
