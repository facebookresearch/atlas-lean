/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stability of delayed rest-length remodelling with substrate friction

The linear standard-solid model is
`-η l'(t) = k₁ (l(t) - l₀) + k₂ (l(t) - L(t))` and
`L'(t) = γ (l(t - τ) - L(t - τ))` for `t > 0`, with constant histories
`l = l₀`, `L = L₀` on `[-τ, 0]`. Perturbations about `l = L = l₀` have the
characteristic function below, independent of the history values.

This module defines the division-free characteristic function `charFun` and proves
`re_neg_of_charFun_eq_zero`: if `k₁, k₂, γ > 0`, `η, τ ≥ 0` and
`k₁ + k₂ - γ * η - k₁ * γ * τ > 0`, every characteristic root has strictly
negative real part. The proof argues by contradiction from `0 ≤ z.re`: `z = 0` is
excluded since `charFun` there equals `γ * k₁ > 0`, and for `z ≠ 0` the weighted
equation `z.re * (charFun ..).re + z.im * (charFun ..).im = 0` expands to an
identity in `x = z.re`, `y = z.im` whose delay terms are controlled by `cos ≥ -1`
and `exp (-(x * τ)) ≤ 1`, contradicting the stability bound via the private
trigonometric estimate `aux_trig_nonneg`.

## References

Source: M. A. Dawi and J. J. Muñoz, "Stability bounds of a delay visco-elastic
rheological model with substrate friction", Journal of Mathematical Biology 83 (2021),
article 71, https://doi.org/10.1007/s00285-021-01699-8; preprint arXiv:2101.07372 (2021),
§2 and §3.1, Proposition 1 (the preprint's numbering),
https://doi.org/10.48550/arXiv.2101.07372.
-/

@[expose] public section

namespace WantedExt.Biology.DelayedViscoelasticWanted

/-- Division-free characteristic function of the linear delayed visco-elastic model,
$\chi(z) = \eta z^2 + (k_1 + k_2) z + \gamma e^{-z \tau} (\eta z + k_1)$ for $z \in \mathbb{C}$.
It also covers zero substrate friction, where the length balance is algebraic. -/
noncomputable def charFun (k₁ k₂ γ η τ : ℝ) (z : ℂ) : ℂ :=
  (η : ℂ) * z ^ 2 + ((k₁ + k₂ : ℝ) : ℂ) * z +
    (γ : ℂ) * Complex.exp (-z * (τ : ℂ)) * ((η : ℂ) * z + (k₁ : ℂ))

/-- Key estimate: for `0 ≤ u` and any `θ`,
`0 ≤ u ^ 2 + u * cos θ + θ ^ 2 - θ * sin θ`. Since `|sin θ| ≤ |θ|`, the part
`θ ^ 2 - θ * sin θ` is nonnegative. If `0 ≤ cos θ`, the part `u ^ 2 + u * cos θ`
is also nonnegative. Otherwise `|θ| > π / 2 > 3 / 2`, so
`θ ^ 2 - θ * sin θ > 3 / 4` dominates `u ^ 2 + u * cos θ ≥ -1 / 4`. -/
private theorem aux_trig_nonneg (u θ : ℝ) (hu : 0 ≤ u) :
    0 ≤ u ^ 2 + u * Real.cos θ + θ ^ 2 - θ * Real.sin θ := by
  have hsin_le : θ * Real.sin θ ≤ θ ^ 2 := by
    have h1 : |Real.sin θ| ≤ |θ| := Real.abs_sin_le_abs
    have h2 : θ * Real.sin θ ≤ |θ * Real.sin θ| := le_abs_self _
    have h3 : |θ * Real.sin θ| = |θ| * |Real.sin θ| := abs_mul _ _
    have h4 : |θ| * |Real.sin θ| ≤ |θ| * |θ| :=
      mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have h5 : |θ| * |θ| = θ ^ 2 := by
      calc |θ| * |θ| = |θ| ^ 2 := by ring
        _ = θ ^ 2 := sq_abs θ
    linarith
  by_cases hcos : 0 ≤ Real.cos θ
  · have huc : 0 ≤ u ^ 2 + u * Real.cos θ :=
      add_nonneg (sq_nonneg u) (mul_nonneg hu hcos)
    linarith
  · have hcos_neg : Real.cos θ < 0 := lt_of_not_ge hcos
    have hθ : Real.pi / 2 < |θ| := by
      by_contra hle
      have hle' : |θ| ≤ Real.pi / 2 := le_of_not_gt hle
      have hmem := abs_le.mp hle'
      have hnn := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hmem.1 hmem.2
      linarith
    have hsin1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have habs : 3 / 2 < |θ| := by linarith
    have hle : θ * Real.sin θ ≤ |θ| := by
      calc θ * Real.sin θ ≤ |θ * Real.sin θ| := le_abs_self _
        _ = |θ| * |Real.sin θ| := abs_mul _ _
        _ ≤ |θ| * 1 := mul_le_mul_of_nonneg_left hsin1 (abs_nonneg _)
        _ = |θ| := mul_one _
    have hfac : 0 < (|θ| - 3 / 2) * (|θ| + 1 / 2) :=
      mul_pos (by linarith) (by linarith [abs_nonneg θ])
    have hsq : |θ| ^ 2 = θ ^ 2 := sq_abs θ
    have hbig : 3 / 4 < θ ^ 2 - θ * Real.sin θ := by linarith
    have hcos1 : Real.cos θ ^ 2 ≤ 1 := by
      have h := Real.cos_sq_add_sin_sq θ
      have hs := sq_nonneg (Real.sin θ)
      linarith
    have hsmall : -1 / 4 ≤ u ^ 2 + u * Real.cos θ := by
      linarith [sq_nonneg (u + Real.cos θ / 2), hcos1]
    linarith

/-- Computation of the weighted sum `z.re * (charFun ..).re + z.im * (charFun ..).im`
for `x = z.re` and `y = z.im`: with `r = x ^ 2 + y ^ 2`, `E = exp (-(x * τ))`,
`C = cos (y * τ)` and `S = sin (y * τ)` it equals
`η * x * r + (k₁ + k₂) * r + γ * E * ((η * r + k₁ * x) * C - k₁ * y * S)`. -/
private theorem aux_weighted_charFun (k₁ k₂ γ η τ x y : ℝ) (z : ℂ)
    (hx : z.re = x) (hy : z.im = y) :
    z.re * (charFun k₁ k₂ γ η τ z).re + z.im * (charFun k₁ k₂ γ η τ z).im =
      η * x * (x ^ 2 + y ^ 2) + (k₁ + k₂) * (x ^ 2 + y ^ 2) +
        γ * Real.exp (-(x * τ)) *
          ((η * (x ^ 2 + y ^ 2) + k₁ * x) * Real.cos (y * τ) -
            k₁ * y * Real.sin (y * τ)) := by
  have hXre : (-z * (τ : ℂ)).re = -(x * τ) := by
    rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, hx, hy]
    ring
  have hXim : (-z * (τ : ℂ)).im = -(y * τ) := by
    rw [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, hx, hy]
    ring
  have hexp_re : (Complex.exp (-z * (τ : ℂ))).re =
      Real.exp (-(x * τ)) * Real.cos (y * τ) := by
    rw [Complex.exp_re, hXre, hXim, Real.cos_neg]
  have hexp_im : (Complex.exp (-z * (τ : ℂ))).im =
      -(Real.exp (-(x * τ)) * Real.sin (y * τ)) := by
    rw [Complex.exp_im, hXre, hXim, Real.sin_neg]
    ring
  simp only [charFun, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, pow_two, hx, hy, hexp_re, hexp_im]
  ring

/-- From the weighted characteristic equation at `x = z.re`, `y = z.im` with `0 ≤ x`
and `0 < x ^ 2 + y ^ 2`, the stability bound `0 < k₁ + k₂ - γ * η - k₁ * γ * τ`
gives a contradiction: dropping the nonnegative `η * x * r` term and bounding the
`cos` factor below by `-1` and `exp (-(x * τ))` above by `1` yields
`γ * E * k₁ * (y * S - x * C) > r * (k₁ * γ * τ)`, hence `y * S - x * C > τ * r`
since `γ * E * k₁ > 0`, against `aux_trig_nonneg` applied with `u = τ * x` and
`θ = τ * y`. There is deliberately no `0 < k₂` hypothesis: `k₂` enters only through `hbound`. -/
private theorem aux_main_ineq {k₁ k₂ γ η τ x y : ℝ}
    (hk₁ : 0 < k₁) (hγ : 0 < γ) (hη : 0 ≤ η) (hτ : 0 ≤ τ)
    (hbound : 0 < k₁ + k₂ - γ * η - k₁ * γ * τ)
    (h : 0 ≤ x) (hr : 0 < x ^ 2 + y ^ 2)
    (hEq : 0 = η * x * (x ^ 2 + y ^ 2) + (k₁ + k₂) * (x ^ 2 + y ^ 2) +
        γ * Real.exp (-(x * τ)) *
          ((η * (x ^ 2 + y ^ 2) + k₁ * x) * Real.cos (y * τ) -
            k₁ * y * Real.sin (y * τ))) : False := by
  have hE0 : 0 < Real.exp (-(x * τ)) := Real.exp_pos _
  have hxτ : 0 ≤ x * τ := mul_nonneg h hτ
  have hE1 : Real.exp (-(x * τ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have hC : -1 ≤ Real.cos (y * τ) := Real.neg_one_le_cos _
  have hkey : y * Real.sin (y * τ) - x * Real.cos (y * τ) ≤ τ * (x ^ 2 + y ^ 2) := by
    have hk := aux_trig_nonneg (τ * x) (τ * y) (mul_nonneg hτ h)
    have e1 : τ * x = x * τ := mul_comm _ _
    have e2 : τ * y = y * τ := mul_comm _ _
    rw [e1, e2] at hk
    by_cases hτ0 : τ = 0
    · subst hτ0
      simp only [mul_zero, Real.sin_zero, Real.cos_zero, mul_one, zero_mul]
      linarith [h]
    · have hτp : 0 < τ := lt_of_le_of_ne hτ (Ne.symm hτ0)
      have heq : τ * (τ * (x ^ 2 + y ^ 2) - (y * Real.sin (y * τ) - x * Real.cos (y * τ))) =
          (x * τ) ^ 2 + (x * τ) * Real.cos (y * τ) + (y * τ) ^ 2 -
            (y * τ) * Real.sin (y * τ) := by ring
      have hmul : 0 ≤ τ * (τ * (x ^ 2 + y ^ 2) -
          (y * Real.sin (y * τ) - x * Real.cos (y * τ))) := by
        rw [heq]
        exact hk
      have hnonneg : 0 ≤ τ * (x ^ 2 + y ^ 2) - (y * Real.sin (y * τ) - x * Real.cos (y * τ)) :=
        nonneg_of_mul_nonneg_right hmul hτp
      linarith
  have hrnn : 0 ≤ x ^ 2 + y ^ 2 := le_of_lt hr
  have hηx : 0 ≤ η * x * (x ^ 2 + y ^ 2) := mul_nonneg (mul_nonneg hη h) hrnn
  have hγEηr : 0 ≤ γ * Real.exp (-(x * τ)) * η * (x ^ 2 + y ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hγ) (le_of_lt hE0)) hη) hrnn
  have hC' : -(γ * Real.exp (-(x * τ)) * η * (x ^ 2 + y ^ 2)) ≤
      γ * Real.exp (-(x * τ)) * η * (x ^ 2 + y ^ 2) * Real.cos (y * τ) := by
    calc -(γ * Real.exp (-(x * τ)) * η * (x ^ 2 + y ^ 2))
        = γ * Real.exp (-(x * τ)) * η * (x ^ 2 + y ^ 2) * -1 := by ring
      _ ≤ γ * Real.exp (-(x * τ)) * η * (x ^ 2 + y ^ 2) * Real.cos (y * τ) :=
          mul_le_mul_of_nonneg_left hC hγEηr
  have hEηr : γ * Real.exp (-(x * τ)) * η * (x ^ 2 + y ^ 2) ≤ γ * η * (x ^ 2 + y ^ 2) := by
    calc γ * Real.exp (-(x * τ)) * η * (x ^ 2 + y ^ 2)
        = γ * η * (x ^ 2 + y ^ 2) * Real.exp (-(x * τ)) := by ring
      _ ≤ γ * η * (x ^ 2 + y ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hE1 (mul_nonneg (mul_nonneg (le_of_lt hγ) hη) hrnn)
      _ = γ * η * (x ^ 2 + y ^ 2) := by ring
  have hcomb : (x ^ 2 + y ^ 2) * (k₁ + k₂ - γ * η) ≤
      γ * Real.exp (-(x * τ)) * k₁ * (y * Real.sin (y * τ) - x * Real.cos (y * τ)) := by
    linarith [hEq, hηx, hC', hEηr]
  have hlt : (x ^ 2 + y ^ 2) * (k₁ * γ * τ) < (x ^ 2 + y ^ 2) * (k₁ + k₂ - γ * η) := by
    have hb : k₁ * γ * τ < k₁ + k₂ - γ * η := by linarith
    exact mul_lt_mul_of_pos_left hb hr
  have hEsmall : γ * Real.exp (-(x * τ)) * k₁ * (τ * (x ^ 2 + y ^ 2)) ≤
      (x ^ 2 + y ^ 2) * (k₁ * γ * τ) := by
    calc γ * Real.exp (-(x * τ)) * k₁ * (τ * (x ^ 2 + y ^ 2))
        = (x ^ 2 + y ^ 2) * (k₁ * γ * τ) * Real.exp (-(x * τ)) := by ring
      _ ≤ (x ^ 2 + y ^ 2) * (k₁ * γ * τ) * 1 :=
          mul_le_mul_of_nonneg_left hE1
            (mul_nonneg hrnn (mul_nonneg (mul_nonneg (le_of_lt hk₁) (le_of_lt hγ)) hτ))
      _ = (x ^ 2 + y ^ 2) * (k₁ * γ * τ) := by ring
  have hpos : 0 < γ * Real.exp (-(x * τ)) * k₁ := mul_pos (mul_pos hγ hE0) hk₁
  have hchain : γ * Real.exp (-(x * τ)) * k₁ * (τ * (x ^ 2 + y ^ 2)) <
      γ * Real.exp (-(x * τ)) * k₁ * (y * Real.sin (y * τ) - x * Real.cos (y * τ)) := by
    linarith [hcomb, hlt, hEsmall]
  have hfinal : τ * (x ^ 2 + y ^ 2) < y * Real.sin (y * τ) - x * Real.cos (y * τ) := by
    by_contra hle
    have hle' : y * Real.sin (y * τ) - x * Real.cos (y * τ) ≤ τ * (x ^ 2 + y ^ 2) :=
      le_of_not_gt hle
    have hle'' := mul_le_mul_of_nonneg_left hle' (le_of_lt hpos)
    linarith [hchain, hle'']
  linarith [hfinal, hkey]

/-- **Sufficient stability bound** for the linear delayed visco-elastic model:
if `k₁, k₂, γ > 0`, `η, τ ≥ 0` and `k₁ + k₂ - γ η - k₁ γ τ > 0`, every
characteristic root has strictly negative real part (spectral asymptotic stability).
The division-free formulation includes `η = 0` and `τ = 0`.

Increasing delay, remodelling rate or substrate friction decreases the sufficient
stability margin (weakly for the rate when `η = τ = 0`); the bound is not necessary.

Source: M. A. Dawi and J. J. Muñoz, "Stability bounds of a delay visco-elastic
rheological model with substrate friction", Journal of Mathematical Biology 83 (2021),
article 71, https://doi.org/10.1007/s00285-021-01699-8; preprint arXiv:2101.07372 (2021),
§2 and §3.1, Proposition 1 (the preprint's numbering),
https://doi.org/10.48550/arXiv.2101.07372. -/
public theorem re_neg_of_charFun_eq_zero {k₁ k₂ γ η τ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hγ : 0 < γ) (hη : 0 ≤ η) (hτ : 0 ≤ τ)
    (hbound : 0 < k₁ + k₂ - γ * η - k₁ * γ * τ) :
    ∀ z : ℂ, charFun k₁ k₂ γ η τ z = 0 → z.re < 0 := by
  intro z hz
  -- Keep the model's positive branch stiffness; the estimate below needs only `hbound`.
  have _ := hk₂
  by_contra hlt
  have h : 0 ≤ z.re := le_of_not_gt hlt
  by_cases hz0 : z = 0
  · subst hz0
    have h0 : charFun k₁ k₂ γ η τ 0 = (γ : ℂ) * (k₁ : ℂ) := by
      simp [charFun]
    rw [h0] at hz
    have h1 : (γ : ℂ) ≠ 0 := by
      intro hcon
      have h2 := congrArg Complex.re hcon
      rw [Complex.ofReal_re, Complex.zero_re] at h2
      exact ne_of_gt hγ h2
    have h2 : (k₁ : ℂ) ≠ 0 := by
      intro hcon
      have h3 := congrArg Complex.re hcon
      rw [Complex.ofReal_re, Complex.zero_re] at h3
      exact ne_of_gt hk₁ h3
    exact mul_ne_zero h1 h2 hz
  · have hr : 0 < z.re ^ 2 + z.im ^ 2 := by
      have h1 : 0 ≤ z.re ^ 2 + z.im ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
      have h2 : z.re ^ 2 + z.im ^ 2 ≠ 0 := by
        intro hcon
        have hx2 : z.re ^ 2 = 0 := by linarith [sq_nonneg z.re, sq_nonneg z.im]
        have hy2 : z.im ^ 2 = 0 := by linarith [sq_nonneg z.re, sq_nonneg z.im]
        have hre : z.re = 0 := sq_eq_zero_iff.mp hx2
        have him : z.im = 0 := sq_eq_zero_iff.mp hy2
        exact hz0 (Complex.ext hre him)
      exact lt_of_le_of_ne h1 (Ne.symm h2)
    have hEq0 : z.re * (charFun k₁ k₂ γ η τ z).re + z.im * (charFun k₁ k₂ γ η τ z).im = 0 := by
      rw [hz]
      simp
    have hEq := aux_weighted_charFun k₁ k₂ γ η τ z.re z.im z rfl rfl
    rw [hEq] at hEq0
    exact aux_main_ineq hk₁ hγ hη hτ hbound h hr hEq0.symm

end WantedExt.Biology.DelayedViscoelasticWanted
