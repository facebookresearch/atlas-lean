/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.SemiDiscreteSISScheme
public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.StrongLaw
import MathlibExt.Probability.OrnsteinUhlenbeckEulerTransient

/-!
# Exponential extinction of the semi-discrete stochastic SIS scheme

## Main results

* `WantedExt.Biology.Epidemiology.SemiDiscreteSISExtinctionWanted.exponential_extinction_general`
  is a private theorem proving the same extinction bound without positivity of `β` and `σ`,
  the bound `σ² ≤ β / K²`, or the upper bound on the step size.
* `WantedExt.Biology.Epidemiology.SemiDiscreteSISExtinctionWanted.exponential_extinction`
  proves almost-sure eventual bounds on the normalized logarithm and a strictly negative rate
  under the source's parameter and step-size conditions.

The private helpers `WantedExt.Biology.Epidemiology.SemiDiscreteSISExtinctionWanted.schemeX_pos`,
`WantedExt.Biology.Epidemiology.SemiDiscreteSISExtinctionWanted.scheme_log_bound`, and
`WantedExt.Biology.Epidemiology.SemiDiscreteSISExtinctionWanted.brownian_grid_limit`
prove positivity of the transformed scheme, its telescoping logarithmic bound, and the
almost-sure grid limit from the strong law for independent Brownian increments.

Source: Y. Kiouvrekis and I. S. Stamatiou, "Domain preserving and strongly converging
explicit scheme for the stochastic SIS epidemic model", Journal of Computational and Applied
Mathematics 456 (2025), 116219, https://doi.org/10.1016/j.cam.2024.116219; preprint
arXiv:2307.14404, Theorem 3 (proved in Section 3), https://doi.org/10.48550/arXiv.2307.14404.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SemiDiscreteSISExtinctionWanted

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology
open WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted

private theorem schemeX_pos {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (K β b γ σ I₀ : ℝ) (hI₀ : I₀ ∈ Set.Ioo 0 K) (Δ : ℝ≥0) (ω : Ω) :
    ∀ n, 0 < schemeX B K β b γ σ I₀ Δ n ω := by
  intro n
  induction n with
  | zero => exact div_pos hI₀.1 (sub_pos.mpr hI₀.2)
  | succ n ih => exact mul_pos ih (Real.exp_pos _)

private theorem scheme_log_bound {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (K β b γ σ I₀ : ℝ) (hK : 0 < K) (hI₀ : I₀ ∈ Set.Ioo 0 K)
    (hσbg : σ ^ 2 * K ^ 2 ≤ b + γ) (Δ : ℝ≥0) (ω : Ω) (n : ℕ) :
    Real.log (schemeY K (schemeX B K β b γ σ I₀ Δ) n ω) ≤
      Real.log K + Real.log (I₀ / (K - I₀)) +
        (n : ℝ) * (Δ : ℝ) * (β - b - γ - σ ^ 2 * K ^ 2 / 2) +
        σ * K * (B (gridPt Δ n) ω - B 0 ω) := by
  have hx := schemeX_pos B K β b γ σ I₀ hI₀ Δ ω
  have hdrift (x : ℝ) (hx : 0 < x) : sisPhi K β b γ σ x ≤ β - b - γ := by
    have hq : 0 ≤ σ ^ 2 * K ^ 2 * x := by positivity
    have hfrac : σ ^ 2 * K ^ 2 * x / (1 + x) ≤ σ ^ 2 * K ^ 2 * x :=
      div_le_self hq (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hσbg hx.le
    dsimp [sisPhi, sisEta]
    linarith
  have hlog : ∀ n, Real.log (schemeX B K β b γ σ I₀ Δ n ω) ≤
      Real.log (I₀ / (K - I₀)) +
        (n : ℝ) * (Δ : ℝ) * (β - b - γ - σ ^ 2 * K ^ 2 / 2) +
        σ * K * (B (gridPt Δ n) ω - B 0 ω) := by
    intro n
    induction n with
    | zero => simp [schemeX, gridPt]
    | succ n ih =>
      rw [schemeX, Real.log_mul (hx n).ne' (Real.exp_pos _).ne', Real.log_exp]
      have hd := mul_le_mul_of_nonneg_right (hdrift _ (hx n)) Δ.coe_nonneg
      push_cast
      nlinarith
  have hden : 0 < 1 + schemeX B K β b γ σ I₀ Δ n ω := by linarith [hx n]
  have hy : 0 < schemeY K (schemeX B K β b γ σ I₀ Δ) n ω :=
    div_pos (mul_pos hK (hx n)) hden
  have hyle : schemeY K (schemeX B K β b γ σ I₀ Δ) n ω ≤
      K * schemeX B K β b γ σ I₀ Δ n ω :=
    div_le_self (mul_pos hK (hx n)).le (by linarith [hx n])
  have hl := Real.log_le_log hy hyle
  rw [Real.log_mul hK.ne' (hx n).ne'] at hl
  linarith [hlog n]

private theorem brownian_grid_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (Δ : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (B (gridPt Δ n) ω - B 0 ω) / (n : ℝ)) atTop (𝓝 0) := by
  let Z : ℕ → Ω → ℝ := fun n ω ↦ B (gridPt Δ (n + 1)) ω - B (gridPt Δ n) ω
  have hincrements := hB.iIndepFun_hasLaw_increments Δ
  have hind : iIndepFun Z P := by
    simpa [Z, gridPt] using hincrements.1
  have hlaw (n : ℕ) : HasLaw (Z n) (gaussianReal 0 Δ) P := by
    simpa [Z, gridPt] using hincrements.2 n
  have hint : Integrable (Z 0) P :=
    (hB.toIsPreBrownianReal.integrable_eval _).sub (hB.toIsPreBrownianReal.integrable_eval _)
  have hmean : ∫ ω, Z 0 ω ∂P = 0 := by
    rw [(hlaw 0).integral_eq, integral_id_gaussianReal]
  have hslln := strong_law_ae_real Z hint (fun i j hij ↦ hind.indepFun hij)
    (fun i ↦ (hlaw i).identDistrib (hlaw 0))
  rw [hmean] at hslln
  filter_upwards [hslln] with ω hω
  have htel (n : ℕ) : (∑ i ∈ Finset.range n, Z i ω) =
      B (gridPt Δ n) ω - B 0 ω := by
    simpa only [Z, gridPt, Nat.cast_zero, zero_mul] using
      Finset.sum_range_sub (fun j ↦ B (gridPt Δ j) ω) n
  exact hω.congr (fun n ↦ congrArg (fun x : ℝ ↦ x / (n : ℝ)) (htel n))

private theorem exponential_extinction_general {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (K β b γ σ I₀ : ℝ)
    (hK : 0 < K) (hγ : 0 < γ) (hb : 0 ≤ b)
    (hI₀ : I₀ ∈ Set.Ioo 0 K)
    (hRS : β / (b + γ) - σ ^ 2 * K ^ 2 / (2 * (b + γ)) < 1)
    (hσbg : σ ^ 2 * K ^ 2 ≤ b + γ)
    (Δ : ℝ≥0) (hΔ0 : 0 < Δ) :
    (∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      Real.log (schemeY K (schemeX B K β b γ σ I₀ Δ) n ω) /
          ((n : ℝ) * (Δ : ℝ)) ≤ β - b - γ - σ ^ 2 * K ^ 2 / 2 + ε) ∧
    β - b - γ - σ ^ 2 * K ^ 2 / 2 < 0
    := by
  have hbg : 0 < b + γ := add_pos_of_nonneg_of_pos hb hγ
  have hrate : β - b - γ - σ ^ 2 * K ^ 2 / 2 < 0 := by
    have hrs : (β - σ ^ 2 * K ^ 2 / 2) / (b + γ) < 1 := by
      convert hRS using 1; field_simp
    have := (div_lt_iff₀ hbg).mp hrs
    linarith
  refine ⟨?_, hrate⟩
  have hd : 0 < (Δ : ℝ) := by exact_mod_cast hΔ0
  filter_upwards [brownian_grid_limit hB Δ] with ω hω
  intro ε hε
  have herr : Tendsto (fun n : ℕ ↦
      (Real.log K + Real.log (I₀ / (K - I₀))) / ((n : ℝ) * (Δ : ℝ)) +
        σ * K * ((B (gridPt Δ n) ω - B 0 ω) / ((n : ℝ) * (Δ : ℝ))))
      atTop (𝓝 0) := by
    have hc := (tendsto_const_div_atTop_nhds_zero_nat
      (Real.log K + Real.log (I₀ / (K - I₀)))).div_const (Δ : ℝ)
    have hw := (hω.div_const (Δ : ℝ)).const_mul (σ * K)
    simpa only [div_div, zero_div, mul_zero, add_zero] using hc.add hw
  have he := herr.eventually_lt_const hε
  filter_upwards [he, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have ht : 0 < (n : ℝ) * (Δ : ℝ) := mul_pos (by exact_mod_cast hn0) hd
  have hbnd := (div_le_div_of_nonneg_right
    (scheme_log_bound B K β b γ σ I₀ hK hI₀ hσbg Δ ω n) ht.le)
  have heq : (Real.log K + Real.log (I₀ / (K - I₀)) +
      (n : ℝ) * (Δ : ℝ) * (β - b - γ - σ ^ 2 * K ^ 2 / 2) +
      σ * K * (B (gridPt Δ n) ω - B 0 ω)) / ((n : ℝ) * (Δ : ℝ)) =
      β - b - γ - σ ^ 2 * K ^ 2 / 2 +
      ((Real.log K + Real.log (I₀ / (K - I₀))) / ((n : ℝ) * (Δ : ℝ)) +
        σ * K * ((B (gridPt Δ n) ω - B 0 ω) / ((n : ℝ) * (Δ : ℝ)))) := by
    field_simp
    ring
  rw [heq] at hbnd
  linarith

-- The four source hypotheses `hβ`, `hσ`, `hσβ`, and `hΔ1` are not needed by the proof.
set_option linter.unusedVariables false in
/-- **Almost-sure exponential extinction of the semi-discrete stochastic SIS scheme.**
With the source's parameter conditions `K, β, γ, σ > 0`, `b ≥ 0` and `I₀ ∈ (0, K)`, assume
the stochastic reproduction number `β / (b + γ) - σ² K² / (2 (b + γ))` is below one, `σ² ≤ β / K²`, and `σ² K² ≤ b + γ`.
For every fixed step size `0 < Δ < 1`, almost surely
`limsup_{n → ∞} log Ŷ_n / (n Δ) ≤ β - b - γ - σ² K² / 2 < 0`, where
`Ŷ_n = schemeY K (schemeX B K β b γ σ I₀ Δ) n`.
The limsup bound is expressed by eventual bounds for every positive `ε`, allowing limsup
equal to negative infinity. Since `Δ > 0`, `n → ∞` is equivalent to `n Δ → ∞`.
For the scaled incidence `β I² / K`, the deterministic reproduction number is
`β / (b + γ)`; this corrects the extra factor `K` in the source's reproduction-number formula.

Source: Y. Kiouvrekis and I. S. Stamatiou, "Domain preserving and strongly converging
explicit scheme for the stochastic SIS epidemic model", Journal of Computational and Applied
Mathematics 456 (2025), 116219, https://doi.org/10.1016/j.cam.2024.116219; preprint
arXiv:2307.14404, Theorem 3 (proved in Section 3), https://doi.org/10.48550/arXiv.2307.14404. -/
public theorem exponential_extinction {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (K β b γ σ I₀ : ℝ)
    (hK : 0 < K) (hβ : 0 < β) (hγ : 0 < γ) (hb : 0 ≤ b) (hσ : 0 < σ)
    (hI₀ : I₀ ∈ Set.Ioo 0 K)
    (hRS : β / (b + γ) - σ ^ 2 * K ^ 2 / (2 * (b + γ)) < 1)
    (hσβ : σ ^ 2 ≤ β / K ^ 2) (hσbg : σ ^ 2 * K ^ 2 ≤ b + γ)
    (Δ : ℝ≥0) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) :
    (∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      Real.log (schemeY K (schemeX B K β b γ σ I₀ Δ) n ω) /
          ((n : ℝ) * (Δ : ℝ)) ≤ β - b - γ - σ ^ 2 * K ^ 2 / 2 + ε) ∧
    β - b - γ - σ ^ 2 * K ^ 2 / 2 < 0
    := by
  exact exponential_extinction_general hB K β b γ σ I₀ hK hγ hb hI₀ hRS hσbg Δ hΔ0

end WantedExt.Biology.Epidemiology.SemiDiscreteSISExtinctionWanted
