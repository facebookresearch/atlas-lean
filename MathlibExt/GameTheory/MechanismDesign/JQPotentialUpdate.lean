/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQPotential
public import MathlibExt.GameTheory.MechanismDesign.JQExpEstimates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # CDF values under a bounded or lowered pricing potential

For a CDF `F` and a price `p`, `pricingPotential F p = log (1 + p (1 - F(p)) / F(p))`
(`JQPotential`). Lemma 21 of Jin, Lu, Qi, Tang and Xiao, *Tight approximation ratio of anonymous
pricing* (arXiv:1811.00763), is stated in §5.5 and proved in Appendix I, where the process
DIMINISH lowers a buyer's potential by `D = R(γ') - R(γ)`. This file states the facts about
single CDF values that Analysis 0 of that proof uses (facts (b) and (c), from Lemmas 37 and 38):

* `pricingPotential_eq_log`: the potential as `log (1 + p (1 - F(p)) / F(p))`;
* `le_cdf_of_pricingPotential_le`, `one_sub_cdf_le_of_pricingPotential_le` (fact (b) there): if
  `u > 0`, `0 < F(u) ≤ 1` and `pricingPotential F u ≤ D`, then `u / (u + exp D - 1) ≤ F(u)`;
* `pricingPotential_sub_iff`: for `p > 1`, `F(p), F'(p) ∈ (0, 1]` and `D ≥ 0`, lowering the
  potential at `p` by exactly `D` is the update
  `F'(p) = p F(p) / (p exp (-D) + (p - 1) F(p) (1 - exp (-D)))`;
* `exp_Q_sub_mul_le_of_diminish`, `exp_Q_sub_mul_le_of_pricingPotential` (fact (c) there): if
  moreover `1 < p ≤ γ' ≤ γ` and `R γ' = R γ + D`, the updated value is at least
  `exp (Q γ' - Q γ) F(p)`.

All statements concern values at a single price; no CDF is constructed, and Algorithm 3
(DIMINISH) itself is not formalized. The source applies fact (b) at the right limit
`F_k(ū_k⁺)` with `D = Δ_k > 0`, and fact (c) to its diminished CDF at prices
`p ∈ [v̄_k, ū_k]`, where `1 < v̄_k` and `ū_k ≤ γ̄_k < γ_k`. The statements here take real values
at any admissible price and allow `γ' = γ`, so `D = 0`.
-/

@[expose] public section

open Real Set

namespace MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant

/-- **The potential as a logarithm.** For any function `F : ℝ → ℝ` and any real `p`,
`pricingPotential F p = log (1 + p (1 - F(p)) / F(p))`, with real division and logarithm.
At `F(p) = 0` the quotient is zero under this convention; it does not represent finite odds. -/
theorem pricingPotential_eq_log (F : ℝ → ℝ) (p : ℝ) :
    pricingPotential F p = Real.log (1 + p * (1 - F p) / F p) := by
  rw [pricingPotential, mul_div_assoc]

/-- For `p ≥ 0` and `0 < F(p) ≤ 1`, the potential is nonnegative. -/
private theorem pricingPotential_nonneg {F : ℝ → ℝ} {p : ℝ} (hp : 0 ≤ p) (hF0 : 0 < F p)
    (hF1 : F p ≤ 1) : 0 ≤ pricingPotential F p := by
  rw [pricingPotential_eq_log]
  refine Real.log_nonneg ?_
  have : 0 ≤ p * (1 - F p) / F p := div_nonneg (mul_nonneg hp (by linarith)) hF0.le
  linarith

private theorem le_cdf_aux {u F D : ℝ} (hu : 0 < u) (hF0 : 0 < F) (hF1 : F ≤ 1)
    (hD : 0 ≤ D) (hpot : Real.log (1 + u * (1 - F) / F) ≤ D) :
    u / (u + Real.exp D - 1) ≤ F := by
  have harg : 0 < 1 + u * (1 - F) / F := by
    have : 0 ≤ u * (1 - F) / F := div_nonneg (mul_nonneg hu.le (sub_nonneg.mpr hF1)) hF0.le
    linarith
  have hexp : 1 + u * (1 - F) / F ≤ Real.exp D := by
    rw [← Real.exp_log harg]
    exact Real.exp_le_exp.mpr hpot
  have hE : 1 ≤ Real.exp D := Real.one_le_exp hD
  have hden : 0 < u + Real.exp D - 1 := by linarith
  rw [div_le_iff₀ hden]
  have hmul : F * (1 + u * (1 - F) / F) ≤ F * Real.exp D :=
    mul_le_mul_of_nonneg_left hexp hF0.le
  have hsimp : F * (1 + u * (1 - F) / F) = F + u * (1 - F) := by
    field_simp
  linarith

private theorem one_sub_cdf_le_aux {u F D : ℝ} (hu : 0 < u) (hF0 : 0 < F) (hF1 : F ≤ 1)
    (hD : 0 ≤ D) (hpot : Real.log (1 + u * (1 - F) / F) ≤ D) :
    1 - F ≤ (Real.exp D - 1) / (u + Real.exp D - 1) := by
  have h := le_cdf_aux hu hF0 hF1 hD hpot
  have hE : 1 ≤ Real.exp D := Real.one_le_exp hD
  have hden : 0 < u + Real.exp D - 1 := by linarith
  have heq : 1 - u / (u + Real.exp D - 1) = (Real.exp D - 1) / (u + Real.exp D - 1) := by
    field_simp
    ring
  linarith

private theorem log_sub_iff_aux {p F F' D : ℝ} (hp : 1 < p) (hF0 : 0 < F) (hF1 : F ≤ 1)
    (hF'0 : 0 < F') (hF'1 : F' ≤ 1) (hD : 0 ≤ D) :
    Real.log (1 + p * (1 - F') / F') = Real.log (1 + p * (1 - F) / F) - D ↔
      F' = p * F / (p * Real.exp (-D) + (p - 1) * F * (1 - Real.exp (-D))) := by
  have hp0 : 0 < p := by linarith
  have heD0 : 0 < Real.exp (-D) := Real.exp_pos _
  have heD1 : Real.exp (-D) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hden : 0 < p * Real.exp (-D) + (p - 1) * F * (1 - Real.exp (-D)) := by
    have : 0 ≤ (p - 1) * F * (1 - Real.exp (-D)) :=
      mul_nonneg (mul_nonneg (by linarith) hF0.le) (by linarith)
    linarith [mul_pos hp0 heD0]
  have harg : 0 < 1 + p * (1 - F) / F := by
    have : 0 ≤ p * (1 - F) / F := div_nonneg (mul_nonneg hp0.le (by linarith)) hF0.le
    linarith
  have harg' : 0 < 1 + p * (1 - F') / F' := by
    have : 0 ≤ p * (1 - F') / F' := div_nonneg (mul_nonneg hp0.le (by linarith)) hF'0.le
    linarith
  constructor
  · intro hpot
    have hexp : 1 + p * (1 - F') / F' = Real.exp (-D) * (1 + p * (1 - F) / F) := by
      have := congrArg Real.exp hpot
      rw [Real.exp_log harg', Real.exp_sub, Real.exp_log harg] at this
      rw [this, Real.exp_neg, div_eq_inv_mul]
    have hmul : F' * (p * Real.exp (-D) + (p - 1) * F * (1 - Real.exp (-D))) = p * F := by
      have h1 : F * F' * (1 + p * (1 - F') / F') =
          F * F' * (Real.exp (-D) * (1 + p * (1 - F) / F)) := by rw [hexp]
      have hL : F * F' * (1 + p * (1 - F') / F') = F * (F' + p * (1 - F')) := by
        field_simp
      have hR : F * F' * (Real.exp (-D) * (1 + p * (1 - F) / F)) =
          F' * Real.exp (-D) * (F + p * (1 - F)) := by
        field_simp
      rw [hL, hR] at h1
      linarith
    exact (eq_div_iff hden.ne').mpr hmul
  · intro hF'eq
    have hexp : 1 + p * (1 - F') / F' = Real.exp (-D) * (1 + p * (1 - F) / F) := by
      rw [hF'eq]
      field_simp
      ring
    rw [hexp, Real.log_mul heD0.ne' harg.ne', Real.log_exp]
    ring


/-- **Lower bound from a cap on the potential.** If `u > 0`, `0 < F(u) ≤ 1` and
`pricingPotential F u ≤ D`, then `u / (u + exp D - 1) ≤ F(u)`. This is fact (b) in the proof
of Lemma 21 of Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763, Appendix I, where it follows from
Lemma 37. There `u = ū_k > 1`, the value is the right limit `F_k(ū_k⁺)` of a CDF and
`D = Δ_k = R(γ̄_k) - R(γ_k) > 0`; here `F(u)` is any real value in `(0, 1]` at any `u > 0`.
The bound is not strict in general: it can hold with equality. -/
theorem le_cdf_of_pricingPotential_le {F : ℝ → ℝ} {u D : ℝ} (hu : 0 < u) (hF0 : 0 < F u)
    (hF1 : F u ≤ 1) (hpot : pricingPotential F u ≤ D) : u / (u + Real.exp D - 1) ≤ F u := by
  have hD := (pricingPotential_nonneg hu.le hF0 hF1).trans hpot
  rw [pricingPotential_eq_log] at hpot
  exact le_cdf_aux hu hF0 hF1 hD hpot

/-- **Upper bound on the complementary value.** If `u > 0`, `0 < F(u) ≤ 1` and
`pricingPotential F u ≤ D`, then `1 - F(u) ≤ (exp D - 1) / (u + exp D - 1)`.
This is the complementary form of fact (b) in the proof of Lemma 21 of Jin, Lu, Qi, Tang and Xiao,
arXiv:1811.00763, Appendix I, which the source uses at `u = ū_k` for the right limit
`F_k(ū_k⁺)` with `D = Δ_k > 0`; here `F(u)` is any real value in `(0, 1]` at any `u > 0`. -/
theorem one_sub_cdf_le_of_pricingPotential_le {F : ℝ → ℝ} {u D : ℝ} (hu : 0 < u)
    (hF0 : 0 < F u) (hF1 : F u ≤ 1) (hpot : pricingPotential F u ≤ D) :
    1 - F u ≤ (Real.exp D - 1) / (u + Real.exp D - 1) := by
  have hD := (pricingPotential_nonneg hu.le hF0 hF1).trans hpot
  rw [pricingPotential_eq_log] at hpot
  exact one_sub_cdf_le_aux hu hF0 hF1 hD hpot

/-- **Value after lowering the potential.** Let `p > 1`, `D ≥ 0`, `0 < F(p) ≤ 1`
and `0 < F'(p) ≤ 1`. Then `pricingPotential F' p = pricingPotential F p - D` if and only if
`F'(p) = p F(p) / (p exp (-D) + (p - 1) F(p) (1 - exp (-D)))`.
This is a pointwise equivalence, not an existence statement about a new distribution. In the
proof of Lemma 21 (arXiv:1811.00763, Appendix I) Jin, Lu, Qi, Tang and Xiao define the diminished
CDF `F̄_k` by lowering the potential of `F_k` by `Δ_k` on `(0, ū_k]`, and Lemma 38 uses this
closed form; here `F'` is any function with the stated value at `p`. -/
theorem pricingPotential_sub_iff {F F' : ℝ → ℝ} {p D : ℝ} (hp : 1 < p) (hF0 : 0 < F p)
    (hF1 : F p ≤ 1) (hF'0 : 0 < F' p) (hF'1 : F' p ≤ 1) (hD : 0 ≤ D) :
    pricingPotential F' p = pricingPotential F p - D ↔
      F' p = p * F p / (p * Real.exp (-D) + (p - 1) * F p * (1 - Real.exp (-D))) := by
  rw [pricingPotential_eq_log, pricingPotential_eq_log]
  exact log_sub_iff_aux hp hF0 hF1 hF'0 hF'1 hD

/-- **Lower bound for the updated value.** Let `1 < p ≤ γ' ≤ γ`, `R γ' = R γ + D` and
`0 < F ≤ 1`. Put `F' = p F / (p exp (-D) + (p - 1) F (1 - exp (-D)))`.
Then `exp (Q γ' - Q γ) F ≤ F'`. This is the inequality of Lemma 38, fact (c) in the proof of
Lemma 21 of Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763, Appendix I. There `F = F_k(p)` and
`F' = F̄_k(p)` are values of CDFs at `p ∈ [v̄_k, ū_k]`, with `1 < v̄_k` and
`ū_k ≤ γ̄_k < γ_k`, `γ' = γ̄_k`; here the inputs are real numbers, `p` may be any price in
`(1, γ']`, and `γ' = γ` (so `D = 0`) is allowed. -/
theorem exp_Q_sub_mul_le_of_diminish {p γ γ' D F F' : ℝ} (hp : 1 < p) (hpγ' : p ≤ γ')
    (hγ'γ : γ' ≤ γ) (hR : R γ' = R γ + D) (hF0 : 0 < F) (hF1 : F ≤ 1)
    (hF' : F' = p * F / (p * Real.exp (-D) + (p - 1) * F * (1 - Real.exp (-D)))) :
    Real.exp (Q γ' - Q γ) * F ≤ F' := by
  have hγ' : 1 < γ' := hp.trans_le hpγ'
  have hγ : 1 < γ := hγ'.trans_le hγ'γ
  have hD : 0 ≤ D := by
    have := strictAntiOn_R.antitoneOn hγ' hγ hγ'γ
    linarith
  have hp0 : 0 < p := by linarith
  have hγ'0 : 0 < γ' := by linarith
  have heD0 : 0 < Real.exp (-D) := Real.exp_pos _
  have heD1 : Real.exp (-D) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hden : 0 < p * Real.exp (-D) + (p - 1) * F * (1 - Real.exp (-D)) := by
    have : 0 ≤ (p - 1) * F * (1 - Real.exp (-D)) :=
      mul_nonneg (mul_nonneg (by linarith) hF0.le) (by linarith)
    linarith [mul_pos hp0 heD0]
  -- Bound the denominator from above using `F ≤ 1` and `p ≤ γ'`.
  have h1 : p * Real.exp (-D) + (p - 1) * F * (1 - Real.exp (-D)) ≤
      p * (1 - (1 - Real.exp (-D)) * (1 / γ')) := by
    have hFstep : (p - 1) * F * (1 - Real.exp (-D)) ≤ (p - 1) * 1 * (1 - Real.exp (-D)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF1 (by linarith)) (by linarith)
    have hinv : 1 / γ' ≤ 1 / p := one_div_le_one_div_of_le hp0 hpγ'
    have hsimp : p * Real.exp (-D) + (p - 1) * 1 * (1 - Real.exp (-D)) =
        p * (1 - (1 - Real.exp (-D)) * (1 / p)) := by
      field_simp
      ring
    have hstep2 : p * (1 - (1 - Real.exp (-D)) * (1 / p)) ≤
        p * (1 - (1 - Real.exp (-D)) * (1 / γ')) := by
      refine mul_le_mul_of_nonneg_left ?_ hp0.le
      nlinarith [mul_le_mul_of_nonneg_left hinv (sub_nonneg.mpr heD1)]
    linarith
  -- Apply Lemma 28.2 (upper bound) to `1 - exp(-(Q γ' - Q γ))`.
  have h28 := one_sub_exp_neg_Q_sub_le hγ' hγ'γ
  have hD_eq : R γ' - R γ = D := by linarith
  rw [hD_eq] at h28
  have h2 : 1 - (1 - Real.exp (-D)) * (1 / γ') ≤ Real.exp (-(Q γ' - Q γ)) := by linarith
  have hden_le : p * Real.exp (-D) + (p - 1) * F * (1 - Real.exp (-D)) ≤
      p * Real.exp (-(Q γ' - Q γ)) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 hp0.le)
  rw [hF', le_div_iff₀ hden]
  have hmul : Real.exp (Q γ' - Q γ) * F *
      (p * Real.exp (-D) + (p - 1) * F * (1 - Real.exp (-D))) ≤
      Real.exp (Q γ' - Q γ) * F * (p * Real.exp (-(Q γ' - Q γ))) :=
    mul_le_mul_of_nonneg_left hden_le (mul_nonneg (Real.exp_pos _).le hF0.le)
  have hcancel : Real.exp (Q γ' - Q γ) * F * (p * Real.exp (-(Q γ' - Q γ))) = p * F := by
    calc Real.exp (Q γ' - Q γ) * F * (p * Real.exp (-(Q γ' - Q γ)))
        = (Real.exp (Q γ' - Q γ) * Real.exp (-(Q γ' - Q γ))) * (p * F) := by ring
      _ = p * F := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  linarith


/-- **The lower bound for a lowered potential.** Let `1 < p ≤ γ' ≤ γ` with `R γ' = R γ + D`,
`0 < F(p) ≤ 1` and `0 < F'(p) ≤ 1`. If `pricingPotential F' p = pricingPotential F p - D`, then
`exp (Q γ' - Q γ) F(p) ≤ F'(p)`. This is Lemma 38 of Jin, Lu, Qi, Tang and Xiao
(arXiv:1811.00763, Appendix I) in pointwise form: there `F'` is the diminished CDF of `F` at
`p ∈ [v̄_k, ū_k]`, while here it is any function with the lowered potential at `p`, and no CDF is
constructed. -/
theorem exp_Q_sub_mul_le_of_pricingPotential {F F' : ℝ → ℝ} {p γ γ' D : ℝ} (hp : 1 < p)
    (hpγ' : p ≤ γ') (hγ'γ : γ' ≤ γ) (hR : R γ' = R γ + D) (hF0 : 0 < F p) (hF1 : F p ≤ 1)
    (hF'0 : 0 < F' p) (hF'1 : F' p ≤ 1)
    (hpot : pricingPotential F' p = pricingPotential F p - D) :
    Real.exp (Q γ' - Q γ) * F p ≤ F' p := by
  have hγ' : 1 < γ' := hp.trans_le hpγ'
  have hγ : 1 < γ := hγ'.trans_le hγ'γ
  have hD : 0 ≤ D := by
    have := strictAntiOn_R.antitoneOn hγ' hγ hγ'γ
    linarith
  exact exp_Q_sub_mul_le_of_diminish hp hpγ' hγ'γ hR hF0 hF1
    ((pricingPotential_sub_iff hp hF0 hF1 hF'0 hF'1 hD).mp hpot)

end MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
