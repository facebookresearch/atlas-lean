/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingBudgetInverse
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # The functions `V` and `Q` of Alaei et al. and the constant `ρ`

Theorem 1.1 of Alaei, Hartline, Niazadeh, Pountourakis and Yuan, "Optimal auctions vs. anonymous
pricing" (author version arXiv:1507.02615v1; *Games Econ. Behav.* 118 (2019) 494–510) concerns
one item and bidders with independent, not necessarily identically distributed, regular values.
It states that the worst-case ratio of the ex ante relaxation to the expected revenue of the
optimal anonymous pricing is `ρ = 1 + V(Q⁻¹(1))`, where for `p > 1`

`V p = p log (p² / (p² - 1))`,   `Q p = ∫_p^∞ -V'(v) / v dv`.

Regularity matters there: by §5 of the source, for independent irregular values the ratio can
approach the number of bidders. This file proves no auction statement: it is the analysis of `V`,
`Q`, the threshold `Q⁻¹(1)` and the number `ρ`. The source describes its numerical evaluation as
`e ≈ 2.718`; no equality with `Real.exp 1` is used or proved. This is distinct from the formula for
`AnonymousPricingConstant.cStar` of Jin, Lu, Qi, Tang and Xiao.

`V` is the canonical `AnonymousPricingConstant.R` (`alaeiV p = R p`, `alaeiV_eq_R`) and its
derivative formula is `AnonymousPricingConstant.RDeriv` (`alaeiDeriv_eq_RDeriv`). `alaeiQ` is the
Lebesgue integral of `alaeiDensity v = -V'(v)/v` over `(p, ∞)`; for `p > 1` it equals
`AnonymousPricingConstant.Q p` (`alaeiQ_eq_Q`).

All functions here are total functions of a real argument, with Lean's conventions
(`log x = log |x|`, `log 0 = 0`, `x / 0 = 0`, and the integral of a non-integrable function is
`0`). They agree with the source's functions only for `p > 1`, and the results below carry that
hypothesis. In particular the source's `Q(1) = ∞` is a limit (`tendsto_alaeiQ_nhdsGT_one`); the
density is not integrable on `(p, ∞)` for `p ≤ 1` (`not_integrableOn_alaeiDensity`), so
`alaeiQ p = 0` there (`alaeiQ_of_le_one`) by convention, not as a capacity.

Results: `V` and `Q` are positive, continuous and strictly decreasing on `(1, ∞)`, `V` maps
`(1, ∞)` onto `(0, ∞)`, `Q p → 0` as `p → ∞`, `Q' = V'/p` on `(1, ∞)`, and `Q` takes the value `1`
at exactly one point `alaeiThreshold ∈ (1, 2)`. The constant is `alaeiRho = 1 + V(alaeiThreshold)`.

The bounds behind the analysis are elementary: with `x = 1/(p² - 1)` and `p > 1`,
`1/p² ≤ log (p²/(p² - 1)) ≤ x`, so `-V' = 2x - log(1 + x) ∈ [x, 2x]` and the density lies between
`1/(v (v² - 1))` and `2/(v (v² - 1))`. For `p > 1`, integrability, bounds, derivative,
monotonicity and limits of `Q` come from the canonical `Q` through `alaeiQ_eq_Q`.
-/

namespace MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

open Real Set MeasureTheory Filter Topology

/-- The function `V` of Alaei et al., `alaeiV p = R p = p log (p² / (p² - 1))`, with the canonical
`R` of `AnonymousPricingConstant`, for every real `p`. For `p > 1` it is the source's `V`; for
`p ≤ 1` the value comes from Lean's conventions (`alaeiV 1 = 0`, `alaeiV (1/2) = -(log 3)/2`).

**Remarks.**

Source (arXiv:1507.02615v1, Theorem 1.1): "`V(p) ≜ p · ln(p²/(p² − 1))`", for `p > 1`.

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, arXiv:1507.02615v1,
Theorem 1.1 (definition of `V`, in the economic price domain). -/
noncomputable def alaeiV (p : ℝ) : ℝ := AnonymousPricingConstant.R p

/-- The formula `alaeiDeriv p = RDeriv p = log (p² / (p² - 1)) - 2 / (p² - 1)` for every real `p`.
For `p > 1` it is the derivative of `alaeiV` at `p` (`hasDerivAt_alaeiV`). It is a formula, not
an everywhere derivative: at `p = 0` it gives `2`, while `V` has no finite derivative there.

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, arXiv:1507.02615v1,
Theorem 1.1, formula for `V`; the displayed derivative is calculated on `p > 1`. -/
noncomputable def alaeiDeriv (p : ℝ) : ℝ := AnonymousPricingConstant.RDeriv p

/-- The density `alaeiDensity v = -alaeiDeriv v / v` integrated in `Q`, for every real `v`. For
`v > 1` it is the source's `-V'(v)/v` and lies between `1/(v (v² - 1))` and `2/(v (v² - 1))`
(`alaeiDensity_ge`, `alaeiDensity_le`).

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, arXiv:1507.02615v1,
Theorem 1.1, integrand `-V'(v)/v` at prices `v > 1`. -/
noncomputable def alaeiDensity (v : ℝ) : ℝ := -alaeiDeriv v / v

/-- `alaeiQ p = ∫_{(p, ∞)} alaeiDensity v dv`, a Bochner integral, for every real `p`. For `p > 1`
the density is integrable on `(p, ∞)` and this is the source's `Q`. For `p ≤ 1` it is not
integrable, and `alaeiQ p = 0` by the convention for non-integrable functions
(`alaeiQ_of_le_one`); the source's `Q(1) = ∞` is the limit `Q p → ∞` as `p → 1⁺`
(`tendsto_alaeiQ_nhdsGT_one`).

**Remarks.**

Source (arXiv:1507.02615v1, Theorem 1.1): "`Q(p) ≜ ∫_p^∞ −V′(v)/v dv`".

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, arXiv:1507.02615v1,
Theorem 1.1 (definition of `Q`) and proof of Lemma 3.7 (the boundary limit). -/
noncomputable def alaeiQ (p : ℝ) : ℝ := ∫ v in Ioi p, alaeiDensity v

/-- `alaeiV` is the canonical `R` of `AnonymousPricingConstant`. -/
theorem alaeiV_eq_R : alaeiV = AnonymousPricingConstant.R := rfl

/-- `alaeiDeriv` is the canonical `RDeriv` of `AnonymousPricingConstant`. -/
theorem alaeiDeriv_eq_RDeriv : alaeiDeriv = AnonymousPricingConstant.RDeriv := rfl

/-- For every real `p`, `alaeiV p = p * log (p ^ 2 / (p ^ 2 - 1))`. -/
theorem alaeiV_apply (p : ℝ) : alaeiV p = p * log (p ^ 2 / (p ^ 2 - 1)) := rfl

/-- For every real `p`, `alaeiDeriv p = log (p ^ 2 / (p ^ 2 - 1)) - 2 / (p ^ 2 - 1)`. -/
theorem alaeiDeriv_apply (p : ℝ) : alaeiDeriv p = log (p ^ 2 / (p ^ 2 - 1)) - 2 / (p ^ 2 - 1) :=
  rfl

section Basic

variable {p : ℝ}

theorem sq_sub_one_pos (hp : 1 < p) : 0 < p ^ 2 - 1 := by nlinarith

theorem one_lt_ratio (hp : 1 < p) : 1 < p ^ 2 / (p ^ 2 - 1) := by
  rw [one_lt_div (sq_sub_one_pos hp)]; linarith

/- For `p > 1`, `log (p² / (p² - 1)) = -log (1 - p⁻²)`, the form of `AnonymousPricingConstant`. -/
private theorem log_ratio_eq (hp : 1 < p) :
    log (p ^ 2 / (p ^ 2 - 1)) = -log (1 - (p ^ 2)⁻¹) := by
  have hp2 : p ^ 2 ≠ 0 := by positivity
  have hd := (sq_sub_one_pos hp).ne'
  have : 1 - (p ^ 2)⁻¹ = (p ^ 2 / (p ^ 2 - 1))⁻¹ := by field_simp
  rw [this, log_inv, neg_neg]

/-- For `p > 1`, `log (p² / (p² - 1)) ≤ 1 / (p² - 1)` (`neg_log_le_inv`). -/
theorem log_ratio_le (hp : 1 < p) : log (p ^ 2 / (p ^ 2 - 1)) ≤ 1 / (p ^ 2 - 1) := by
  rw [log_ratio_eq hp]; exact AnonymousPricingConstant.neg_log_le_inv hp

theorem log_ratio_ge (hp : 1 < p) : 1 / p ^ 2 ≤ log (p ^ 2 / (p ^ 2 - 1)) := by
  have h := one_sub_inv_le_log_of_pos (lt_trans zero_lt_one (one_lt_ratio hp))
  have hd := (sq_sub_one_pos hp).ne'
  have hp0 : p ^ 2 ≠ 0 := by positivity
  have : 1 - (p ^ 2 / (p ^ 2 - 1))⁻¹ = 1 / p ^ 2 := by field_simp; ring
  linarith

theorem log_ratio_pos (hp : 1 < p) : 0 < log (p ^ 2 / (p ^ 2 - 1)) := log_pos (one_lt_ratio hp)

theorem alaeiV_pos (hp : 1 < p) : 0 < alaeiV p := AnonymousPricingConstant.R_pos hp

theorem alaeiV_le (hp : 1 < p) : alaeiV p ≤ p / (p ^ 2 - 1) := by
  have := mul_le_mul_of_nonneg_left (log_ratio_le hp) (show 0 ≤ p by linarith)
  rw [alaeiV_apply, ← mul_one_div p (p ^ 2 - 1)]; exact this

theorem log_ratio_le_alaeiV (hp : 1 < p) : log (p ^ 2 / (p ^ 2 - 1)) ≤ alaeiV p := by
  rw [alaeiV_apply]
  have := log_ratio_pos hp
  nlinarith

/-- For `p > 1`, `alaeiV` has derivative `alaeiDeriv p` at `p` (`hasDerivAt_R'`). -/
theorem hasDerivAt_alaeiV (hp : 1 < p) : HasDerivAt alaeiV (alaeiDeriv p) p :=
  AnonymousPricingConstant.hasDerivAt_R' hp

theorem alaeiDeriv_le (hp : 1 < p) : alaeiDeriv p ≤ -(1 / (p ^ 2 - 1)) := by
  rw [alaeiDeriv_apply]
  have := log_ratio_le hp
  have : 2 / (p ^ 2 - 1) = 2 * (1 / (p ^ 2 - 1)) := by ring
  linarith

theorem alaeiDeriv_neg (hp : 1 < p) : alaeiDeriv p < 0 := by
  have := alaeiDeriv_le hp
  have : 0 < 1 / (p ^ 2 - 1) := by have := sq_sub_one_pos hp; positivity
  linarith

theorem alaeiDeriv_ge (hp : 1 < p) : -(2 / (p ^ 2 - 1)) ≤ alaeiDeriv p := by
  rw [alaeiDeriv_apply]; linarith [log_ratio_pos hp]

theorem alaeiDensity_pos (hp : 1 < p) : 0 < alaeiDensity p :=
  div_pos (neg_pos.2 (alaeiDeriv_neg hp)) (by linarith)

theorem alaeiDensity_le (hp : 1 < p) : alaeiDensity p ≤ 2 / (p * (p ^ 2 - 1)) := by
  unfold alaeiDensity
  rw [div_le_div_iff₀ (by linarith) (mul_pos (by linarith) (sq_sub_one_pos hp))]
  have h := alaeiDeriv_ge hp
  have hd := sq_sub_one_pos hp
  have e : 2 / (p ^ 2 - 1) * (p ^ 2 - 1) = 2 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_right h hd.le]

theorem alaeiDensity_ge (hp : 1 < p) : 1 / (p * (p ^ 2 - 1)) ≤ alaeiDensity p := by
  unfold alaeiDensity
  rw [div_le_div_iff₀ (mul_pos (by linarith) (sq_sub_one_pos hp)) (by linarith)]
  have h := alaeiDeriv_le hp
  have hd := sq_sub_one_pos hp
  have e : 1 / (p ^ 2 - 1) * (p ^ 2 - 1) = 1 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_right h hd.le]

theorem continuousAt_alaeiDeriv (hp : 1 < p) : ContinuousAt alaeiDeriv p := by
  have hd : p ^ 2 - 1 ≠ 0 := (sq_sub_one_pos hp).ne'
  rw [show alaeiDeriv = fun p => log (p ^ 2 / (p ^ 2 - 1)) - 2 / (p ^ 2 - 1) from rfl]
  refine ContinuousAt.sub ?_ ?_
  · exact ((continuousAt_id.pow 2).div ((continuousAt_id.pow 2).sub continuousAt_const)
      (by simpa using hd)).log (by simpa using (div_pos (by positivity) (sq_sub_one_pos hp)).ne')
  · exact continuousAt_const.div ((continuousAt_id.pow 2).sub continuousAt_const)
      (by simpa using hd)

theorem continuousOn_alaeiDensity : ContinuousOn alaeiDensity (Ioi 1) := fun x hx =>
  ((continuousAt_alaeiDeriv hx).neg.div continuousAt_id
    (by simp only [id]; linarith [mem_Ioi.1 hx])).continuousWithinAt

theorem continuousOn_alaeiV : ContinuousOn alaeiV (Ioi 1) := AnonymousPricingConstant.continuousOn_R

/-- `alaeiV` is strictly decreasing on `(1, ∞)` (`strictAntiOn_R`; Lemma 3.4 of the source).

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, arXiv:1507.02615v1,
Lemma 3.4 (decrease of `V` above 1). -/
theorem strictAntiOn_alaeiV : StrictAntiOn alaeiV (Ioi 1) := AnonymousPricingConstant.strictAntiOn_R

end Basic

/-! ### `Q` -/

section Q

variable {p : ℝ}

/-- For `p > 1`, `alaeiQ p` is the canonical `AnonymousPricingConstant.Q p` (`Q_eq_setIntegral`).
Its series formula need not agree with this integral outside that range: `Q 1 = -π²/12` but
`alaeiQ 1 = 0`. At `p = 0` both give zero. -/
theorem alaeiQ_eq_Q (hp : 1 < p) : alaeiQ p = AnonymousPricingConstant.Q p := by
  rw [AnonymousPricingConstant.Q_eq_setIntegral hp]
  rfl

/-- For `p > 1`, the density is integrable on `(p, ∞)`: there it is `-Q'`, and `Q` decreases to
`0` (`hasDerivAt_Q`, `QDeriv_neg`, `tendsto_Q_atTop`). -/
theorem integrableOn_alaeiDensity (hp : 1 < p) : IntegrableOn alaeiDensity (Ioi p) := by
  have h := integrableOn_Ioi_deriv_of_nonpos' (g := AnonymousPricingConstant.Q)
    (g' := AnonymousPricingConstant.QDeriv) (a := p) (l := 0)
    (fun x hx => AnonymousPricingConstant.hasDerivAt_Q (lt_of_lt_of_le hp hx))
    (fun x hx => (AnonymousPricingConstant.QDeriv_neg (lt_trans hp hx)).le)
    AnonymousPricingConstant.tendsto_Q_atTop
  refine h.neg.congr_fun (fun v hv => ?_) measurableSet_Ioi
  rw [Pi.neg_apply, AnonymousPricingConstant.QDeriv_eq_RDeriv_div (lt_trans hp hv), alaeiDensity,
    neg_div]
  rfl

/-- For `p > 1`, `alaeiQ p ≤ log (p² / (p² - 1))` (`Q_lt_neg_log`). -/
theorem alaeiQ_le (hp : 1 < p) : alaeiQ p ≤ log (p ^ 2 / (p ^ 2 - 1)) := by
  rw [alaeiQ_eq_Q hp, log_ratio_eq hp]; exact (AnonymousPricingConstant.Q_lt_neg_log hp).le

/-- For `p > 1`, `log (p² / (p² - 1)) / 2 ≤ alaeiQ p` (`half_neg_log_le_Q`). -/
theorem half_log_le_alaeiQ (hp : 1 < p) : log (p ^ 2 / (p ^ 2 - 1)) / 2 ≤ alaeiQ p := by
  rw [alaeiQ_eq_Q hp, log_ratio_eq hp]; exact AnonymousPricingConstant.half_neg_log_le_Q hp

/-- For `p > 1`, `0 < alaeiQ p` (`Q_pos`). -/
theorem alaeiQ_pos (hp : 1 < p) : 0 < alaeiQ p := by
  rw [alaeiQ_eq_Q hp]; exact AnonymousPricingConstant.Q_pos hp

/-- `alaeiQ p → ∞` as `p → 1⁺`: the source's `Q(1) = ∞` (`tendsto_Q_one`).

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, arXiv:1507.02615v1,
proof of Lemma 3.7, where `Q(1) = ∞` denotes the limit from above. -/
theorem tendsto_alaeiQ_nhdsGT_one : Tendsto alaeiQ (𝓝[>] 1) atTop :=
  AnonymousPricingConstant.tendsto_Q_one.congr'
    (eventually_nhdsWithin_of_forall fun _ hx => (alaeiQ_eq_Q hx).symm)

/-- For `p ≤ 1`, the density is not integrable on `(p, ∞)`: on `(1, 2)` it is at least
`1 / (6 (v - 1))`, and `(v - 1)⁻¹` is not integrable on `(1, 2)`. -/
theorem not_integrableOn_alaeiDensity (hp : p ≤ 1) : ¬ IntegrableOn alaeiDensity (Ioi p) := by
  intro h
  have h12 : IntegrableOn alaeiDensity (Ioo 1 2) :=
    h.mono_set fun x hx => lt_of_le_of_lt hp hx.1
  have hg : IntegrableOn (fun v : ℝ => (v - 1)⁻¹) (Ioo 1 2) := by
    refine (h12.const_mul 6).mono' ?_ ?_
    · have hc : ContinuousOn (fun v : ℝ => (v - 1)⁻¹) (Ioo 1 2) :=
        (continuousOn_id.sub continuousOn_const).inv₀ fun x (hx : x ∈ Ioo (1 : ℝ) 2) =>
          (sub_pos.2 hx.1).ne'
      exact hc.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have hv1 : 1 < v := hv.1
      have hpos : 0 < v - 1 := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos)]
      have hlow := alaeiDensity_ge hv1
      have hden : 0 < v * (v ^ 2 - 1) := mul_pos (by linarith) (sq_sub_one_pos hv1)
      have h6 : v * (v ^ 2 - 1) ≤ 6 * (v - 1) := by
        have : v * (v + 1) ≤ 6 := by nlinarith [hv.2]
        nlinarith
      have : (v - 1)⁻¹ ≤ 6 * (1 / (v * (v ^ 2 - 1))) := by
        rw [mul_one_div, inv_eq_one_div, div_le_div_iff₀ hpos hden]; linarith
      linarith
  have hII : IntervalIntegrable (fun v : ℝ => (v - 1)⁻¹) volume 1 2 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le one_le_two (by simp) (by simp)).2 hg
  rw [intervalIntegrable_sub_inv_iff] at hII
  rcases hII with h1 | h1
  · norm_num at h1
  · exact h1 (by rw [uIcc_of_le one_le_two]; exact ⟨le_rfl, one_le_two⟩)

/-- For `p ≤ 1`, `alaeiQ p = 0`: the density is not integrable on `(p, ∞)`, and the Bochner
integral of a non-integrable function is `0`. This is a convention, not the source's capacity,
which tends to `∞` as `p → 1⁺`. -/
theorem alaeiQ_of_le_one (hp : p ≤ 1) : alaeiQ p = 0 :=
  integral_undef (not_integrableOn_alaeiDensity hp)

/-- **Increments of `Q`.** For `1 < p ≤ p'`, `Q p - Q p' = ∫_p^{p'} -V'(v)/v dv`. -/
theorem alaeiQ_sub {p' : ℝ} (hp : 1 < p) (hpp : p ≤ p') :
    alaeiQ p - alaeiQ p' = ∫ v in p..p', alaeiDensity v := by
  unfold alaeiQ
  rw [← Ioc_union_Ioi_eq_Ioi hpp, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    ((integrableOn_alaeiDensity hp).mono_set (Ioc_subset_Ioi_self))
    ((integrableOn_alaeiDensity hp).mono_set (Ioi_subset_Ioi hpp)),
    intervalIntegral.integral_of_le hpp]
  ring

theorem intervalIntegrable_alaeiDensity {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable alaeiDensity volume a b := by
  refine ContinuousOn.intervalIntegrable (continuousOn_alaeiDensity.mono fun x hx => ?_)
  rcases le_total a b with h | h
  · rw [uIcc_of_le h] at hx; exact lt_of_lt_of_le ha hx.1
  · rw [uIcc_of_ge h] at hx; exact lt_of_lt_of_le hb hx.1

/-- **`Q' = V'/p` for `p > 1`.** For `p > 1`, `alaeiQ` has derivative `-alaeiDensity p` at `p`,
which equals `alaeiDeriv p / p` (`alaeiQ_deriv_eq`). The hypothesis is needed: at `p = 1/2` the
function `alaeiQ` is `0` near `p`, while `alaeiDeriv (1/2) / (1/2) = 2 (8/3 - log 3) ≠ 0`. -/
theorem hasDerivAt_alaeiQ (hp : 1 < p) : HasDerivAt alaeiQ (-alaeiDensity p) p := by
  have h := (AnonymousPricingConstant.hasDerivAt_Q hp).congr_of_eventuallyEq
    (show alaeiQ =ᶠ[𝓝 p] AnonymousPricingConstant.Q by
      filter_upwards [Ioi_mem_nhds hp] with x hx using alaeiQ_eq_Q hx)
  convert h using 1
  rw [AnonymousPricingConstant.QDeriv_eq_RDeriv_div hp, alaeiDensity, neg_div, neg_neg]
  rfl

/-- The algebraic identity `-alaeiDensity p = alaeiDeriv p / p`, for every real `p`; it identifies
the derivative in `hasDerivAt_alaeiQ`, and is not by itself a derivative statement. -/
theorem alaeiQ_deriv_eq : -alaeiDensity p = alaeiDeriv p / p := by
  unfold alaeiDensity; ring

theorem continuousOn_alaeiQ : ContinuousOn alaeiQ (Ioi 1) := fun _ hx =>
  (hasDerivAt_alaeiQ hx).continuousAt.continuousWithinAt

/-- `alaeiQ` is strictly decreasing on `(1, ∞)` (`strictAntiOn_Q`; Lemma 3.4 of the source).

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, arXiv:1507.02615v1,
Lemma 3.4 (decrease of `Q` above 1). -/
theorem strictAntiOn_alaeiQ : StrictAntiOn alaeiQ (Ioi 1) := fun x hx y hy hxy => by
  rw [alaeiQ_eq_Q hx, alaeiQ_eq_Q hy]; exact AnonymousPricingConstant.strictAntiOn_Q hx hy hxy

/-- `alaeiQ p → 0` as `p → ∞` (`tendsto_Q_atTop`). -/
theorem tendsto_alaeiQ : Tendsto alaeiQ atTop (𝓝 0) :=
  AnonymousPricingConstant.tendsto_Q_atTop.congr' (by
    filter_upwards [eventually_gt_atTop 1] with x hx using (alaeiQ_eq_Q hx).symm)

theorem tendsto_alaeiV : Tendsto alaeiV atTop (𝓝 0) := AnonymousPricingConstant.tendsto_R_atTop

end Q

/-! ### The threshold and `ρ` -/

/-- `alaeiQ p = 1` for some `p` with `1 < p < 2`. -/
theorem exists_alaeiQ_eq_one : ∃ p, 1 < p ∧ p < 2 ∧ alaeiQ p = 1 := by
  set p₀ : ℝ := 1 + 1 / 1000
  have hp₀ : 1 < p₀ := by norm_num [p₀]
  -- `Q p₀ ≥ log(p₀²/(p₀² - 1)) / 2 ≥ 1`
  have hQ₀ : 1 ≤ alaeiQ p₀ := by
    refine le_trans ?_ (half_log_le_alaeiQ hp₀)
    rw [le_div_iff₀ two_pos, one_mul, le_log_iff_exp_le (by
      have := one_lt_ratio hp₀; linarith)]
    have h2 : exp 2 < 8 := by
      have := exp_one_lt_d9
      have h : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
      rw [h]; nlinarith [exp_pos 1]
    refine le_trans h2.le ?_
    norm_num [p₀]
  -- `Q 2 ≤ log (4/3) < 1`
  have hQ₂ : alaeiQ 2 ≤ 1 := by
    refine (alaeiQ_le one_lt_two).trans ?_
    rw [log_le_iff_le_exp (by norm_num)]
    have := exp_one_gt_d9
    norm_num at this ⊢
    linarith
  have hcont : ContinuousOn alaeiQ (Icc p₀ 2) :=
    continuousOn_alaeiQ.mono fun x hx => lt_of_lt_of_le hp₀ hx.1
  obtain ⟨c, hc, hQc⟩ := intermediate_value_Icc' (show p₀ ≤ 2 by norm_num [p₀]) hcont
    ⟨hQ₂, hQ₀⟩
  refine ⟨c, lt_of_lt_of_le hp₀ hc.1, lt_of_le_of_ne hc.2 ?_, hQc⟩
  rintro rfl
  have hstrict : alaeiQ 2 < 1 := by
    refine lt_of_le_of_lt (alaeiQ_le one_lt_two) ?_
    rw [log_lt_iff_lt_exp (by norm_num)]
    have := exp_one_gt_d9
    norm_num at this ⊢
    linarith
  linarith

/-- **The threshold `Q⁻¹(1)`**: a point `p` with `1 < p < 2` and `alaeiQ p = 1`, chosen by
`exists_alaeiQ_eq_one`; it is the only solution of `alaeiQ p = 1` with `p > 1`
(`eq_alaeiThreshold`).

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, arXiv:1507.02615v1,
proof of Lemma 3.7, which chooses `p* = Q⁻¹(1)`; the bracket `(1, 2)` is proved here. -/
noncomputable def alaeiThreshold : ℝ := exists_alaeiQ_eq_one.choose

theorem one_lt_alaeiThreshold : 1 < alaeiThreshold := exists_alaeiQ_eq_one.choose_spec.1

theorem alaeiThreshold_lt_two : alaeiThreshold < 2 := exists_alaeiQ_eq_one.choose_spec.2.1

theorem alaeiQ_alaeiThreshold : alaeiQ alaeiThreshold = 1 := exists_alaeiQ_eq_one.choose_spec.2.2

/-- For `p > 1`, `alaeiQ p = 1` implies `p = alaeiThreshold`. -/
theorem eq_alaeiThreshold {p : ℝ} (hp : 1 < p) (hQ : alaeiQ p = 1) : p = alaeiThreshold :=
  strictAntiOn_alaeiQ.injOn hp one_lt_alaeiThreshold (hQ.trans alaeiQ_alaeiThreshold.symm)

/-- For `p > 1`, `alaeiQ p ≤ 1` if and only if `alaeiThreshold ≤ p`. The hypothesis is needed: at
`p = 1/2`, `alaeiQ p = 0 ≤ 1` while `alaeiThreshold > 1 > p`. -/
theorem alaeiQ_le_one_iff {p : ℝ} (hp : 1 < p) : alaeiQ p ≤ 1 ↔ alaeiThreshold ≤ p := by
  rw [← alaeiQ_alaeiThreshold]
  exact strictAntiOn_alaeiQ.le_iff_ge hp one_lt_alaeiThreshold

/-- **The constant `ρ = 1 + V(Q⁻¹(1))`** of Theorem 1.1 of the source (arXiv:1507.02615v1):
`alaeiRho = 1 + alaeiV alaeiThreshold`. This is a definition by formula, not an identity with
`Real.exp 1` or with the separate optimal-auction constant `AnonymousPricingConstant.cStar`.

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, arXiv:1507.02615v1, Theorem 1.1.
The authors describe their numerical evaluation as `e`; the definition uses no rounding. -/
noncomputable def alaeiRho : ℝ := 1 + alaeiV alaeiThreshold

/-! ### `V` is onto `(0, ∞)` -/

/-- For every `S > 0` there is `p > 1` with `alaeiV p = S` (`exists_R_eq`). -/
theorem exists_alaeiV_eq {S : ℝ} (hS : 0 < S) : ∃ p, 1 < p ∧ alaeiV p = S :=
  let ⟨p, hp, h⟩ := AnonymousPricingConstant.exists_R_eq hS
  ⟨p, hp, h⟩

end MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation
