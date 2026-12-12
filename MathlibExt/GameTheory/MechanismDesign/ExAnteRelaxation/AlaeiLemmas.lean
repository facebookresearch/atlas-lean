/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiFunctions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Lemmas 3.4–3.6 of Alaei et al.

In arXiv:1507.02615v1, Lemma 3.4 concerns monotonicity for `p > 1`. Lemmas 3.5 and 3.6
compare prices `p' > p > 1`: the sign in Lemma 3.5 is strict, while both signs displayed in
Lemma 3.6 (11) are weak. Here the comparisons also allow `p' = p`, when both sides of Lemma 3.5
and all three expressions in (11) are zero.
`V` is the canonical `AnonymousPricingConstant.R`, its derivative formula is `RDeriv`, and `Q` is
`alaeiQ`; in lemma names `alaeiV` refers to `R`. These are total functions of a real argument (the
logarithm of a nonzero real `x` is `log |x|`, `log 0 = 0`, `x / 0 = 0`), so each result states its
price hypotheses. For `1 < p ≤ p'`:

* `alaeiV_sub_alaeiQ_antitoneOn`, `alaeiV_sub_alaeiQ_nonneg`: `V - Q` decreases on `(1, ∞)` and
  is nonnegative (its limit at `∞` is `0`).
* `alaeiV_sub_le_log` (Lemma 3.5): `V p - V p' ≤ log (p/(p-1)) - log (p'/(p'-1))`. Proof: the
  derivative of `V - log (x/(x-1))` is `log (x²/(x²-1)) - 1/(x(x+1)) ≥ 1/x² - 1/(x² + x) > 0`; no
  second derivative is needed.
* `alaeiW_nonneg` (Lemma 3.6): with
  `W p x = V p - Q p - V x + Q x - (p-1)/p · (exp (V p - V x) - 1)`, `W p p' ≥ 0`, because
  `∂ₓ W = -V'(x) · ((x-1)/x - (p-1)/p · exp (V p - V x)) ≥ 0` by Lemma 3.5; and the limit
  inequality `alaeiW_top_nonneg` for the number obtained as `p' → ∞`.
* The per-agent inequalities used in the upper bound, `step_finite` and `step_top`: if
  `V p - V p' = log (1 + r)` (resp. `V p = log (1 + r)`) with `r ≥ 0`, then
  `r - log (1 + r) ≤ r/p - (Q p - Q p')` (resp. `≤ r/p - Q p`).
-/

namespace MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

open Real Set Filter Topology
open AnonymousPricingConstant (R RDeriv hasDerivAt_R' tendsto_R_atTop)

/-! ### `V - Q` -/

/-- For `x > 1`, `R - alaeiQ` has derivative `RDeriv x * (1 - 1 / x)` at `x`. -/
theorem hasDerivAt_alaeiV_sub_alaeiQ {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun y => R y - alaeiQ y) (RDeriv x * (1 - 1 / x)) x := by
  have := (hasDerivAt_R' hx).sub (hasDerivAt_alaeiQ hx)
  convert this using 1
  rw [alaeiQ_deriv_eq]
  have : x ≠ 0 := by linarith
  field_simp

/-- `R - alaeiQ` is antitone on `(1, ∞)` (Lemma 3.4 of the source, for `V - Q`). -/
theorem alaeiV_sub_alaeiQ_antitoneOn : AntitoneOn (fun y => R y - alaeiQ y) (Ioi 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 1)
    (fun x hx => (hasDerivAt_alaeiV_sub_alaeiQ hx).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]
    exact fun x hx => (hasDerivAt_alaeiV_sub_alaeiQ hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_alaeiV_sub_alaeiQ hx).deriv]
    have h1 : 0 ≤ 1 - 1 / x := by
      rw [sub_nonneg, div_le_one (by linarith [mem_Ioi.1 hx])]; exact (mem_Ioi.1 hx).le
    exact mul_nonpos_of_nonpos_of_nonneg (alaeiDeriv_neg hx).le h1

/-- For `p > 1`, `0 ≤ R p - alaeiQ p`. -/
theorem alaeiV_sub_alaeiQ_nonneg {p : ℝ} (hp : 1 < p) : 0 ≤ R p - alaeiQ p := by
  have hlim : Tendsto (fun y => R y - alaeiQ y) atTop (𝓝 0) := by
    simpa using tendsto_R_atTop.sub tendsto_alaeiQ
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop p] with x hx
  exact alaeiV_sub_alaeiQ_antitoneOn hp (lt_of_lt_of_le hp hx) hx

/-- `1 ≤ R alaeiThreshold`; hence `ρ ≥ 2` (`two_le_alaeiRho`). -/
theorem one_le_alaeiV_alaeiThreshold : 1 ≤ R alaeiThreshold := by
  have := alaeiV_sub_alaeiQ_nonneg one_lt_alaeiThreshold
  rw [alaeiQ_alaeiThreshold] at this; linarith

/-- `2 ≤ alaeiRho`. -/
theorem two_le_alaeiRho : 2 ≤ alaeiRho := by
  unfold alaeiRho; linarith [one_le_alaeiV_alaeiThreshold]

/-! ### Lemma 3.5 -/

private noncomputable def alaeiG (x : ℝ) : ℝ := R x - log (x / (x - 1))

private theorem hasDerivAt_alaeiG {x : ℝ} (hx : 1 < x) :
    HasDerivAt alaeiG (log (x ^ 2 / (x ^ 2 - 1)) - 1 / (x * (x + 1))) x := by
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x - 1 ≠ 0 := by linarith
  have hq : HasDerivAt (fun y : ℝ => y / (y - 1)) ((1 * (x - 1) - x * 1) / (x - 1) ^ 2) x :=
    (hasDerivAt_id' x).div ((hasDerivAt_id' x).sub_const 1) hx1
  have hlog := hq.log (div_pos (by linarith) (by linarith)).ne'
  have := (hasDerivAt_R' hx).sub hlog
  unfold alaeiG
  convert this using 1
  rw [RDeriv]
  have hx2 : x + 1 ≠ 0 := by linarith
  have hsq : x ^ 2 - 1 ≠ 0 := (sq_sub_one_pos hx).ne'
  field_simp
  ring

private theorem alaeiG_monotoneOn : MonotoneOn alaeiG (Ioi 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 1)
    (fun x hx => (hasDerivAt_alaeiG hx).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]
    exact fun x hx => (hasDerivAt_alaeiG hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx1 : 1 < x := hx
    rw [(hasDerivAt_alaeiG hx1).deriv]
    have h := log_ratio_ge hx1
    have : 1 / (x * (x + 1)) ≤ 1 / x ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith

/-- **Lemma 3.5, weak form.** For `1 < p ≤ p'`,
`R p - R p' ≤ log (p/(p-1)) - log (p'/(p'-1))`.

**Remarks.**

Source (arXiv:1507.02615v1, Lemma 3.5): "for any `p′ > p > 1` the following inequality holds:
`V(p) − V(p′) < ln(p/(p−1)) − ln(p′/(p′−1))`". This version also allows `p = p'`, where both
sides are `0`, and so states the weak inequality.

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, arXiv:1507.02615v1,
Lemma 3.5 (source: strict price order and strict conclusion; here equality is also allowed). -/
theorem alaeiV_sub_le_log {p p' : ℝ} (hp : 1 < p) (hpp : p ≤ p') :
    R p - R p' ≤ log (p / (p - 1)) - log (p' / (p' - 1)) := by
  have := alaeiG_monotoneOn hp (lt_of_lt_of_le hp hpp) hpp
  unfold alaeiG at this; linarith

/-- **Lemma 3.5, exponential weak form.** For `1 < p ≤ p'`,
`(p - 1) / p * exp (R p - R p') ≤ (p' - 1) / p'`. The order of the prices matters: at
`(p, p') = (3, 2)` the left side is `2187/4096` and the right side is `1/2`.

**Remarks.** The source's Lemma 3.5 assumes `p′ > p > 1` and states the strict inequality
`V(p) − V(p′) < ln(p/(p−1)) − ln(p′/(p′−1))`; its exponential form is then also strict. The proof
of Lemma 3.6 uses it as `e^{V(p)−V(p′)} < e^{ln(p/(p−1)) − ln(p′/(p′−1))}`. This version allows
`p = p'`, where both sides are equal, and states the weak inequality.

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, arXiv:1507.02615v1,
Lemma 3.5 (strict, for `p′ > p > 1`) and its use in the proof of Lemma 3.6. -/
theorem mul_exp_alaeiV_sub_le {p p' : ℝ} (hp : 1 < p) (hpp : p ≤ p') :
    (p - 1) / p * exp (R p - R p') ≤ (p' - 1) / p' := by
  have hp' : 1 < p' := lt_of_lt_of_le hp hpp
  have h := alaeiV_sub_le_log hp hpp
  have hpos : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  have hpos' : 0 < p' / (p' - 1) := div_pos (by linarith) (by linarith)
  have hexp : exp (R p - R p') ≤ (p / (p - 1)) / (p' / (p' - 1)) := by
    rw [← exp_log (div_pos hpos hpos'), log_div hpos.ne' hpos'.ne']
    exact exp_le_exp.2 h
  have hc : 0 ≤ (p - 1) / p := div_nonneg (by linarith) (by linarith)
  calc (p - 1) / p * exp (R p - R p') ≤ (p - 1) / p * ((p / (p - 1)) / (p' / (p' - 1))) :=
        mul_le_mul_of_nonneg_left hexp hc
    _ = (p' - 1) / p' := by
        have : p - 1 ≠ 0 := by linarith
        have : p' - 1 ≠ 0 := by linarith
        have : p ≠ 0 := by linarith
        have : p' ≠ 0 := by linarith
        field_simp

/-! ### Lemma 3.6 -/

/-- **The function `W` of Lemma 3.6.** For all real `p, x`,
`alaeiW p x = R p - alaeiQ p - R x + alaeiQ x - (p - 1)/p · (exp (R p - R x) - 1)`, with the
canonical `R` (the source's `V`), the capacity `alaeiQ` and these conventions: the logarithm in `R`
of a nonzero real `y` is `log |y|`, `log 0 = 0`, and `x / 0 = 0`, so at `p = 0` the coefficient
`(p - 1)/p` is `0`. Lemma 3.6 of the source assumes `p′ > p > 1`, and its proof uses the
diagonal value `W(p, p) = 0` as the starting point. `alaeiW` vanishes on the diagonal `x = p`
(by the formula), and `alaeiW_nonneg` shows `alaeiW p x ≥ 0` for `x ≥ p > 1`. For an arbitrary
real pair the formula need not be nonnegative.

**Remarks.** The proof of Lemma 3.6 defines
`W(p,p′) ≜ V(p) − Q(p) − V(p′) + Q(p′) + q − pq`,
with `q = (exp(V(p) − V(p′)) − 1)/p` and `p′ > p > 1`. Here `x` plays the role of `p′`.

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, arXiv:1507.02615v1,
proof of Lemma 3.6 (definition of `W` and its diagonal value). -/
noncomputable def alaeiW (p x : ℝ) : ℝ :=
  R p - alaeiQ p - R x + alaeiQ x - (p - 1) / p * (exp (R p - R x) - 1)

/-- **The derivative of `W` in its second price.** For `x > 1` and every real `p`, `alaeiW p` has
derivative `-RDeriv x * ((x - 1)/x - (p - 1)/p * exp (R p - R x))` at `x`. Division by zero is
zero; in particular the exponential term has coefficient zero at `p = 0`, where the derivative is
`-RDeriv x * (x - 1)/x` (at `x = 2`, `-RDeriv 2 / 2`).

**Remarks.** The proof of Lemma 3.6 computes this derivative for `p′ > p > 1` (there `x = p′`)
and uses it to show that `W(p, ·)` increases. Here the first price `p` is any real number; only
`x > 1` is needed, where `R` and `alaeiQ` are differentiable.

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, arXiv:1507.02615v1,
proof of Lemma 3.6 (the derivative `∂W/∂p′`, for `p′ > p > 1`). -/
theorem hasDerivAt_alaeiW {p x : ℝ} (hx : 1 < x) :
    HasDerivAt (alaeiW p) (-RDeriv x * ((x - 1) / x - (p - 1) / p *
      exp (R p - R x))) x := by
  have hV := hasDerivAt_R' hx
  have hQ := hasDerivAt_alaeiQ hx
  have hE := ((hV.const_sub (R p)).exp.sub_const 1).const_mul ((p - 1) / p)
  have := (((hV.const_sub (R p - alaeiQ p)).add hQ)).sub hE
  unfold alaeiW
  convert this using 1
  rw [alaeiQ_deriv_eq]
  have : x ≠ 0 := by linarith
  field_simp
  ring

/-- **Lemma 3.6, first inequality, weak form.** For `1 < p ≤ p'`, `0 ≤ alaeiW p p'`, that is, with
`q = (exp (R p - R p') - 1)/p`, `q - (alaeiQ p - alaeiQ p') ≥ p q - (R p - R p')`.

**Remarks.**

Source (arXiv:1507.02615v1, Lemma 3.6): "For any `p′ > p > 1` and
`q = (e^{V(p)−V(p′)} − 1)/p` the following inequalities hold:
`q − (Q(p) − Q(p′)) ≥ pq − (V(p) − V(p′)) ≥ 0` (11)". This theorem is the first inequality of
(11), as `W(p, p′) ≥ 0`, with the weak order `p ≤ p'` (at `p = p'` both sides are `0`). The second
inequality, `pq − (V(p) − V(p′)) = pq − ln(1 + pq) ≥ 0`, is not part of this statement.
`step_finite` uses the first inequality, with `r = pq`.

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, arXiv:1507.02615v1,
Lemma 3.6, first inequality of (11). -/
theorem alaeiW_nonneg {p p' : ℝ} (hp : 1 < p) (hpp : p ≤ p') : 0 ≤ alaeiW p p' := by
  have hmono : MonotoneOn (alaeiW p) (Ici p) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici p)
      (fun x hx => (hasDerivAt_alaeiW (lt_of_lt_of_le hp hx)).continuousAt.continuousWithinAt)
      ?_ ?_
    · rw [interior_Ici]
      exact fun x hx =>
        (hasDerivAt_alaeiW (lt_trans hp hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx1 : 1 < x := lt_trans hp hx
      rw [(hasDerivAt_alaeiW hx1).deriv]
      exact mul_nonneg (neg_nonneg.2 (alaeiDeriv_neg hx1).le)
        (sub_nonneg.2 (mul_exp_alaeiV_sub_le hp hx.le))
  have h0 : alaeiW p p = 0 := by simp [alaeiW]
  rw [← h0]
  exact hmono (mem_Ici.2 le_rfl) hpp hpp

/-- **Lemma 3.6 at `p' = ∞`.** For `p > 1`,
`0 ≤ R p - alaeiQ p - (p - 1)/p * (exp (R p) - 1)`. This is a statement about one number; that it
is the limit of `alaeiW p x` as `x → ∞` is a step of the proof, not part of the conclusion. The
hypothesis is needed: at `p = 1/2` the expression is `R + exp R - 1 < 0`, since
`R (1/2) = -(log 3)/2` (with the logarithm of `-1/3` taken as `log (1/3)`) and
`alaeiQ (1/2) = 0`.

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, arXiv:1507.02615v1,
Lemma 3.6 and the initial infinite-price convention in the proof of Lemma 3.7. -/
theorem alaeiW_top_nonneg {p : ℝ} (hp : 1 < p) :
    0 ≤ R p - alaeiQ p - (p - 1) / p * (exp (R p) - 1) := by
  have hlim : Tendsto (alaeiW p) atTop
      (𝓝 (R p - alaeiQ p - 0 + 0 - (p - 1) / p * (exp (R p - 0) - 1))) := by
    unfold alaeiW
    refine (((tendsto_const_nhds.sub tendsto_R_atTop).add tendsto_alaeiQ).sub ?_)
    exact tendsto_const_nhds.mul (((continuous_exp.tendsto _).comp
      (tendsto_const_nhds.sub tendsto_R_atTop)).sub_const 1)
  have := ge_of_tendsto hlim (by
    filter_upwards [eventually_ge_atTop p] with x hx using alaeiW_nonneg hp hx)
  simpa using this

/-! ### The per-agent inequalities -/

/-- **One agent between two levels.** If `1 < p ≤ p'`, `r ≥ 0` and `R p - R p' = log (1 + r)`,
then `r - log (1 + r) ≤ r / p - (alaeiQ p - alaeiQ p')`.

**Remarks.** This is the first inequality of Lemma 3.6 (11), `q − (Q(p) − Q(p′)) ≥
pq − (V(p) − V(p′))`, with `r = pq`, so that `V(p) − V(p′) = ln(1 + r)`. The source assumes
`p′ > p > 1`; here `p' = p` is allowed (then `r = 0` and both sides are `0`).

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, arXiv:1507.02615v1,
Lemma 3.6, first inequality of (11) (for `p′ > p > 1`), rewritten with `r = pq`. -/
theorem step_finite {p p' r : ℝ} (hp : 1 < p) (hpp : p ≤ p') (hr : 0 ≤ r)
    (hV : R p - R p' = log (1 + r)) :
    r - log (1 + r) ≤ r / p - (alaeiQ p - alaeiQ p') := by
  have hW := alaeiW_nonneg hp hpp
  unfold alaeiW at hW
  rw [hV, exp_log (by linarith)] at hW
  have : (p - 1) / p * (1 + r - 1) = r - r / p := by
    have : p ≠ 0 := by linarith
    field_simp; ring
  linarith

/-- **The first agent.** If `1 < p`, `r ≥ 0` and `R p = log (1 + r)`, then
`r - log (1 + r) ≤ r / p - alaeiQ p`.

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, arXiv:1507.02615v1,
Lemma 3.6, with the initial infinite-price convention in the proof of Lemma 3.7. -/
theorem step_top {p r : ℝ} (hp : 1 < p) (hr : 0 ≤ r) (hV : R p = log (1 + r)) :
    r - log (1 + r) ≤ r / p - alaeiQ p := by
  have hW := alaeiW_top_nonneg hp
  rw [hV, exp_log (by linarith)] at hW
  have : (p - 1) / p * (1 + r - 1) = r - r / p := by
    have : p ≠ 0 := by linarith
    field_simp; ring
  linarith

end MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation
