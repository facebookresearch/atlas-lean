/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Deriv
public import MathlibExt.Probability.BranchingProcess.InhomogeneousTransitionMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# A growth law with power-law decaying per-capita rate

We work on the physical half-line `t ≥ 0`. For differentiation at its left endpoint we
use the same formula on the open interval `t > -1`. The stochastic law uses the existing
Kendall transition probabilities, with `y` independent founders. Its mean characterizes
locally integrable net rates up to almost-everywhere equality, and continuous net rates
pointwise, including at the initial time.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory
open MathlibExt.Probability.InhomogeneousLinearBirthDeath

namespace Biology.GompertzKorf

/-- For real `a,b,t`, the relative growth rate is `a(1+t)^(-(b+1))`. The growth model
uses positive `a,b` and nonnegative time; the formula uses real powers throughout.
Sources: Di Crescenzo and Spina, arXiv:1610.09297, §2, (11). -/
noncomputable def rate (a b t : ℝ) : ℝ := a * (1 + t) ^ (-(b + 1))

/-- For real `a,b,t`, the curve's exponent is `(a/b)(1-(1+t)^(-b))`; when `b ≠ 0` and
`t ≥ 0`, it equals the integral of the relative growth rate from zero to `t`.
Sources: Di Crescenzo and Spina, arXiv:1610.09297, §2, (11)–(13), and (37). -/
noncomputable def exponent (a b t : ℝ) : ℝ := a / b * (1 - (1 + t) ^ (-b))

/-- For real `a,b,y,t`, the size is `y exp((a/b)(1-(1+t)^(-b)))`. The growth model
has positive shape parameters `a,b`, positive initial size `y` and nonnegative time.
Sources: Di Crescenzo and Spina, arXiv:1610.09297, §2, (13). -/
noncomputable def growth (a b y t : ℝ) : ℝ := y * exp (exponent a b t)

variable {a b y t : ℝ}

private lemma hasDerivAt_exponent (hb : b ≠ 0) (ht : -1 < t) :
    HasDerivAt (exponent a b) (rate a b t) t := by
  have h := ((hasDerivAt_id' t).const_add 1).rpow_const (p := -b)
    (Or.inl (by dsimp; linarith))
  refine ((h.const_sub 1).const_mul (a / b)).congr_deriv ?_
  simp only [rate, show - b - 1 = -(b + 1) by ring]
  field_simp

private lemma hasDerivAt_rate (a b : ℝ) (ht : -1 < t) :
    HasDerivAt (rate a b) (-a * (b + 1) * (1 + t) ^ (-(b + 2))) t := by
  have h := ((hasDerivAt_id' t).const_add 1).rpow_const (p := -(b + 1))
    (Or.inl (by dsimp; linarith))
  refine (h.const_mul a).congr_deriv ?_
  rw [show - (b + 1) - 1 = -(b + 2) by ring]
  ring

/-- For all real `a,b,y`, the curve starts at `y`.
Sources: Di Crescenzo and Spina, arXiv:1610.09297, Remark 1. -/
@[simp] theorem growth_zero (a b y : ℝ) : growth a b y 0 = y := by simp [growth, exponent]

/-- For `b ≠ 0` and `t > -1`, with arbitrary real `a,y`, the growth curve satisfies
`N'(t) = a(1+t)^(-(b+1)) N(t)`.
Sources: Di Crescenzo and Spina, arXiv:1610.09297, §2, (12)–(13). -/
theorem hasDerivAt_growth (hb : b ≠ 0) (ht : -1 < t) :
    HasDerivAt (growth a b y) (rate a b t * growth a b y t) t := by
  refine (((hasDerivAt_exponent (a := a) hb ht).exp).const_mul y).congr_deriv ?_
  unfold growth
  ring

/-- For `b ≠ 0` and real `a,y`, the initial slope is `a y`.
Sources: Di Crescenzo and Spina, arXiv:1610.09297, Remark 1. -/
theorem deriv_growth_zero (hb : b ≠ 0) : deriv (growth a b y) 0 = a * y := by
  simpa [rate] using (hasDerivAt_growth (a := a) (y := y) hb (by norm_num : (-1 : ℝ) < 0)).deriv

/-- For `b > 0` and arbitrary real `a,y`, the limit at positive infinity is `y exp(a/b)`.
Sources: Di Crescenzo and Spina, arXiv:1610.09297, §2, (14). -/
theorem tendsto_growth (a y : ℝ) (hb : 0 < b) :
    Tendsto (growth a b y) atTop (𝓝 (y * exp (a / b))) := by
  have hp : Tendsto (fun t : ℝ ↦ (1 + t) ^ (-b)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hb).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
  change Tendsto (fun t : ℝ ↦ y * exp (a / b * (1 - (1 + t) ^ (-b)))) _ _
  simpa only [sub_zero, mul_one] using (((tendsto_const_nhds (x := (1 : ℝ))).sub hp).const_mul
    (a / b) |>.rexp |>.const_mul y)

/-- For any real `a,b,t` and `y > 0`, the logarithmic gap to `C = y exp(a/b)` is precisely
`log(C/N(t)) = (a/b)(1+t)^(-b)`, exhibiting the power law for positive `a,b` and `t ≥ 0`.
Sources: Di Crescenzo and Spina, arXiv:1610.09297, Remark 1, as derived from (13)–(14). -/
theorem log_capacity_div_growth (hy : 0 < y) (a b t : ℝ) :
    log (y * exp (a / b) / growth a b y t) = a / b * (1 + t) ^ (-b) := by
  rw [growth, mul_div_mul_left _ _ hy.ne', ← Real.exp_sub, Real.log_exp]
  unfold exponent
  ring

private lemma second (hb : b ≠ 0) (ht : -1 < t) :
    HasDerivAt (deriv (growth a b y))
      (a * (1 + t) ^ (-(b + 2)) * growth a b y t * (a * (1 + t) ^ (-b) - b - 1)) t := by
  have hx : 0 < 1 + t := by linarith
  have hp : (1 + t) ^ (-(b + 1)) * (1 + t) ^ (-(b + 1)) =
      (1 + t) ^ (-(b + 2)) * (1 + t) ^ (-b) := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    congr 1
    ring
  have h := (hasDerivAt_rate a b ht).mul (hasDerivAt_growth (a := a) (y := y) hb ht)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · dsimp only [rate]
    linear_combination (a ^ 2 * growth a b y t) * hp
  · filter_upwards [Ioi_mem_nhds ht] with u hu using (hasDerivAt_growth hb hu).deriv

/-- For `b ≠ 0` and `t > -1`, with arbitrary real `a,y`, the second derivative is
`a(1+t)^(-(b+2)) N(t) (a(1+t)^(-b)-b-1)`.
Sources: Di Crescenzo and Spina, arXiv:1610.09297, §2.2, before (20). -/
theorem deriv_deriv_growth (hb : b ≠ 0) (ht : -1 < t) :
    deriv (deriv (growth a b y)) t =
      a * (1 + t) ^ (-(b + 2)) * growth a b y t * (a * (1 + t) ^ (-b) - b - 1) :=
  (second hb ht).deriv

/-- For `0 ≤ a ≤ b+1`, `b > 0` and `y ≥ 0`, the curve is concave on `[0,∞)`.
Sources: Di Crescenzo and Spina, arXiv:1610.09297, §2.2 and Table 2. -/
theorem concaveOn_growth (ha : 0 ≤ a) (hb : 0 < b) (hy : 0 ≤ y) (hab : a ≤ b + 1) :
    ConcaveOn ℝ (Ici 0) (growth a b y) := by
  apply concaveOn_of_deriv2_nonpos' (convex_Ici _)
  · intro x hx
    exact (hasDerivAt_growth hb.ne' (by linarith [mem_Ici.mp hx])).differentiableAt
      |>.differentiableWithinAt
  · intro x hx
    exact (second hb.ne' (by linarith [mem_Ici.mp hx])).differentiableAt.differentiableWithinAt
  · intro x hx
    change deriv (deriv _) x ≤ 0
    have hx0 := mem_Ici.mp hx
    rw [deriv_deriv_growth hb.ne' (by linarith)]
    have hpow := Real.rpow_le_one_of_one_le_of_nonpos (by linarith : 1 ≤ 1 + x)
      (neg_nonpos.mpr hb.le)
    have hg : 0 ≤ growth a b y x := mul_nonneg hy (exp_pos _).le
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (by linarith [mul_le_mul_of_nonneg_left hpow ha])

/-- The candidate inflection time for real parameters `a,b` is `(a/(b+1))^(1/b)-1`.
For `b > 0` and `a > b+1` it is positive. For initial size `y > 0`, it is then an inflection
point of the growth curve.
Sources: Di Crescenzo and Spina, arXiv:1610.09297, §2.2, (20). -/
noncomputable def inflectionTime (a b : ℝ) : ℝ := (a / (b + 1)) ^ (1 / b) - 1

private lemma inflection_base (ha : 0 < a) (hb : 0 < b) :
    (1 + inflectionTime a b) ^ (-b) = (b + 1) / a := by
  have hx := div_pos ha (show 0 < b + 1 by linarith)
  rw [inflectionTime, show 1 + ((a / (b + 1)) ^ (1 / b) - 1) = (a / (b + 1)) ^ (1 / b) by ring,
    ← Real.rpow_mul hx.le, show (1 / b) * (-b) = -1 by field_simp, Real.rpow_neg_one, inv_div]

/-- For `a > b+1`, `b > 0`, `y > 0` the inflection time `T` is positive; the curvature
is positive for `0 ≤ t < T`, zero at `T`, and negative for `t > T`.
Sources: Di Crescenzo and Spina, arXiv:1610.09297, §2.2, (20) and Table 2. -/
theorem curvature_at_inflection (hb : 0 < b) (hab : b + 1 < a) (hy : 0 < y) :
    0 < inflectionTime a b ∧
    (∀ t, 0 ≤ t → t < inflectionTime a b → 0 < deriv (deriv (growth a b y)) t) ∧
    deriv (deriv (growth a b y)) (inflectionTime a b) = 0 ∧
    (∀ t, inflectionTime a b < t → deriv (deriv (growth a b y)) t < 0) := by
  have ha : 0 < a := by linarith
  have ht : 0 < inflectionTime a b := sub_pos.mpr (Real.one_lt_rpow
    ((one_lt_div (by linarith)).mpr hab) (one_div_pos.mpr hb))
  have hroot : a * (1 + inflectionTime a b) ^ (-b) = b + 1 := by
    rw [inflection_base ha hb]
    field_simp
  have hpos {x : ℝ} (hx : 0 ≤ x) : 0 < a * (1 + x) ^ (-(b + 2)) * growth a b y x := by
    unfold growth
    positivity
  refine ⟨ht, ?_, ?_, ?_⟩
  · intro x hx hxt
    rw [deriv_deriv_growth hb.ne' (by linarith)]
    have hp := Real.rpow_lt_rpow_of_neg (by linarith : 0 < 1 + x)
      (by linarith : 1 + x < 1 + inflectionTime a b) (neg_lt_zero.mpr hb)
    exact mul_pos (hpos hx) (by linarith [mul_lt_mul_of_pos_left hp ha])
  · rw [deriv_deriv_growth hb.ne' (by linarith), hroot]
    ring
  · intro x hx
    rw [deriv_deriv_growth hb.ne' (by linarith)]
    have hp := Real.rpow_lt_rpow_of_neg (by linarith : 0 < 1 + inflectionTime a b)
      (by linarith : 1 + inflectionTime a b < 1 + x) (neg_lt_zero.mpr hb)
    exact mul_neg_of_pos_of_neg (hpos (by linarith)) (by linarith [mul_lt_mul_of_pos_left hp ha])

/-- For `a,b > 0` and real `y`, the size at the candidate inflection time equals
`y exp(a/b) exp(-1-1/b)`; it is the physical inflection size when `a > b+1` and `y > 0`.
Sources: Di Crescenzo and Spina, arXiv:1610.09297, §2.2, Table 2. -/
theorem growth_inflectionTime (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    growth a b y (inflectionTime a b) = y * exp (a / b) * exp (-1 - 1 / b) := by
  rw [growth, exponent, inflection_base ha hb, mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

private lemma continuousOn_rate (a b : ℝ) : ContinuousOn (rate a b) (Ici 0) :=
  fun x hx ↦ (hasDerivAt_rate a b (by linarith [mem_Ici.mp hx])).continuousAt.continuousWithinAt

private lemma integral_rate (hb : b ≠ 0) (ht : 0 ≤ t) :
    (∫ x in 0..t, rate a b x) = exponent a b t := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (hx : x ∈ uIcc 0 t) ↦ hasDerivAt_exponent (a := a) hb
      (by rw [uIcc_of_le ht] at hx; linarith [hx.1]))
    (((continuousOn_rate a b).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)
  simpa [exponent] using h

/-- For `b ≠ 0`, natural `y > 0`, a nonnegative birth rate `λ` on `[0,∞)` and real birth
and death rates `λ,μ` integrable on every finite `[0,t]`, the mean from `y` founders agrees
with the growth curve at every `t ≥ 0` iff `λ-μ = a(1+t)^(-(b+1))` almost everywhere there.
Nonnegative death rates give the probabilistic interpretation; measure-zero changes do not
affect either side. The conclusion here is almost everywhere rather than pointwise.
Sources: Di Crescenzo and Spina, arXiv:1610.09297, Proposition 2 and its integral equation (37). -/
theorem mean_eq_growth_iff_ae {birth death : ℝ → ℝ} (hb : b ≠ 0) {y : ℕ} (hy : y ≠ 0)
    (hbirth : ∀ t, 0 ≤ t → IntervalIntegrable birth volume 0 t)
    (hdeath : ∀ t, 0 ≤ t → IntervalIntegrable death volume 0 t)
    (hpos : ∀ u, 0 ≤ u → 0 ≤ birth u) :
    (∀ t, 0 ≤ t → ∑' n : ℕ, n * transitionProb birth death 0 t y n = growth a b y t) ↔
      (fun u ↦ birth u - death u) =ᵐ[volume.restrict (Ici 0)] rate a b := by
  have hyR : (y : ℝ) ≠ 0 := by exact_mod_cast hy
  have hmean (t : ℝ) (ht : 0 ≤ t) : (∑' n : ℕ, n * transitionProb birth death 0 t y n) =
      y * exp (∫ u in 0..t, birth u - death u) := by
    rw [(hasSum_transitionProb_mean (hbirth t ht) (hdeath t ht)
      (birthIntegral_nonneg hpos ht) y).tsum_eq]
    simp only [rho, div_eq_mul_inv, ← Real.exp_neg, ← intervalIntegral.integral_neg, neg_sub]
  have heq (t : ℝ) (ht : 0 ≤ t) :
      ((∑' n : ℕ, n * transitionProb birth death 0 t y n) = growth a b y t) ↔
        (∫ u in 0..t, birth u - death u) = exponent a b t := by
    rw [hmean t ht, growth, mul_right_inj' hyR, Real.exp_eq_exp]
  constructor
  · intro h
    have hd (k : ℕ) := ((hbirth k (Nat.cast_nonneg _)).sub
      (hdeath k (Nat.cast_nonneg _))).ae_hasDerivAt_integral
    apply (ae_restrict_iff' measurableSet_Ici).mpr
    filter_upwards [ae_all_iff.mpr hd, volume.ae_ne (0 : ℝ)] with x hx hne hx0
    have hxpos : 0 < x := lt_of_le_of_ne hx0 hne.symm
    obtain ⟨k, hk⟩ := exists_nat_gt x
    have hdiff := hx k (by rw [uIcc_of_le (Nat.cast_nonneg _)]; exact ⟨hx0, hk.le⟩) 0 left_mem_uIcc
    have he : HasDerivAt (exponent a b) (birth x - death x) x :=
      hdiff.congr_of_eventuallyEq (by
        filter_upwards [Ici_mem_nhds hxpos] with u hu using ((heq u hu).mp (h u hu)).symm)
    exact he.unique (hasDerivAt_exponent hb (by linarith))
  · intro h t ht
    apply (heq t ht).mpr
    rw [← integral_rate hb ht]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_imp_of_ae_restrict h] with u hu hut
    exact hu ((uIcc_of_le ht ▸ uIoc_subset_uIcc hut).1)

/-- For `b ≠ 0`, natural `y > 0`, rates continuous on `[0,∞)` and a nonnegative birth
rate there, the population's mean equals the growth curve for all `t ≥ 0` iff the net rate
agrees pointwise on `[0,∞)` with `a(1+t)^(-(b+1))`. Setting the death rate to zero gives
the pure-birth case. Nonnegative death rates give the probabilistic interpretation.
Sources: Di Crescenzo and Spina, arXiv:1610.09297, Propositions 2 and 3. -/
theorem mean_eq_growth_iff_of_continuousOn {birth death : ℝ → ℝ} (hb : b ≠ 0) {y : ℕ}
    (hy : y ≠ 0) (hc : ContinuousOn birth (Ici 0)) (hd : ContinuousOn death (Ici 0))
    (hp : ∀ u, 0 ≤ u → 0 ≤ birth u) :
    (∀ t, 0 ≤ t → ∑' n : ℕ, n * transitionProb birth death 0 t y n = growth a b y t) ↔
      EqOn (fun u ↦ birth u - death u) (rate a b) (Ici 0) := by
  rw [mean_eq_growth_iff_ae hb hy
    (fun _ ht ↦ (hc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)
    (fun _ ht ↦ (hd.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht) hp]
  constructor
  · exact fun h ↦ Measure.eqOn_of_ae_eq h (hc.sub hd) (continuousOn_rate a b) (by simp)
  · exact fun h ↦ (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun x hx ↦ h hx)

end Biology.GompertzKorf
