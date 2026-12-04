/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

@[expose] public section

/-! # The constant `C*` of tight anonymous-pricing gaps

Jin, Lu, Tang and Xiao ("Tight revenue gaps among simple mechanisms", SIAM J. Comput., arXiv
1804.00480) and Jin, Lu, Qi, Tang and Xiao ("Tight approximation ratio of anonymous pricing",
STOC 2019, arXiv 1811.00763, Theorem 1) use

  `C* = 2 + ∫₁^∞ (1 - exp(-Q(x))) dx`,  `Q(p) = ln(p²/(p²-1)) - ½ Li₂(1/p²)`  (`p > 1`),

and `R(p) = p ln(p²/(p²-1))`. Alaei, Hartline, Niazadeh, Pountourakis and Yuan (GEB 2019) use the
same `R` and `Q` written as `Q(p) = ∫_p^∞ -R'(v)/v dv` (`Q_eq_setIntegral`).

Contents: the dilogarithm series and its derivative; `Q`, `R`, their derivatives with
`R' = p Q'` and `R' < Q' < 0`; monotonicity and limits at `1⁺` and `∞`; the integral form of
`Q`; `C*` as a Lebesgue integral over `(1, ∞)` with `5/2 ≤ C* < 3`; and the closed form
`γ ↦ 2 + ∫₁^∞ (1 - exp(-Q(max x γ))) dx`, which equals `C*` at `γ = 1` and is antitone. -/

open Real MeasureTheory Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant


/-- The dilogarithm series `Li₂(z) = ∑_{k ≥ 1} z^k / k²`, indexed from `k = 0` as
`z^(k+1)/(k+1)²`. It is used below only for `z ∈ [0, 1)`. -/
noncomputable def dilog (z : ℝ) : ℝ := ∑' k : ℕ, z ^ (k + 1) / ((k : ℝ) + 1) ^ 2

/-- `Q(x) = -log(1 - x⁻²) - ½ ∑_{k≥1} x^(-2k)/k²`, the function in JQ Theorem 1. -/
noncomputable def Q (x : ℝ) : ℝ := -Real.log (1 - (x ^ 2)⁻¹) - dilog ((x ^ 2)⁻¹) / 2

/-- `R(p) = p log(p² / (p² - 1))`, the right-hand side of constraint (C2) of Program (P1). -/
noncomputable def R (p : ℝ) : ℝ := p * Real.log (p ^ 2 / (p ^ 2 - 1))

/-- The integrand `1 - exp(-Q(x))` of `C*`. -/
noncomputable def integrand (x : ℝ) : ℝ := 1 - Real.exp (-Q x)

/-- `C* = 2 + ∫_{(1,∞)} (1 - exp(-Q(x))) dx`, as an actual (improper) Lebesgue integral. -/
noncomputable def cStar : ℝ := 2 + ∫ x in Ioi (1 : ℝ), integrand x

/-! ## The dilogarithm series on `[0, 1)` -/

lemma hasSum_log_series {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) :
    HasSum (fun k : ℕ => z ^ (k + 1) / ((k : ℝ) + 1)) (-Real.log (1 - z)) :=
  Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_nonneg h0]; exact h1)

lemma dilog_term_le {z : ℝ} (h0 : 0 ≤ z) (k : ℕ) :
    z ^ (k + 1) / ((k : ℝ) + 1) ^ 2 ≤ z ^ (k + 1) / ((k : ℝ) + 1) := by
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [k.cast_nonneg (α := ℝ)]
  apply div_le_div_of_nonneg_left (pow_nonneg h0 _) (by positivity)
  nlinarith

lemma dilog_term_nonneg {z : ℝ} (h0 : 0 ≤ z) (k : ℕ) :
    0 ≤ z ^ (k + 1) / ((k : ℝ) + 1) ^ 2 := by positivity

lemma summable_dilog {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) :
    Summable (fun k : ℕ => z ^ (k + 1) / ((k : ℝ) + 1) ^ 2) :=
  Summable.of_nonneg_of_le (dilog_term_nonneg h0) (dilog_term_le h0)
    (hasSum_log_series h0 h1).summable

lemma hasSum_dilog {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) :
    HasSum (fun k : ℕ => z ^ (k + 1) / ((k : ℝ) + 1) ^ 2) (dilog z) :=
  (summable_dilog h0 h1).hasSum

/-- `Li₂(z) ≥ z` on `[0, 1)`: the first term is `z` and the others are nonnegative. -/
lemma le_dilog {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) : z ≤ dilog z := by
  have := le_hasSum (hasSum_dilog h0 h1) 0 (fun j _ => dilog_term_nonneg h0 j)
  simpa using this

/-- `Li₂(z) < -log(1 - z)` on `(0, 1)`: termwise `z^k/k² ≤ z^k/k`, strictly at `k = 2`. -/
lemma dilog_lt_neg_log {z : ℝ} (h0 : 0 < z) (h1 : z < 1) : dilog z < -Real.log (1 - z) := by
  refine hasSum_lt (f := fun k : ℕ => z ^ (k + 1) / ((k : ℝ) + 1) ^ 2)
    (g := fun k : ℕ => z ^ (k + 1) / ((k : ℝ) + 1)) (i := 1) (dilog_term_le h0.le) ?_
    (hasSum_dilog h0.le h1) (hasSum_log_series h0.le h1)
  have hz : 0 < z ^ 2 := by positivity
  norm_num
  nlinarith

/-! ## Elementary bounds on `Q` and the integrand -/

lemma inv_sq_mem {x : ℝ} (hx : 1 < x) : 0 < (x ^ 2)⁻¹ ∧ (x ^ 2)⁻¹ < 1 := by
  have h1 : 1 < x ^ 2 := by nlinarith
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ h1⟩

/-- The source's form `Q(p) = ln(p²/(p² - 1)) - ½ Li₂(1/p²)` agrees with `Q`. -/
lemma Q_eq_log_div {x : ℝ} (hx : 1 < x) :
    Q x = Real.log (x ^ 2 / (x ^ 2 - 1)) - dilog (1 / x ^ 2) / 2 := by
  have h1 : 1 < x ^ 2 := by nlinarith
  have hx2 : x ^ 2 ≠ 0 := by positivity
  have : 1 - (x ^ 2)⁻¹ = (x ^ 2 / (x ^ 2 - 1))⁻¹ := by
    field_simp
  rw [Q, this, Real.log_inv, neg_neg, one_div]

/-- `R(p) = -p log(1 - p⁻²)`. -/
lemma R_eq {p : ℝ} (hp : 1 < p) : R p = -(p * Real.log (1 - (p ^ 2)⁻¹)) := by
  have h1 : 1 < p ^ 2 := by nlinarith
  have hp2 : p ^ 2 ≠ 0 := by positivity
  have : 1 - (p ^ 2)⁻¹ = (p ^ 2 / (p ^ 2 - 1))⁻¹ := by field_simp
  rw [R, this, Real.log_inv]; ring

/-- `Q(x) ≥ -½ log(1 - x⁻²) > 0` for `x > 1`. -/
lemma half_neg_log_le_Q {x : ℝ} (hx : 1 < x) :
    -Real.log (1 - (x ^ 2)⁻¹) / 2 ≤ Q x := by
  obtain ⟨h0, h1⟩ := inv_sq_mem hx
  have := (dilog_lt_neg_log h0 h1).le
  unfold Q; linarith

lemma neg_log_one_sub_pos {z : ℝ} (h0 : 0 < z) (h1 : z < 1) : 0 < -Real.log (1 - z) := by
  have : Real.log (1 - z) < 0 := Real.log_neg (by linarith) (by linarith)
  linarith

lemma Q_pos {x : ℝ} (hx : 1 < x) : 0 < Q x := by
  obtain ⟨h0, h1⟩ := inv_sq_mem hx
  have := neg_log_one_sub_pos h0 h1
  linarith [half_neg_log_le_Q hx]

/-- `Q(x) < -log(1 - x⁻²)` for `x > 1`, since `Li₂(z) ≥ z > 0`. -/
lemma Q_lt_neg_log {x : ℝ} (hx : 1 < x) : Q x < -Real.log (1 - (x ^ 2)⁻¹) := by
  obtain ⟨h0, h1⟩ := inv_sq_mem hx
  have := le_dilog h0.le h1
  unfold Q; linarith

lemma integrand_pos {x : ℝ} (hx : 1 < x) : 0 < integrand x := by
  have := Q_pos hx
  have : Real.exp (-Q x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  unfold integrand; linarith

/-- `1 - exp(-Q(x)) < x⁻²` for `x > 1`. -/
lemma integrand_lt {x : ℝ} (hx : 1 < x) : integrand x < (x ^ 2)⁻¹ := by
  obtain ⟨h0, h1⟩ := inv_sq_mem hx
  have h := Q_lt_neg_log hx
  have hpos : 0 < 1 - (x ^ 2)⁻¹ := by linarith
  have : 1 - (x ^ 2)⁻¹ < Real.exp (-Q x) := by
    rw [← Real.exp_log hpos]; exact Real.exp_lt_exp.mpr (by linarith)
  unfold integrand; linarith

/-! ## Continuity and integrability -/

lemma continuousOn_dilog : ContinuousOn dilog (Icc (-1) 1) := by
  refine continuousOn_tsum (u := fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2)
    (fun k => (Continuous.continuousOn (by fun_prop))) ?_ ?_
  · have := (Real.summable_one_div_nat_pow (p := 2)).mpr one_lt_two
    exact (summable_nat_add_iff 1).mpr this |>.congr (fun k => by push_cast; ring)
  · intro k z hz
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (pow_pos hk 2)]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg z) (abs_le.mpr ⟨hz.1, hz.2⟩))
      (by positivity)

lemma continuousOn_Q : ContinuousOn Q (Ioi 1) := by
  have hinv : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (Ioi 1) :=
    (continuousOn_pow 2).inv₀ (fun x hx => by have : (1 : ℝ) < x := hx; positivity)
  have hmaps : MapsTo (fun x : ℝ => (x ^ 2)⁻¹) (Ioi 1) (Icc (-1) 1) := fun x hx => by
    obtain ⟨h0, h1⟩ := inv_sq_mem hx
    refine ⟨?_, ?_⟩ <;> dsimp only <;> linarith
  have hlog : ContinuousOn (fun x : ℝ => Real.log (1 - (x ^ 2)⁻¹)) (Ioi 1) :=
    (continuousOn_const.sub hinv).log (fun x hx => by
      obtain ⟨h0, h1⟩ := inv_sq_mem hx
      exact (show (0 : ℝ) < 1 - (x ^ 2)⁻¹ by linarith).ne')
  exact (hlog.neg).sub ((continuousOn_dilog.comp hinv hmaps).div_const 2)

lemma continuousOn_integrand : ContinuousOn integrand (Ioi 1) :=
  continuousOn_const.sub (Real.continuous_exp.comp_continuousOn continuousOn_Q.neg)

lemma integrableOn_inv_sq : IntegrableOn (fun x : ℝ => (x ^ 2)⁻¹) (Ioi 1) := by
  have h := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) one_pos
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  have : (0 : ℝ) < x := lt_trans one_pos hx
  simp [Real.rpow_neg this.le]

lemma integral_inv_sq : ∫ x in Ioi (1 : ℝ), (x ^ 2)⁻¹ = 1 := by
  have h := integral_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) one_pos
  rw [← setIntegral_congr_fun measurableSet_Ioi (fun x (hx : x ∈ Ioi (1 : ℝ)) => by
    have : (0 : ℝ) < x := lt_trans one_pos hx
    change x ^ (-2 : ℝ) = (x ^ 2)⁻¹
    simp [Real.rpow_neg this.le])]
  rw [h]; norm_num

/-- The improper integral defining `C*` converges absolutely. -/
theorem integrableOn_integrand : IntegrableOn integrand (Ioi 1) := by
  refine integrableOn_inv_sq.mono' (continuousOn_integrand.aestronglyMeasurable
    measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (integrand_pos hx)]
  exact (integrand_lt hx).le

/-- `C* > 2`. -/
theorem two_lt_cStar : 2 < cStar := by
  have hpos : 0 < ∫ x in Ioi (1 : ℝ), integrand x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx =>
        (integrand_pos hx).le)) integrableOn_integrand]
    have : Ioi (1 : ℝ) ⊆ Function.support integrand ∩ Ioi 1 :=
      fun x hx => ⟨(integrand_pos hx).ne', hx⟩
    exact lt_of_lt_of_le (by simp) (measure_mono this)
  unfold cStar; linarith

/-- `C* < 3`, from `1 - exp(-Q(x)) < x⁻²` and `∫_{(1,∞)} x⁻² = 1`. -/
theorem cStar_lt_three : cStar < 3 := by
  have hint : IntegrableOn (fun x => (x ^ 2)⁻¹ - integrand x) (Ioi 1) :=
    integrableOn_inv_sq.sub integrableOn_integrand
  have hpos : 0 < ∫ x in Ioi (1 : ℝ), ((x ^ 2)⁻¹ - integrand x) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx =>
        sub_nonneg.mpr (integrand_lt hx).le)) hint]
    have : Ioi (1 : ℝ) ⊆ Function.support (fun x => (x ^ 2)⁻¹ - integrand x) ∩ Ioi 1 :=
      fun x hx => ⟨(sub_pos.mpr (integrand_lt hx)).ne', hx⟩
    exact lt_of_lt_of_le (by simp) (measure_mono this)
  rw [integral_sub integrableOn_inv_sq integrableOn_integrand, integral_inv_sq] at hpos
  unfold cStar; linarith

/-! ## Derivatives: the first item of JQ Lemma 3 -/

/-- Termwise derivative of the dilogarithm: `Li₂'(z) = -log(1 - z)/z` for `0 < z < 1`. -/
theorem hasDerivAt_dilog {z : ℝ} (h0 : 0 < z) (h1 : z < 1) :
    HasDerivAt dilog (-Real.log (1 - z) / z) z := by
  set r : ℝ := (1 + z) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hr1 : r < 1 := by rw [hr]; linarith
  have hzr : z < r := by rw [hr]; linarith
  have key : HasDerivAt (fun y => ∑' k : ℕ, y ^ (k + 1) / ((k : ℝ) + 1) ^ 2)
      (∑' k : ℕ, z ^ k / ((k : ℝ) + 1)) z := by
    refine hasDerivAt_tsum_of_isPreconnected (u := fun k : ℕ => r ^ k)
      (g' := fun k y => y ^ k / ((k : ℝ) + 1)) (t := Ioo (-r) r) (y₀ := 0)
      (summable_geometric_of_lt_one hr0.le hr1) isOpen_Ioo isPreconnected_Ioo ?_ ?_
      ⟨by linarith, hr0⟩ ?_ ⟨by linarith, hzr⟩
    · intro k y _
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      have := (hasDerivAt_pow (k + 1) y).div_const (((k : ℝ) + 1) ^ 2)
      convert this using 1
      push_cast
      field_simp
    · intro k y hy
      have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [k.cast_nonneg (α := ℝ)]
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      calc |y| ^ k / ((k : ℝ) + 1) ≤ |y| ^ k / 1 :=
            div_le_div_of_nonneg_left (by positivity) one_pos hk
        _ ≤ r ^ k := by
            rw [div_one]
            exact pow_le_pow_left₀ (abs_nonneg y) (abs_le.mpr ⟨hy.1.le, hy.2.le⟩) k
    · simp
  have hsum : ∑' k : ℕ, z ^ k / ((k : ℝ) + 1) = -Real.log (1 - z) / z := by
    have h := (hasSum_log_series h0.le h1).div_const z
    rw [← h.tsum_eq]
    congr 1; funext k
    field_simp
    ring
  rw [hsum] at key
  exact key

/-- The explicit derivative of `Q` used in Lemma 3. -/
noncomputable def QDeriv (p : ℝ) : ℝ :=
  -2 / (p * (p ^ 2 - 1)) - Real.log (1 - (p ^ 2)⁻¹) / p

lemma hasDerivAt_inv_sq {p : ℝ} (hp : p ≠ 0) :
    HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * p) / (p ^ 2) ^ 2) p := by
  have h := (hasDerivAt_pow 2 p).inv (pow_ne_zero 2 hp)
  convert h using 1; push_cast; ring

/-- `Q'(p) = -2/(p(p²-1)) - log(1 - p⁻²)/p` for `p > 1`. -/
theorem hasDerivAt_Q {p : ℝ} (hp : 1 < p) : HasDerivAt Q (QDeriv p) p := by
  obtain ⟨h0, h1⟩ := inv_sq_mem hp
  have hp0 : p ≠ 0 := by positivity
  have hp21 : p ^ 2 - 1 ≠ 0 := by nlinarith
  have hinv := hasDerivAt_inv_sq hp0
  have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - (x ^ 2)⁻¹))
      ((-(-(2 * p) / (p ^ 2) ^ 2)) / (1 - (p ^ 2)⁻¹)) p :=
    (hinv.const_sub 1).log (by linarith)
  have hdl : HasDerivAt (dilog ∘ fun x : ℝ => (x ^ 2)⁻¹)
      (-Real.log (1 - (p ^ 2)⁻¹) / (p ^ 2)⁻¹ * (-(2 * p) / (p ^ 2) ^ 2)) p :=
    HasDerivAt.comp p (hasDerivAt_dilog h0 h1) hinv
  have := hlog.neg.sub (hdl.div_const 2)
  refine this.congr_deriv ?_
  unfold QDeriv
  field_simp

/-- `R'(p) = p Q'(p)` for `p > 1` (JQ Lemma 3, first item). -/
theorem hasDerivAt_R {p : ℝ} (hp : 1 < p) : HasDerivAt R (p * QDeriv p) p := by
  obtain ⟨h0, h1⟩ := inv_sq_mem hp
  have hp0 : p ≠ 0 := by positivity
  have hp21 : p ^ 2 - 1 ≠ 0 := by nlinarith
  have hinv := hasDerivAt_inv_sq hp0
  have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - (x ^ 2)⁻¹))
      ((-(-(2 * p) / (p ^ 2) ^ 2)) / (1 - (p ^ 2)⁻¹)) p :=
    (hinv.const_sub 1).log (by linarith)
  have hR : HasDerivAt (fun x : ℝ => -(x * Real.log (1 - (x ^ 2)⁻¹)))
      (-(1 * Real.log (1 - (p ^ 2)⁻¹) + p * ((-(-(2 * p) / (p ^ 2) ^ 2)) / (1 - (p ^ 2)⁻¹))))
      p := ((hasDerivAt_id p).mul hlog).neg
  have heq : R =ᶠ[𝓝 p] fun x : ℝ => -(x * Real.log (1 - (x ^ 2)⁻¹)) := by
    filter_upwards [lt_mem_nhds hp] with x hx using R_eq hx
  refine (hR.congr_of_eventuallyEq heq).congr_deriv ?_
  unfold QDeriv
  field_simp
  ring

/-- `-log(1 - z) < 2z/(1 - z)` on `(0, 1)`. -/
lemma neg_log_one_sub_lt {z : ℝ} (h0 : 0 < z) (h1 : z < 1) :
    -Real.log (1 - z) < 2 * z / (1 - z) := by
  have hpos : 0 < 1 - z := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  have : (1 - z)⁻¹ - 1 = z / (1 - z) := by field_simp; ring
  rw [this] at h
  have : z / (1 - z) < 2 * z / (1 - z) := div_lt_div_of_pos_right (by linarith) hpos
  linarith

/-- `Q'(p) < 0` for `p > 1`. -/
theorem QDeriv_neg {p : ℝ} (hp : 1 < p) : QDeriv p < 0 := by
  obtain ⟨h0, h1⟩ := inv_sq_mem hp
  have hp0 : 0 < p := by linarith
  have hp21 : 0 < p ^ 2 - 1 := by nlinarith
  have h := neg_log_one_sub_lt h0 h1
  have hz : 2 * (p ^ 2)⁻¹ / (1 - (p ^ 2)⁻¹) = 2 / (p ^ 2 - 1) := by
    field_simp
  rw [hz] at h
  unfold QDeriv
  have : -Real.log (1 - (p ^ 2)⁻¹) / p < 2 / (p ^ 2 - 1) / p := div_lt_div_of_pos_right h hp0
  have e : 2 / (p ^ 2 - 1) / p = 2 / (p * (p ^ 2 - 1)) := by field_simp
  rw [e] at this
  have : -2 / (p * (p ^ 2 - 1)) = -(2 / (p * (p ^ 2 - 1))) := by ring
  have : -Real.log (1 - (p ^ 2)⁻¹) / p = -(Real.log (1 - (p ^ 2)⁻¹) / p) := by ring
  linarith

/-- `R'(p) < Q'(p) < 0` for `p > 1` (JQ Lemma 3, first item). -/
theorem R_deriv_lt_Q_deriv {p : ℝ} (hp : 1 < p) :
    p * QDeriv p < QDeriv p ∧ QDeriv p < 0 := by
  have h := QDeriv_neg hp
  exact ⟨by nlinarith, h⟩




theorem strictAntiOn_Q : StrictAntiOn Q (Ioi 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 1) continuousOn_Q (fun x hx => ?_)
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_Q hx).deriv]
  exact QDeriv_neg hx

lemma continuousOn_R : ContinuousOn R (Ioi 1) :=
  fun _ hx => (hasDerivAt_R hx).continuousAt.continuousWithinAt

theorem strictAntiOn_R : StrictAntiOn R (Ioi 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 1) continuousOn_R (fun x hx => ?_)
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_R hx).deriv]
  have := QDeriv_neg hx
  nlinarith [show (1 : ℝ) < x from hx]

/-- `-log(1 - x⁻²) ≤ 1/(x² - 1)` for `x > 1`. -/
lemma neg_log_le_inv {x : ℝ} (hx : 1 < x) : -Real.log (1 - (x ^ 2)⁻¹) ≤ 1 / (x ^ 2 - 1) := by
  obtain ⟨h0, h1⟩ := inv_sq_mem hx
  have hpos : 0 < 1 - (x ^ 2)⁻¹ := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  have hx2 : 0 < x ^ 2 - 1 := by nlinarith
  have : (1 - (x ^ 2)⁻¹)⁻¹ - 1 = 1 / (x ^ 2 - 1) := by
    have : x ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  linarith

lemma tendsto_inv_sq_sub_one : Tendsto (fun x : ℝ => 1 / (x ^ 2 - 1)) atTop (𝓝 0) := by
  simp only [one_div]
  refine tendsto_inv_atTop_zero.comp ?_
  exact tendsto_atTop_add_const_right atTop (-1) (tendsto_pow_atTop two_ne_zero)
    |>.congr fun x => by ring

/-- `Q(∞) = 0`. -/
theorem tendsto_Q_atTop : Tendsto Q atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_sq_sub_one
    ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with x hx using (Q_pos hx).le
  · filter_upwards [eventually_gt_atTop 1] with x hx using
      (Q_lt_neg_log hx).le.trans (neg_log_le_inv hx)

lemma R_pos {p : ℝ} (hp : 1 < p) : 0 < R p := by
  obtain ⟨h0, h1⟩ := inv_sq_mem hp
  rw [R_eq hp]
  have := neg_log_one_sub_pos h0 h1
  nlinarith

/-- `R(∞) = 0`. -/
theorem tendsto_R_atTop : Tendsto R atTop (𝓝 0) := by
  have hb : Tendsto (fun p : ℝ => 2 / p) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with x hx using (R_pos hx).le
  · filter_upwards [eventually_ge_atTop 2] with p hp
    have hp1 : 1 < p := by linarith
    have hp21 : 0 < p ^ 2 - 1 := by nlinarith
    rw [R_eq hp1]
    have h := neg_log_le_inv hp1
    have h2 : p * (1 / (p ^ 2 - 1)) ≤ 2 / p := by
      rw [mul_one_div, div_le_div_iff₀ hp21 (by linarith)]
      nlinarith
    nlinarith

lemma tendsto_neg_log_one_sub_inv_sq :
    Tendsto (fun x : ℝ => -Real.log (1 - (x ^ 2)⁻¹)) (𝓝[>] 1) atTop := by
  have hc : Tendsto (fun x : ℝ => 1 - (x ^ 2)⁻¹) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : ContinuousAt (fun x : ℝ => 1 - (x ^ 2)⁻¹) 1 :=
        continuousAt_const.sub ((continuousAt_id.pow 2).inv₀ (by norm_num))
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      obtain ⟨_, h1⟩ := inv_sq_mem hx
      simp only [mem_Ioi]; linarith
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hc)

/-- `Q(1+) = ∞`. -/
theorem tendsto_Q_one : Tendsto Q (𝓝[>] 1) atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_neg_log_one_sub_inv_sq.atTop_div_const two_pos)
  filter_upwards [self_mem_nhdsWithin] with x hx using half_neg_log_le_Q hx

/-- `R(1+) = ∞`. -/
theorem tendsto_R_one : Tendsto R (𝓝[>] 1) atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_neg_log_one_sub_inv_sq
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx1 : (1 : ℝ) < x := hx
  obtain ⟨h0, h1⟩ := inv_sq_mem hx1
  have := neg_log_one_sub_pos h0 h1
  rw [R_eq hx1]
  nlinarith

/-! ## The closed form of JQ Lemma 4 -/

/-- `2 + ∫₁^∞ (1 - exp(-Q(max x γ))) dx`, the closed form in JQ Lemma 4. -/
noncomputable def contValue (γ : ℝ) : ℝ :=
  2 + ∫ x in Ioi (1 : ℝ), (1 - Real.exp (-Q (max x γ)))

lemma contIntegrand_pos {γ x : ℝ} (hx : 1 < x) : 0 < 1 - Real.exp (-Q (max x γ)) := by
  have := Q_pos (lt_of_lt_of_le hx (le_max_left x γ))
  have : Real.exp (-Q (max x γ)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

lemma contIntegrand_antitone {γ₁ γ₂ x : ℝ} (hx : 1 < x) (h : γ₁ ≤ γ₂) :
    1 - Real.exp (-Q (max x γ₂)) ≤ 1 - Real.exp (-Q (max x γ₁)) := by
  have h1 : 1 < max x γ₁ := lt_of_lt_of_le hx (le_max_left _ _)
  have h2 : 1 < max x γ₂ := lt_of_lt_of_le hx (le_max_left _ _)
  have : Q (max x γ₂) ≤ Q (max x γ₁) :=
    strictAntiOn_Q.antitoneOn h1 h2 (max_le_max le_rfl h)
  have := Real.exp_le_exp.mpr (neg_le_neg this)
  linarith

lemma integrableOn_contIntegrand (γ : ℝ) :
    IntegrableOn (fun x => 1 - Real.exp (-Q (max x γ))) (Ioi 1) := by
  have hc : ContinuousOn (fun x => 1 - Real.exp (-Q (max x γ))) (Ioi 1) := by
    refine continuousOn_const.sub (Real.continuous_exp.comp_continuousOn
      (ContinuousOn.neg ?_))
    exact continuousOn_Q.comp (continuous_id.max continuous_const).continuousOn
      (fun x (hx : (1 : ℝ) < x) => mem_Ioi.mpr (lt_of_lt_of_le hx (le_max_left x γ)))
  refine integrableOn_integrand.mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (contIntegrand_pos hx)]
  have hx1 : (1 : ℝ) < x := hx
  have hQ : Q (max x γ) ≤ Q x :=
    strictAntiOn_Q.antitoneOn hx1 (lt_of_lt_of_le hx1 (le_max_left x γ)) (le_max_left x γ)
  have := Real.exp_le_exp.mpr (neg_le_neg hQ)
  unfold integrand
  linarith

lemma contValue_one : contValue 1 = cStar := by
  unfold contValue cStar
  refine congrArg (2 + ·) (setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_)
  have hx1 : (1 : ℝ) ≤ x := le_of_lt hx
  change 1 - Real.exp (-Q (max x 1)) = integrand x
  rw [max_eq_left hx1]; rfl

/-- The closed form of JQ Lemma 4 is antitone in `γ`; its value at `γ = 1` is `C*`. -/
theorem antitone_contValue : Antitone contValue := by
  intro γ₁ γ₂ h
  unfold contValue
  have := setIntegral_mono_on (integrableOn_contIntegrand γ₂) (integrableOn_contIntegrand γ₁)
    measurableSet_Ioi (fun x hx => contIntegrand_antitone hx h)
  linarith

/-! ## A rigorous lower bound `C* ≥ 5/2` -/

/-- `1 - exp(-Q(x)) ≥ x⁻²/2`, from `Q ≥ -½ log(1 - x⁻²)` and `√(1 - z) ≤ 1 - z/2`. -/
lemma half_inv_sq_le_integrand {x : ℝ} (hx : 1 < x) : (x ^ 2)⁻¹ / 2 ≤ integrand x := by
  obtain ⟨h0, h1⟩ := inv_sq_mem hx
  set z := (x ^ 2)⁻¹
  have hpos : 0 < 1 - z := by linarith
  set y := Real.exp (Real.log (1 - z) / 2) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hy2 : y ^ 2 = 1 - z := by
    rw [hy, ← Real.exp_nat_mul]; push_cast
    rw [show 2 * (Real.log (1 - z) / 2) = Real.log (1 - z) by ring, Real.exp_log hpos]
  have hyle : y ≤ 1 - z / 2 := by nlinarith
  have hQ := half_neg_log_le_Q hx
  have : Real.exp (-Q x) ≤ y := Real.exp_le_exp.mpr (by rw [neg_div] at hQ; linarith)
  unfold integrand
  linarith

/-- `C* ≥ 5/2`. -/
theorem five_halves_le_cStar : 5 / 2 ≤ cStar := by
  have hmono : ∫ x in Ioi (1 : ℝ), (x ^ 2)⁻¹ / 2 ≤ ∫ x in Ioi (1 : ℝ), integrand x :=
    setIntegral_mono_on (integrableOn_inv_sq.div_const 2) integrableOn_integrand
      measurableSet_Ioi (fun x hx => half_inv_sq_le_integrand hx)
  rw [integral_div, integral_inv_sq] at hmono
  unfold cStar
  linarith


/-! ## The integral form of `Q` -/

/-- `R'(p) = log(p²/(p² - 1)) - 2/(p² - 1)`. -/
noncomputable def RDeriv (p : ℝ) : ℝ := Real.log (p ^ 2 / (p ^ 2 - 1)) - 2 / (p ^ 2 - 1)

lemma QDeriv_eq_RDeriv_div {p : ℝ} (hp : 1 < p) : QDeriv p = RDeriv p / p := by
  have h1 : 1 < p ^ 2 := by nlinarith
  have hp2 : p ^ 2 ≠ 0 := by positivity
  have hp0 : p ≠ 0 := by positivity
  have hp21 : p ^ 2 - 1 ≠ 0 := by nlinarith
  have : 1 - (p ^ 2)⁻¹ = (p ^ 2 / (p ^ 2 - 1))⁻¹ := by field_simp
  unfold QDeriv RDeriv
  rw [this, Real.log_inv]
  field_simp
  ring

/-- `R'(p) = RDeriv p` for `p > 1`. -/
theorem hasDerivAt_R' {p : ℝ} (hp : 1 < p) : HasDerivAt R (RDeriv p) p := by
  have h := hasDerivAt_R hp
  have hp0 : p ≠ 0 := by positivity
  rw [QDeriv_eq_RDeriv_div hp, mul_div_cancel₀ _ hp0] at h
  exact h

/-- The integral form used by Alaei et al.: `Q(p) = ∫_p^∞ -R'(v)/v dv` for `p > 1`. -/
theorem Q_eq_setIntegral {p : ℝ} (hp : 1 < p) :
    Q p = ∫ v in Ioi p, -RDeriv v / v := by
  have h := integral_Ioi_of_hasDerivAt_of_nonpos' (g := Q) (g' := QDeriv) (a := p) (l := 0)
    (fun x hx => hasDerivAt_Q (lt_of_lt_of_le hp hx))
    (fun x hx => (QDeriv_neg (lt_trans hp hx)).le) tendsto_Q_atTop
  have e : ∫ v in Ioi p, -RDeriv v / v = -∫ v in Ioi p, QDeriv v := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    rw [QDeriv_eq_RDeriv_div (lt_trans hp hv), neg_div]
  rw [e, h]; ring

end MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
