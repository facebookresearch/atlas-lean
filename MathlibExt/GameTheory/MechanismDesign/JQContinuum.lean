/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQContinuumEstimates
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The value of the triangular continuum

Jin, Lu, Qi, Tang and Xiao, *Tight Approximation Ratio of Anonymous Pricing*,
arXiv:1811.00763v1, Definition 1, Lemma 4 and Appendix D. For a cutoff `γ ≥ 1`, the finite
triangular grids of `JQContinuumGrid` (the paper's Definition 1 with resolution `n + 1`) have
objective `contGridObjective γ n = 2 + ∫_{(1,∞)} (1 - contGridVirtualCDF γ n x) dx`, the form of
Eq. (28). Here:

* `tendsto_contGridVirtualCDF`: for `γ ≥ 1` and `x > 1`, the finite products tend to
  `exp (-Q (max x γ))`;
* `integrableOn_contGridIntegrand`: for `γ ≥ 1`, each finite integrand is integrable on `(1, ∞)`;
* `tendsto_contGridObjective`: for `γ ≥ 1`, `contGridObjective γ n` tends to
  `contValue γ = 2 + ∫_{(1,∞)} (1 - exp (-Q (max x γ))) dx`;
* `continuumObjective_eq_contValue`: for `γ ≥ 1`, the objective computed from the limiting CDF
  equals `contValue γ`;
* `strictAntiOn_continuumObjective`: that objective is strictly decreasing on `[1, ∞)`.

The source states Lemma 4 for `OPT(Cont(γ))`, the Myerson revenue of the limit instance, using
Eq. (28) from its reference [32]. This module formalizes the objective of Eq. (28) and its limit;
it proves no auction-optimality statement, no attainment by a finite instance and no sharp bound
on any revenue ratio. The proof controls the nonlinear log error and the cell at infinity
explicitly, then uses dominated convergence with the envelope `C · x⁻²`.
-/

@[expose] public section

open Real Set Filter Topology Finset MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant

private lemma contGridLog_nonneg {γ : ℝ} (hγ : 1 ≤ γ) (n : ℕ) (x : ℝ) :
    0 ≤ contGridLog γ n x := by
  unfold contGridLog
  exact Finset.sum_nonneg fun k _ =>
    (div_nonneg (contGridIncrement_nonneg hγ n k)
      (zero_lt_one.trans (contGridPrice_gt hγ n k)).le).trans
      (div_le_triangularLogTerm (contGridPrice_gt hγ n k).le)

private lemma contGridPrice_mono (γ : ℝ) (n : ℕ) : Monotone (contGridPrice γ n) := by
  intro i j h
  unfold contGridPrice
  gcongr

private lemma contGridLog_bounds {γ x : ℝ} (hγ : 1 ≤ γ) (hx : 1 < x) (n : ℕ)
    (ha : contGridStart γ n x ≤ contGridLast n) :
    let v := contGridPrice γ n
    let k₀ := contGridStart γ n x
    let k₁ := contGridLast n
    let δ : ℝ := 1 / ((n : ℝ) + 1)
    let E := (2 / ((max x γ) ^ 2 - 1)) * δ + R (v k₁)
    Q (v k₀) - Q (v k₁) ≤ contGridLog γ n x ∧
    contGridLog γ n x ≤ Real.exp E * (1 + δ) * (Q (v k₀) - Q (v k₁)) + Real.exp E * R (v k₁) := by
  dsimp only
  set v := contGridPrice γ n
  set k₀ := contGridStart γ n x
  set k₁ := contGridLast n
  set δ : ℝ := 1 / ((n : ℝ) + 1)
  set a := max x γ
  set c := 2 / (a ^ 2 - 1)
  set E := c * δ + R (v k₁)
  let L k := triangularLogTerm (v k) (contGridIncrement γ n k)
  have ha₁ : 1 < a := hx.trans_le (le_max_left _ _)
  have hbase : a ≤ v k₀ := (contGridStart_lower γ n x).le
  have hpos (k : ℕ) : 1 < v k := contGridPrice_gt hγ n k
  have hδ : 0 ≤ δ := by positivity
  have hc : 0 ≤ c := div_nonneg (by norm_num) (by nlinarith)
  have hR : 0 ≤ R (v k₁) := (R_pos (hpos k₁)).le
  have hlast : contGridIncrement γ n k₁ = R (v k₁) := by
    simp [contGridIncrement, k₁, v]
  have hlast0 : 0 ≤ L k₁ := by
    exact (div_nonneg (contGridIncrement_nonneg hγ n k₁) (zero_lt_one.trans (hpos k₁)).le).trans
      (div_le_triangularLogTerm (hpos k₁).le)
  have hlastle : L k₁ ≤ Real.exp E * R (v k₁) := by
    dsimp only [L]
    rw [hlast]
    refine (triangularLogTerm_le (D := E) (zero_lt_one.trans (hpos k₁)) hR ?_).trans ?_
    · exact le_add_of_nonneg_left (mul_nonneg hc hδ)
    · apply mul_le_mul_of_nonneg_left _ (Real.exp_pos E).le
      exact div_le_self hR (hpos k₁).le
  have hcell (k : ℕ) (hk : k ∈ Finset.Ico k₀ k₁) :
      Q (v k) - Q (v (k + 1)) ≤ L k ∧
      L k ≤ Real.exp E * (1 + δ) * (Q (v k) - Q (v (k + 1))) := by
    have hb := Finset.mem_Ico.mp hk
    have hv₀ := zero_lt_one.trans (hpos k)
    have hvs : v (k + 1) = v k + δ := contGridPrice_succ γ n k
    have hvle : v k ≤ v (k + 1) := by rw [hvs]; exact le_add_of_nonneg_right hδ
    have hq := Q_sub_le_R_sub_le (hpos k) hvle
    have hq0 := sub_nonneg.mpr
      (strictAntiOn_Q.antitoneOn (hpos k) (hpos (k + 1)) hvle)
    have hd : contGridIncrement γ n k = R (v k) - R (v (k + 1)) := by
      unfold contGridIncrement
      rw [ite_eq_left hb.2]
    have he : contGridIncrement γ n k ≤ E := by
      rw [hd]
      calc
        _ ≤ c * (v (k + 1) - v k) := R_sub_le_of_ge ha₁
          (hbase.trans (contGridPrice_mono γ n hb.1)) hvle
        _ = c * δ := by rw [hvs, add_sub_cancel_left]
        _ ≤ E := le_add_of_nonneg_right hR
    constructor
    · have hl : Q (v k) - Q (v (k + 1)) ≤ contGridIncrement γ n k / v k := by
        apply (le_div_iff₀ hv₀).2
        rw [hd]
        simpa only [mul_comm] using hq.1
      exact hl.trans (div_le_triangularLogTerm (hpos k).le)
    · have hu : contGridIncrement γ n k / v k ≤ (1 + δ) * (Q (v k) - Q (v (k + 1))) := by
        apply (div_le_iff₀ hv₀).2
        rw [hd]
        apply hq.2.trans
        rw [mul_assoc, mul_comm (Q (v k) - Q (v (k + 1))), ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ hq0
        rw [hvs]
        nlinarith [mul_nonneg hδ (sub_nonneg.mpr (hpos k).le)]
      exact (triangularLogTerm_le hv₀ (contGridIncrement_nonneg hγ n k) he).trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu (Real.exp_pos E).le)
  have hsplit : contGridLog γ n x = (∑ k ∈ Finset.Ico k₀ k₁, L k) + L k₁ := by
    unfold contGridLog
    rw [contGridActive_eq_Ico, Finset.sum_Ico_succ_top ha]
  rw [hsplit]
  constructor
  · rw [← sum_Ico_sub_succ (fun k => Q (v k)) ha]
    exact (Finset.sum_le_sum fun k hk => (hcell k hk).1).trans
      (le_add_of_nonneg_right hlast0)
  · rw [← sum_Ico_sub_succ (fun k => Q (v k)) ha, Finset.mul_sum]
    exact add_le_add (Finset.sum_le_sum fun k hk => (hcell k hk).2) hlastle

/-- For `γ ≥ 1` and `x > 1`, the finite products `contGridVirtualCDF γ n x` of Definition 1 tend to
`exp (-Q (max x γ))` as `n → ∞`. The proof needs no continuity of `Q` at `1`, so `γ = 1` is
included. The hypothesis `x > 1` matters: at `x = 1` and `γ = 1` the right side is
`exp (π²/12) > 1`, while every finite product is at most `1`. -/
theorem tendsto_contGridVirtualCDF {γ x : ℝ} (hγ : 1 ≤ γ) (hx : 1 < x) :
    Tendsto (fun n => contGridVirtualCDF γ n x) atTop (𝓝 (Real.exp (-Q (max x γ)))) := by
  let a := max x γ
  let lo n := contGridPrice γ n (contGridStart γ n x)
  let hi n := contGridPrice γ n (contGridLast n)
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let E n := (2 / (a ^ 2 - 1)) * d n + R (hi n)
  have ha : 1 < a := hx.trans_le (le_max_left _ _)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hUp : Tendsto (fun n => a + d n) atTop (𝓝 a) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := a)).add hd
  have hlo : Tendsto lo atTop (𝓝 a) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp ?_ ?_
    · exact Eventually.of_forall fun n => (contGridStart_lower γ n x).le
    · exact Eventually.of_forall fun n => contGridStart_upper γ n x
  have hhi : Tendsto hi atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ))) (b - γ)] with n hn
    dsimp [hi]
    rw [contGridPrice_last]
    push_cast
    linarith
  have hQlo : Tendsto (fun n => Q (lo n)) atTop (𝓝 (Q a)) :=
    ((continuousOn_Q a ha).continuousAt (isOpen_Ioi.mem_nhds ha)).tendsto.comp hlo
  have hQhi : Tendsto (fun n => Q (hi n)) atTop (𝓝 0) := tendsto_Q_atTop.comp hhi
  have hRhi : Tendsto (fun n => R (hi n)) atTop (𝓝 0) := tendsto_R_atTop.comp hhi
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hd.const_mul (2 / (a ^ 2 - 1))).add hRhi
  have hL : Tendsto (fun n => Q (lo n) - Q (hi n)) atTop (𝓝 (Q a)) := by
    simpa only [sub_zero] using hQlo.sub hQhi
  have hExp : Tendsto (fun n => Real.exp (E n)) atTop (𝓝 (Real.exp 0)) :=
    Real.continuous_exp.continuousAt.tendsto.comp hE
  have hD : Tendsto (fun n => (1 : ℝ) + d n) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hd
  have hU : Tendsto (fun n => Real.exp (E n) * (1 + d n) * (Q (lo n) - Q (hi n)) +
      Real.exp (E n) * R (hi n)) atTop (𝓝 (Q a)) := by
    simpa only [Real.exp_zero, one_mul, mul_zero, add_zero] using
      ((hExp.mul hD).mul hL).add (hExp.mul hRhi)
  have hactive : ∀ᶠ n : ℕ in atTop, contGridStart γ n x ≤ contGridLast n := by
    filter_upwards [(tendsto_atTop.1 hhi) (x + 1)] with n hn
    have h : contGridLast n ∈ contGridActive γ n x := by
      rw [contGridActive, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_self _, (lt_add_of_pos_right _ one_pos).trans_le hn⟩
    rw [contGridActive_eq_Ico, Finset.mem_Ico] at h
    exact h.1
  have hlog : Tendsto (fun n => contGridLog γ n x) atTop (𝓝 (Q a)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU
      (hactive.mono fun n hn => (contGridLog_bounds hγ hx n hn).1)
      (hactive.mono fun n hn => (contGridLog_bounds hγ hx n hn).2)
  exact (Real.continuous_exp.continuousAt.tendsto.comp hlog.neg).congr
    (fun n => (contGridVirtualCDF_eq_exp hγ n x).symm)

/-- The integrand `contGridIntegrand γ n x = 1 - contGridVirtualCDF γ n x` of Eq. (28) (Appendix D)
for the finite grid. -/
noncomputable def contGridIntegrand (γ : ℝ) (n : ℕ) (x : ℝ) : ℝ := 1 - contGridVirtualCDF γ n x

/-- The objective `contGridObjective γ n = 2 + ∫_{(1,∞)} contGridIntegrand γ n x dx` of the finite
triangular grid, in the form of Eq. (28) (Appendix D); the constant `2` is that of Program (P1).
The definition is total; for `γ ≥ 1` the integrand is integrable
(`integrableOn_contGridIntegrand`). -/
noncomputable def contGridObjective (γ : ℝ) (n : ℕ) : ℝ :=
  2 + ∫ x in Set.Ioi (1 : ℝ), contGridIntegrand γ n x

private lemma measurable_contGridLog (γ : ℝ) (n : ℕ) : Measurable (contGridLog γ n) := by
  change Measurable (fun x => ∑ k ∈ (range (contGridLast n + 1)).filter
    (fun k => x < contGridPrice γ n k),
    triangularLogTerm (contGridPrice γ n k) (contGridIncrement γ n k))
  simp only [Finset.sum_filter]
  apply Finset.measurable_sum
  intro k _
  exact Measurable.ite measurableSet_Iio measurable_const measurable_const

private lemma measurable_contGridIntegrand {γ : ℝ} (hγ : 1 ≤ γ) (n : ℕ) :
    Measurable (contGridIntegrand γ n) := by
  have he : contGridIntegrand γ n = fun x => 1 - Real.exp (-contGridLog γ n x) :=
    funext fun x => by rw [contGridIntegrand, contGridVirtualCDF_eq_exp hγ]
  rw [he]
  exact measurable_const.sub (Real.continuous_exp.measurable.comp (measurable_contGridLog γ n).neg)

private lemma sum_contGridIncrement_le_R {γ x : ℝ} (hγ : 1 ≤ γ) (hx : 1 < x) (n : ℕ) :
    ∑ k ∈ contGridActive γ n x, contGridIncrement γ n k ≤ R x := by
  rw [contGridActive_eq_Ico]
  by_cases h : contGridStart γ n x ≤ contGridLast n
  · rw [sum_contGridIncrement_Ico γ n _ h]
    exact strictAntiOn_R.antitoneOn hx (contGridPrice_gt hγ n _)
      ((le_max_left x γ).trans (contGridStart_lower γ n x).le)
  · rw [Finset.Ico_eq_empty_of_le (Nat.succ_le_of_lt (lt_of_not_ge h)), Finset.sum_empty]
    exact (R_pos hx).le

private lemma contGridLog_le_R {γ x : ℝ} (hγ : 1 ≤ γ) (hx : 1 < x) (n : ℕ) :
    contGridLog γ n x ≤ Real.exp (R x) * (R x / x) := by
  let D := contGridIncrement γ n
  have hx0 : 0 < x := zero_lt_one.trans hx
  unfold contGridLog
  calc
    _ ≤ ∑ k ∈ contGridActive γ n x, Real.exp (R x) * (D k / x) := by
      apply Finset.sum_le_sum
      intro k hk
      have hv := (Finset.mem_filter.mp hk).2
      have hd := contGridIncrement_nonneg hγ n k
      have he : D k ≤ R x := (Finset.single_le_sum
        (fun j _ => contGridIncrement_nonneg hγ n j) hk).trans
          (sum_contGridIncrement_le_R hγ hx n)
      exact (triangularLogTerm_le (hx0.trans hv) hd he).trans
        (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hd hx0 hv.le) (Real.exp_pos _).le)
    _ = Real.exp (R x) * ((∑ k ∈ contGridActive γ n x, D k) / x) := by
      rw [Finset.sum_div, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (sum_contGridIncrement_le_R hγ hx n) hx0.le)
      (Real.exp_pos _).le

private noncomputable def contGridEnvelope : ℝ := 4 + 2 * Real.exp (R 2)

private lemma contGridIntegrand_bound {γ x : ℝ} (hγ : 1 ≤ γ) (hx : 1 < x) (n : ℕ) :
    ‖contGridIntegrand γ n x‖ ≤ contGridEnvelope * (x ^ 2)⁻¹ := by
  rw [Real.norm_eq_abs, contGridIntegrand, contGridVirtualCDF_eq_exp hγ]
  have h0 : 0 ≤ 1 - Real.exp (-contGridLog γ n x) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (contGridLog_nonneg hγ n x)))
  rw [abs_of_nonneg h0]
  have hx0 : 0 < x := zero_lt_one.trans hx
  by_cases h : 2 ≤ x
  · have hRle : R x / x ≤ 2 * (x ^ 2)⁻¹ := by
      have he : R x / x = -Real.log (1 - (x ^ 2)⁻¹) := by
        rw [R_eq hx]
        field_simp
      rw [he]
      refine (neg_log_le_inv hx).trans ?_
      have hx2 : 0 < x ^ 2 := by positivity
      have hx21 : 0 < x ^ 2 - 1 := by nlinarith
      simpa only [div_eq_mul_inv] using
        (div_le_div_iff₀ hx21 hx2).2 (show 1 * x ^ 2 ≤ 2 * (x ^ 2 - 1) by nlinarith)
    have hE : Real.exp (R x) ≤ Real.exp (R 2) := Real.exp_le_exp.mpr
      (strictAntiOn_R.antitoneOn (by norm_num : (1 : ℝ) < 2) hx h)
    calc
      _ ≤ contGridLog γ n x := by linarith [Real.add_one_le_exp (-contGridLog γ n x)]
      _ ≤ Real.exp (R x) * (R x / x) := contGridLog_le_R hγ hx n
      _ ≤ Real.exp (R 2) * (2 * (x ^ 2)⁻¹) := by
        calc
          _ ≤ Real.exp (R x) * (2 * (x ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left hRle (Real.exp_pos _).le
          _ ≤ _ := mul_le_mul_of_nonneg_right hE (by positivity)
      _ ≤ _ := by
        unfold contGridEnvelope
        nlinarith [show 0 ≤ (x ^ 2)⁻¹ by positivity]
  · have h4 : 1 ≤ (4 : ℝ) * (x ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (show 0 < x ^ 2 by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr (lt_of_not_ge h).le) (show 0 ≤ 2 + x by linarith)]
    calc
      _ ≤ 1 := sub_le_self _ (Real.exp_pos _).le
      _ ≤ 4 * (x ^ 2)⁻¹ := h4
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        unfold contGridEnvelope
        exact le_add_of_nonneg_right (by positivity)) (by positivity)

/-- For `γ ≥ 1` and every `n`, the finite integrand `contGridIntegrand γ n` is integrable on
`(1, ∞)`, including at `γ = 1`. -/
theorem integrableOn_contGridIntegrand {γ : ℝ} (hγ : 1 ≤ γ) (n : ℕ) :
    IntegrableOn (contGridIntegrand γ n) (Set.Ioi 1) :=
  (integrableOn_inv_sq.const_mul contGridEnvelope).mono'
    (measurable_contGridIntegrand hγ n).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun _ hx =>
      contGridIntegrand_bound hγ hx n))

/-- `continuumVirtualCDF γ x = limUnder atTop (fun n => contGridVirtualCDF γ n x)`, defined for all
real `γ` and `x`; where the finite products have no limit it is an unspecified value. For
`γ ≥ 1` and `x > 1` the limit exists and equals `exp (-Q (max x γ))`
(`tendsto_contGridVirtualCDF`, `continuumVirtualCDF_eq`). -/
noncomputable def continuumVirtualCDF (γ x : ℝ) : ℝ :=
  atTop.limUnder (fun n => contGridVirtualCDF γ n x)

/-- For `γ ≥ 1` and `x > 1`, `continuumVirtualCDF γ x = exp (-Q (max x γ))`. -/
theorem continuumVirtualCDF_eq {γ x : ℝ} (hγ : 1 ≤ γ) (hx : 1 < x) :
    continuumVirtualCDF γ x = Real.exp (-Q (max x γ)) :=
  (tendsto_contGridVirtualCDF hγ hx).limUnder_eq

/-- `continuumObjective γ = 2 + ∫_{(1,∞)} (1 - continuumVirtualCDF γ x) dx`, the objective of
Eq. (28) computed from the limiting CDF. It is defined for every real `γ`; it is identified with
`contValue γ` for `γ ≥ 1` (`continuumObjective_eq_contValue`). -/
noncomputable def continuumObjective (γ : ℝ) : ℝ :=
  2 + ∫ x in Set.Ioi (1 : ℝ), (1 - continuumVirtualCDF γ x)

/-- **Lemma 4 of Jin–Lu–Qi–Tang–Xiao, objective form.** For `γ ≥ 1`,
`continuumObjective γ = contValue γ = 2 + ∫_{(1,∞)} (1 - exp (-Q (max x γ))) dx`. The source
states this for `OPT(Cont(γ))`; here it is the identity between the two objectives. -/
theorem continuumObjective_eq_contValue {γ : ℝ} (hγ : 1 ≤ γ) :
    continuumObjective γ = contValue γ := by
  unfold continuumObjective contValue
  refine congrArg (2 + ·) (setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_)
  rw [continuumVirtualCDF_eq hγ hx]

/-- For `γ ≥ 1`, the objectives of Definition 1's finite grids tend to the closed form of Lemma 4:
`contGridObjective γ n → contValue γ = 2 + ∫_{(1,∞)} (1 - exp (-Q (max x γ))) dx`, by dominated
convergence on `(1, ∞)`. -/
theorem tendsto_contGridObjective {γ : ℝ} (hγ : 1 ≤ γ) :
    Tendsto (contGridObjective γ) atTop (𝓝 (contValue γ)) := by
  unfold contGridObjective contValue
  apply Filter.Tendsto.const_add
  exact tendsto_integral_of_dominated_convergence (fun x => contGridEnvelope * (x ^ 2)⁻¹)
    (fun n => (measurable_contGridIntegrand hγ n).aestronglyMeasurable)
    (integrableOn_inv_sq.const_mul contGridEnvelope)
    (fun n => (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun _ hx =>
      contGridIntegrand_bound hγ hx n))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun _ hx =>
      (tendsto_contGridVirtualCDF hγ hx).const_sub 1))

/-- `continuumObjective` is strictly decreasing on `[1, ∞)`: for `1 ≤ a < b`,
`continuumObjective b < continuumObjective a`. (On all reals the closed form `contValue` is only
weakly decreasing, `antitone_contValue`: it is constant for `γ ≤ 1`.) -/
theorem strictAntiOn_continuumObjective : StrictAntiOn continuumObjective (Set.Ici 1) := by
  intro a ha b hb hab
  rw [continuumObjective_eq_contValue ha, continuumObjective_eq_contValue hb]
  let f (γ x : ℝ) := 1 - Real.exp (-Q (max x γ))
  have h0 : 1 < b := ha.trans_lt hab
  have hi : IntegrableOn (fun x => f a x - f b x) (Set.Ioi 1) :=
    (integrableOn_contIntegrand a).sub (integrableOn_contIntegrand b)
  have hpos : 0 < ∫ x in Set.Ioi (1 : ℝ), (f a x - f b x) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx =>
        sub_nonneg.mpr (contIntegrand_antitone hx hab.le))) hi]
    have hs : Set.Ioo (1 : ℝ) b ⊆ Function.support (fun x => f a x - f b x) ∩ Set.Ioi 1 := by
      intro x hx
      refine ⟨?_, hx.1⟩
      have hmax : max x a < b := max_lt_iff.mpr ⟨hx.2, hab⟩
      have hQ := strictAntiOn_Q (lt_of_lt_of_le hx.1 (le_max_left x a)) h0 hmax
      have hE := Real.exp_lt_exp.mpr (neg_lt_neg hQ)
      apply (sub_pos.mpr (show f b x < f a x from ?_)).ne'
      dsimp [f]
      rw [max_eq_right hx.2.le]
      linarith
    calc
      0 < volume (Set.Ioo (1 : ℝ) b) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr h0)
      _ ≤ _ := measure_mono hs
  rw [integral_sub (integrableOn_contIntegrand a) (integrableOn_contIntegrand b)] at hpos
  unfold contValue
  exact add_lt_add_right (sub_pos.mp hpos) 2

end MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
