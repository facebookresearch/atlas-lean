/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.DemographicNoise.Spectrum
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-! # A logistic counterexample to unconditional vanishing of the principal extinction rate -/

open Filter MeasureTheory Set
open scoped ENat Topology

@[expose] public section

namespace Domains.Biology.Ecology.DemographicNoise

/-- The logistic example `b(x) = x(1 − x)`, `σ(x) = 2x`, `a(x) = x`. The environmental
amplitude is nonzero throughout the positive half-line, but the invasion rate is negative.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, §2, logistic example following (H)](https://arxiv.org/abs/2207.08883v2).

The specific parameter choices are made here to test the unconditional claim of Theorem B. -/
def negativeLogistic : Coefficients := ⟨fun x => x * (1 - x), fun x => 2 * x, id⟩

/-- The logistic example has invasion rate `−1`, including the environmental Itô correction.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, equation (2.5)](https://arxiv.org/abs/2207.08883v2).

The evaluation at the counterexample parameters is derived here. -/
theorem negativeLogistic_invasionRate : invasionRate negativeLogistic = -1 := by
  have h0 : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := (uniqueDiffOn_Ici 0) 0 self_mem_Ici
  have hb : derivWithin negativeLogistic.drift (Ici 0) 0 = 1 := by
    apply HasDerivWithinAt.derivWithin _ h0
    have h : HasDerivAt (fun x : ℝ => x * (1 - x)) 1 0 := by
      convert (hasDerivAt_id (0 : ℝ)).mul
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)) using 1 <;> norm_num
      rfl
    exact h.hasDerivWithinAt
  have hσ : derivWithin negativeLogistic.environmental (Ici 0) 0 = 2 := by
    apply HasDerivWithinAt.derivWithin _ h0
    simpa [negativeLogistic] using (((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).hasDerivWithinAt
      (s := Ici 0))
  rw [invasionRate, hb, hσ]
  norm_num

private theorem negativeLogistic_drift_deriv : deriv negativeLogistic.drift = fun x => 1 - 2*x := by
  funext x
  have h : (fun y : ℝ => y * (1 - y)) = fun y => y - y ^ 2 := by
    funext y
    ring
  change deriv (fun y : ℝ => y * (1 - y)) x = _
  rw [h]
  change deriv ((fun y : ℝ => y) - (fun y : ℝ => y ^ 2)) x = _
  rw [deriv_sub differentiableAt_id (differentiableAt_id.pow 2)]
  simp

private theorem negativeLogistic_environmental_sq_deriv₂ :
    deriv (deriv (fun x => negativeLogistic.environmental x ^ 2)) = fun _ => 8 := by
  have h : (fun x => negativeLogistic.environmental x ^ 2) = fun x : ℝ => 4 * x ^ 2 := by
    funext x
    change (2 * x) ^ 2 = 4 * x ^ 2
    ring
  have hd : deriv (fun x : ℝ => 4 * x ^ 2) = fun x : ℝ => 8 * x := by
    funext x
    rw [deriv_const_mul_field, deriv_pow_field]
    ring
  rw [h, hd, deriv_const_mul_id']

/-- The negative logistic example satisfies the printed coefficient hypotheses and has no
interior environmental zeros, so these conditions do not exclude the counterexample.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, §2, hypothesis (H) and logistic example](https://arxiv.org/abs/2207.08883v2).

The tail estimates for the selected coefficients are verified here. -/
theorem negativeLogistic_hypotheses : Hypotheses negativeLogistic ∧
    InteriorNondegenerate negativeLogistic := by
  have hpos : InteriorNondegenerate negativeLogistic := by
    intro x hx
    exact (mul_pos (by norm_num : (0 : ℝ) < 2) hx).ne'
  have htail : ∀ᶠ x : ℝ in atTop, 2 ≤ x := eventually_ge_atTop 2
  have hAt : Tendsto (fun x : ℝ => x - 1) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun c => ⟨c + 1, fun x hx => ?_⟩
    linarith
  have hb0 : derivWithin negativeLogistic.drift (Ici 0) 0 = 1 := by
    have hd : DifferentiableAt ℝ negativeLogistic.drift 0 := by
      change DifferentiableAt ℝ (fun x : ℝ => x * (1 - x)) 0
      fun_prop
    rw [hd.hasDerivAt.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) 0 self_mem_Ici),
      negativeLogistic_drift_deriv]
    norm_num
  have hσ0 : derivWithin negativeLogistic.environmental (Ici 0) 0 = 2 := by
    apply HasDerivWithinAt.derivWithin _ ((uniqueDiffOn_Ici 0) 0 self_mem_Ici)
    simpa [negativeLogistic] using (((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).hasDerivWithinAt
      (s := Ici 0))
  have ha0 : derivWithin negativeLogistic.demographic (Ici 0) 0 = 1 := by
    apply HasDerivWithinAt.derivWithin _ ((uniqueDiffOn_Ici 0) 0 self_mem_Ici)
    exact (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt
  refine ⟨?_, hpos⟩
  refine {
    drift_regular := ?_
    drift_zero := by norm_num [negativeLogistic]
    drift_slope := ?_
    drift_tail := ?_
    environmental_regular := ?_
    environmental_zero := by norm_num [negativeLogistic]
    environmental_slope := ?_
    demographic_regular := ?_
    demographic_zero := rfl
    demographic_slope := ?_
    demographic_pos := fun x hx => hx
    tail_defined := htail.mono (fun x hx => hpos x (by linarith))
    noise_ratio_tail := ?_
    amplitude_tail := ?_
    variance_tail := ?_
    first_derivatives_tail := ?_
    second_derivatives_tail := ?_ }
  · change ContDiffOn ℝ 1 (fun x : ℝ => x * (1 - x)) (Ici 0)
    fun_prop
  · rw [hb0]
    norm_num
  · have h : Filter.limsup (fun x => (negativeLogistic.drift x : EReal)) atTop ≤ (-1 : EReal) := by
      rw [Filter.limsup_eq]
      apply sInf_le
      filter_upwards [htail] with x hx
      rw [← EReal.coe_one, ← EReal.coe_neg, EReal.coe_le_coe_iff]
      change x * (1 - x) ≤ -1
      nlinarith [sq_nonneg (x-2)]
    exact h.trans_lt (by norm_num)
  · change ContDiffOn ℝ 2 (fun x : ℝ => 2*x) (Ici 0)
    fun_prop
  · rw [hσ0]
    norm_num
  · exact contDiff_id.contDiffOn
  · rw [ha0]
    norm_num
  · have h : Tendsto (fun x => negativeLogistic.demographic x /
        negativeLogistic.environmental x ^ 2) atTop (𝓝 0) := by
      have h4 : Tendsto (fun x : ℝ => 4 * x) atTop atTop := by
        refine tendsto_atTop_atTop.mpr fun c => ⟨c / 4, fun x hx => ?_⟩
        linarith
      refine (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop h4).congr' ?_
      filter_upwards [htail] with x hx
      change 1 / (4 * x) = x / (2 * x) ^ 2
      have hx0 : x ≠ 0 := by linarith
      field_simp [hx0]
      ring
    rw [((EReal.tendsto_coe (a := 0)).2 h).limsup_eq]
    simp
  · refine tendsto_atTop_atBot.mpr fun c => ⟨max 2 (1 - 2*c), fun x hx => ?_⟩
    have hx0 : 0 < x := by linarith [le_max_left (2 : ℝ) (1 - 2*c)]
    change x * (1 - x) / |2*x| ≤ c
    rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
    have hs : 0 ≤ 2*c - (1 - x) := by linarith [le_max_right (2 : ℝ) (1 - 2*c)]
    nlinarith [mul_nonneg hx0.le hs]
  · refine tendsto_atTop_atBot.mpr fun c => ⟨max 2 (1 - 4*c), fun x hx => ?_⟩
    have hx0 : 0 < x := by linarith [le_max_left (2 : ℝ) (1 - 4*c)]
    change x * (x * (1 - x)) / (2*x)^2 ≤ c
    rw [div_le_iff₀ (by positivity)]
    have hs : 0 ≤ 4*c - (1 - x) := by linarith [le_max_right (2 : ℝ) (1 - 4*c)]
    nlinarith [mul_nonneg (sq_nonneg x) hs]
  · have h : Tendsto (fun x : ℝ => 4 / (x - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hAt
    have he : (fun x => negativeLogistic.environmental x ^ 2 / |negativeLogistic.drift x| *
        max (deriv negativeLogistic.demographic x / negativeLogistic.demographic x)
          (|deriv negativeLogistic.environmental x| / |negativeLogistic.environmental x|))
          =ᶠ[atTop] fun x : ℝ => 4 / (x - 1) := by
      filter_upwards [htail] with x hx
      change (2*x)^2 / |x*(1-x)| * max (deriv id x / x) (|deriv (fun y => 2*y) x| / |2*x|) = _
      have hx0 : 0 < x := by linarith
      have hx1 : x - 1 ≠ 0 := by linarith
      rw [deriv_id, deriv_const_mul_id, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_pos (by positivity : 0 < 2*x), abs_of_neg (by nlinarith : x*(1-x) < 0)]
      have hr : 2 / (2*x) = 1 / x := by field_simp [hx0.ne']
      rw [hr, max_self, show -(x*(1-x)) = x*(x-1) by ring]
      field_simp [hx0.ne', hx1]
      ring
    simpa using ((EReal.tendsto_coe (a := 0)).2 (h.congr' he.symm)).limsup_eq
  · have h : Tendsto (fun x : ℝ => 32 / (x - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hAt
    let g : ℝ → ℝ := fun x => negativeLogistic.environmental x ^ 2 / negativeLogistic.drift x ^ 2 *
      max (deriv (deriv negativeLogistic.demographic) x)
        (max (deriv (deriv (fun y => negativeLogistic.environmental y ^ 2)) x)
          (|deriv negativeLogistic.drift x|))
    have hg (x : ℝ) (hx : 2 ≤ x) : g x = 4 / (x-1)^2 * max 8 (2*x-1) := by
      dsimp only [g]
      rw [negativeLogistic_drift_deriv, negativeLogistic_environmental_sq_deriv₂]
      change (2*x)^2 / (x*(1-x))^2 * max (deriv (deriv id) x) (max 8 |1-2*x|) = _
      rw [deriv_id', deriv_const, abs_of_neg (by linarith : 1 - 2*x < 0),
        show -(1 - 2*x) = 2*x-1 by ring, max_eq_right (le_max_left _ _ |>.trans' (by norm_num))]
      have hx0 : x ≠ 0 := by linarith
      have hx1 : x - 1 ≠ 0 := by linarith
      rw [show x*(1-x) = -(x*(x-1)) by ring]
      field_simp [hx0, hx1]
      ring
    have hg0 : ∀ᶠ x in atTop, 0 ≤ g x := htail.mono fun x hx => by
      rw [hg x hx]
      positivity
    have hgb : ∀ᶠ x in atTop, g x ≤ 32 / (x-1) := htail.mono fun x hx => by
      rw [hg x hx]
      have hx1 : 0 < x-1 := by linarith
      have hm : max 8 (2*x-1) ≤ 8 * (x-1) := max_le (by linarith) (by linarith)
      calc
        _ ≤ 4 / (x-1)^2 * (8 * (x-1)) := mul_le_mul_of_nonneg_left hm (by positivity)
        _ = _ := by field_simp [hx1.ne']; ring
    simpa [g] using ((EReal.tendsto_coe (a := 0)).2 (squeeze_zero' hg0 hgb h)).limsup_eq

private theorem support_interval {f : ℝ → ℝ} (hf : f ≠ 0) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Ioi 0) : ∃ l r : ℝ, 0 < l ∧ l < r ∧ tsupport f ⊆ Ioo l r := by
  have hn : (tsupport f).Nonempty := by
    by_contra! h
    apply hf
    ext x
    exact Function.notMem_support.mp (fun hx => by
      have hx' : x ∈ tsupport f := subset_closure hx
      simp [h] at hx')
  obtain ⟨m, hm⟩ := hc.isCompact.exists_isLeast hn
  obtain ⟨n, hn'⟩ := hc.isCompact.exists_isGreatest hn
  have hmn : m ≤ n := hm.2 hn'.1
  have hm0 : 0 < m := hs hm.1
  exact ⟨m / 2, n + 1, by positivity, by linarith,
    fun x hx => ⟨by linarith [hm.2 hx], by linarith [hn'.2 hx]⟩⟩

/-- For the negative-invasion logistic example the killed Rayleigh quotient is at least
`1/8` on the nonzero smooth compact-support core, uniformly in the demographic intensity.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, §3.1 Dirichlet form and proof of Lemma 3.2](https://arxiv.org/abs/2207.08883v2).

This bound is derived here. Completing the square with logarithmic derivative `1/(4x)`
leaves the pointwise potential `1/8 + x/4 + ε²/(32x) * 3`; compact support removes the flux term. -/
theorem negativeLogistic_rayleigh_lower (ε : ℝ) (f : ℝ → ℝ) (hf : f ≠ 0)
    (hsm : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) :
    1 / 8 ≤ rayleigh negativeLogistic ε f := by
  let α := variance negativeLogistic ε
  let G := gibbsDensity negativeLogistic ε
  let W : ℝ → ℝ := fun x => α x * G x / 2
  let D : ℝ → ℝ := fun x => f x ^ 2 * G x
  let N : ℝ → ℝ := fun x => α x * (deriv f x) ^ 2 * G x / 2
  let F : ℝ → ℝ := fun x => W x * f x ^ 2 / (4 * x)
  let J : ℝ → ℝ := fun x => (negativeLogistic.drift x * G x * f x ^ 2 +
      W x * (2 * f x * deriv f x)) / (4 * x) - W x * f x ^ 2 / (4 * x ^ 2)
  have hα (x : ℝ) (hx : 0 < x) : 0 < α x := by
    change 0 < ε ^ 2 * x + (2 * x) ^ 2
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hx.le)
      (sq_pos_of_pos (by positivity))
  have hG (x : ℝ) (hx : 0 < x) : 0 < G x := by
    dsimp [G]
    rw [gibbsDensity_eq]
    exact div_pos (Real.exp_pos _) (hα x hx)
  have hαcont : Continuous α := by
    change Continuous (fun x : ℝ => ε ^ 2 * x + (2 * x) ^ 2)
    fun_prop
  have hbcont : Continuous negativeLogistic.drift := by
    change Continuous (fun x : ℝ => x * (1 - x))
    fun_prop
  have hratio : ContinuousOn (fun x => negativeLogistic.drift x / α x) (Ioi 0) :=
    hbcont.continuousOn.div hαcont.continuousOn (fun x hx => (hα x hx).ne')
  have hW (x : ℝ) (hx : 0 < x) : HasDerivAt W (negativeLogistic.drift x * G x) x := by
    have hd := hasDerivAt_variance_mul_gibbs negativeLogistic ε x hx hα hratio
    refine (hd.div_const 2).congr_deriv ?_
    change 2 * negativeLogistic.drift x * G x / 2 = negativeLogistic.drift x * G x
    ring
  have hWcont : ContinuousOn W (Ioi 0) := fun x hx => (hW x hx).continuousAt.continuousWithinAt
  have hGcont : ContinuousOn G (Ioi 0) := by
    refine ((hWcont.const_mul 2).div hαcont.continuousOn (fun x hx => (hα x hx).ne')).congr ?_
    intro x hx
    change G x = 2 * (α x * G x / 2) / α x
    field_simp [(hα x hx).ne']
  have hfd : Differentiable ℝ f := hsm.differentiable (by simp)
  have hfcont : Continuous f := hsm.continuous
  have hfderiv : Continuous (deriv f) := hsm.continuous_deriv (by simp)
  have hD : ContinuousOn D (Ioi 0) := (hfcont.continuousOn.pow 2).mul hGcont
  have hN : ContinuousOn N (Ioi 0) :=
    ((hαcont.continuousOn.mul (hfderiv.continuousOn.pow 2)).mul hGcont).div_const 2
  have hJ : ContinuousOn J (Ioi 0) := by
    dsimp only [J]
    refine ((hbcont.continuousOn.mul hGcont |>.mul (hfcont.continuousOn.pow 2)).add
      (hWcont.mul ((continuousOn_const.mul hfcont.continuousOn).mul hfderiv.continuousOn)) |>.div
        (continuousOn_const.mul continuous_id.continuousOn) (fun x hx => ?_)) |>.sub
      ((hWcont.mul (hfcont.continuousOn.pow 2)).div
        (continuousOn_const.mul (continuous_id.continuousOn.pow 2)) (fun x hx => ?_))
    · exact mul_ne_zero (by norm_num) (ne_of_gt (show 0 < x from hx))
    · exact mul_ne_zero (by norm_num) (pow_ne_zero _ (ne_of_gt (show 0 < x from hx)))
  have hF (x : ℝ) (hx : 0 < x) : HasDerivAt F (J x) x := by
    have hfdx : HasDerivAt f (deriv f x) x := (hfd x).hasDerivAt
    refine (((hW x hx).mul (hfdx.pow 2)).div
      ((hasDerivAt_id x).const_mul 4) (mul_ne_zero (by norm_num) hx.ne')).congr_deriv ?_
    simp only [J, id_eq, Pi.mul_apply, Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    field_simp [hx.ne']
  have hineq (x : ℝ) (hx : 0 < x) : D x / 8 + J x ≤ N x := by
    have hsquare : 0 ≤ W x * (deriv f x - f x / (4 * x)) ^ 2 := by
      apply mul_nonneg _ (sq_nonneg _)
      exact div_nonneg (mul_nonneg (hα x hx).le (hG x hx).le) (by norm_num)
    have hpot : 0 ≤ (x / 4 + 3 * ε ^ 2 / (32 * x)) * D x := by
      have hDx : 0 ≤ D x := mul_nonneg (sq_nonneg _) (hG x hx).le
      positivity
    have hidentity : N x - (D x / 8 + J x) =
        W x * (deriv f x - f x / (4 * x)) ^ 2 + (x / 4 + 3 * ε ^ 2 / (32 * x)) * D x := by
      dsimp [N, J, D, W, α, negativeLogistic, variance]
      field_simp [hx.ne']
      ring
    linarith
  obtain ⟨l, r, hl, hlr, hsub⟩ := support_interval hf hc hs
  have hInt : Icc l r ⊆ Ioi (0 : ℝ) := fun x hx => hl.trans_le hx.1
  have hzero (x : ℝ) (hx : x ∉ Ioo l r) : f x = 0 ∧ deriv f x = 0 := by
    have hfN : f =ᶠ[𝓝 x] 0 := by
      have hnx : x ∈ (tsupport f)ᶜ := fun h => hx (hsub h)
      filter_upwards [(isClosed_closure.isOpen_compl.mem_nhds hnx)] with y hy
      exact Function.notMem_support.mp (fun h => hy (subset_closure h))
    exact ⟨hfN.eq_of_nhds, by rw [hfN.deriv_eq]; simp⟩
  have hD_eq : (∫ x in Ioi 0, D x) = ∫ x in Ioc l r, D x :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Ioc_subset_Icc_self.trans hInt) (fun x hx => by
        simp [D, (hzero x (fun h => hx.2 ⟨h.1, h.2.le⟩)).1])
  have hN_eq : (∫ x in Ioi 0, N x) = ∫ x in Ioc l r, N x :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Ioc_subset_Icc_self.trans hInt) (fun x hx => by
        simp [N, (hzero x (fun h => hx.2 ⟨h.1, h.2.le⟩)).2])
  have hJ_int : IntervalIntegrable J volume l r := (hJ.mono hInt).intervalIntegrable_of_Icc hlr.le
  have hD_int : IntervalIntegrable D volume l r := (hD.mono hInt).intervalIntegrable_of_Icc hlr.le
  have hN_int : IntervalIntegrable N volume l r := (hN.mono hInt).intervalIntegrable_of_Icc hlr.le
  have hFlux : (∫ x in l..r, J x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hF x (hInt (by simpa [uIcc_of_le hlr.le] using hx))) hJ_int]
    simp [F, (hzero l (fun h => lt_irrefl l h.1)).1, (hzero r (fun h => lt_irrefl r h.2)).1]
  have henergy := intervalIntegral.integral_mono_on hlr.le (hD_int.div_const 8 |>.add hJ_int)
    hN_int (fun x hx => hineq x (hInt hx))
  rw [intervalIntegral.integral_add (hD_int.div_const 8) hJ_int, intervalIntegral.integral_div,
    hFlux, add_zero, intervalIntegral.integral_of_le hlr.le, intervalIntegral.integral_of_le hlr.le,
    ← hD_eq, ← hN_eq] at henergy
  have hmass : 0 < ∫ x in Ioi 0, D x := by
    rw [hD_eq]
    have hne : ∃ x, f x ≠ 0 := by
      by_contra! h
      exact hf (funext h)
    obtain ⟨x, hx⟩ := hne
    have hx' : x ∈ Ioo l r := hsub (subset_closure hx)
    have hx0 : 0 < D x := mul_pos (sq_pos_of_ne_zero hx) (hG x (hl.trans hx'.1))
    have hnear : ∀ᶠ y in 𝓝 x, y ∈ Ioo l r ∧ 0 < D y := by
      have hcx : ContinuousAt D x := hD.continuousAt (isOpen_Ioi.mem_nhds (hl.trans hx'.1))
      have hn : ∀ᶠ y in 𝓝 x, y ∈ Ioo l r := isOpen_Ioo.mem_nhds hx'
      exact hn.and (hcx.eventually (eventually_gt_nhds hx0))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
    have hball' : Metric.ball x δ ⊆ Function.support D ∩ Ioc l r := fun y hy => by
      obtain ⟨hy', hyD⟩ := hball hy
      exact ⟨hyD.ne', ⟨hy'.1, hy'.2.le⟩⟩
    have hae : 0 ≤ᵐ[volume.restrict (Ioc l r)] D := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
      exact mul_nonneg (sq_nonneg _) (hG y (hl.trans hy.1)).le
    apply (integral_pos_iff_support_of_nonneg_ae hae hD_int.1).2
    have hvol : 0 < volume (Metric.ball x δ) := by
      rw [Real.volume_ball]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    have hbvol : volume.restrict (Ioc l r) (Metric.ball x δ) = volume (Metric.ball x δ) := by
      rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr (fun y hy => (hball' hy).2)]
    rw [← hbvol] at hvol
    exact hvol.trans_le (measure_mono (fun y hy => (hball' hy).1))
  change 1 / 8 ≤ (∫ x in Ioi 0, N x) / (∫ x in Ioi 0, D x)
  exact (le_div_iff₀ hmass).2 (by linarith)

/-- The bottom of the killed Dirichlet form for the negative-invasion logistic example
is at least `1/8`, for every demographic intensity.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, §3.1 Dirichlet form](https://arxiv.org/abs/2207.08883v2).

The lower bound is derived here by passing the Rayleigh bound to the infimum over the core. -/
theorem negativeLogistic_principalRate_lower (ε : ℝ) :
    1 / 8 ≤ principalRate negativeLogistic ε := by
  unfold principalRate
  refine le_csInf ?_ ?_
  · have hn : Ioi (0 : ℝ) ∈ 𝓝 (1 : ℝ) := isOpen_Ioi.mem_nhds zero_lt_one
    obtain ⟨f, hs, hc, hsm, -, h1⟩ := exists_contDiff_tsupport_subset (n := ⊤) hn
    have hf : f ≠ 0 := by
      intro h
      rw [h] at h1
      exact zero_ne_one h1
    exact ⟨_, f, hf, hsm, hc, hs, rfl⟩
  · rintro _ ⟨f, hf, hsm, hc, hs, rfl⟩
    exact negativeLogistic_rayleigh_lower ε f hf hsm hc hs

/-- The principal extinction rate of the negative-invasion logistic example does not tend
to zero, despite arbitrarily small positive demographic noise.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, §2 logistic example and Theorem B](https://arxiv.org/abs/2207.08883v2).

This is a derived counterexample to the unconditional limit stated in the source, not a
claim made by the source. -/
theorem negativeLogistic_not_rate_tendsto_zero :
    ¬ Filter.Tendsto (principalRate negativeLogistic) (𝓝[>] 0) (𝓝 0) := by
  intro h
  have hb := ge_of_tendsto' h negativeLogistic_principalRate_lower
  norm_num at hb

end Domains.Biology.Ecology.DemographicNoise
