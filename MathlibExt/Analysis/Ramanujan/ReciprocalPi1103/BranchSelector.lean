/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.Legendre
public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.Specialization
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! # Selecting the small real CM branch at degree 29

The complementary period ratio is strictly decreasing. Coarse logarithmic bounds locate its
crossing with `√29` well enough to exclude the other positive roots in the diagonal Russell
equation. The modular polynomial identity for that analytic crossing is a separate input. -/

@[expose] public section

namespace Ramanujan1103.Selector
open Legendre14 Real Filter Set
open scoped Topology
noncomputable section
set_option maxRecDepth 4096

private lemma period_ge_one {x : ℝ} (h : x ∈ Ioo 0 1) : 1 ≤ F x := by
  have H := ps_summable a 1 abs_a_le (abs_lt_one_of_mem h)
  simpa [F, a_zero] using H.le_tsum 0 (fun n _ => mul_nonneg (a_nonneg n) (pow_nonneg h.1.le n))

private lemma ncoeff_mono : Monotone (fun n : ℕ => (n:ℝ) * a n) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := a_rec n
  have hr : (0:ℝ) < n + 1 := by positivity
  simp only [Nat.cast_succ]
  apply (le_of_mul_le_mul_right _ hr)
  nlinarith [a_nonneg n]

private lemma ncoeff_bounds (n : ℕ) : 3/16 ≤ ((n:ℝ) + 1) * a (n+1) ∧
    ((n:ℝ) + 1) * a (n+1) ≤ 1/4 := by
  constructor
  · have h := ncoeff_mono (show 1 ≤ n+1 by omega)
    have h1 : (1:ℝ) * a 1 = 3/16 := by norm_num [a]
    change ((1:ℕ):ℝ) * a 1 ≤ ((n+1:ℕ):ℝ) * a (n+1) at h
    rw [Nat.cast_one, Nat.cast_add_one, h1] at h
    exact h
  · have hh : ((n:ℝ) + 1)*a (n+1) ≤ 1/(Real.sqrt 2 * Real.pi) := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds tendsto_b
      filter_upwards [eventually_ge_atTop n] with k hk
      simpa only [Nat.cast_succ] using ncoeff_mono (Nat.succ_le_succ hk)
    apply le_trans hh
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have ht : (4:ℝ)/3 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
    nlinarith [Real.pi_gt_three, mul_pos (sub_pos.mpr ht) (sub_pos.mpr Real.pi_gt_three)]

private lemma boundsF {x : ℝ} (hx : x ∈ Ioo 0 1) :
    1 + 3/16 * (-Real.log (1-x)) ≤ F x ∧ F x ≤ 1 + 1/4 * (-Real.log (1-x)) := by
  have hx' := abs_lt_one_of_mem hx
  have ha := ps_summable a 1 abs_a_le hx'
  have hs : Summable (fun n : ℕ => a (n+1) * x^(n+1)) :=
    (summable_nat_add_iff (f := fun n : ℕ => a n * x^n) 1).2 ha
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one hx'
  have hL := hlog.mul_left (3/16)
  have hU := hlog.mul_left (1/4)
  have hk (n : ℕ) : (0:ℝ) < n+1 := by positivity
  have shift : F x = 1 + ∑' n : ℕ, a (n+1) * x^(n+1) := by
    rw [F, ha.tsum_eq_zero_add]; simp [a_zero]
  rw [shift, ← hL.tsum_eq, ← hU.tsum_eq]
  constructor <;> apply add_le_add_right
  · refine hL.summable.tsum_le_tsum (fun n => ?_) hs
    change 3 / 16 * (x ^ (n+1) / ((n:ℝ)+1)) ≤ a (n+1) * x^(n+1)
    have ht := (ncoeff_bounds n).1
    calc _ = ((3/16)/((n:ℝ)+1)) * x^(n+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ (hk n)).2 (by linarith)) (pow_nonneg hx.1.le _)
  · refine hs.tsum_le_tsum (fun n => ?_) hU.summable
    change a (n+1) * x^(n+1) ≤ 1 / 4 * (x ^ (n+1) / ((n:ℝ)+1))
    have ht := (ncoeff_bounds n).2
    calc _ ≤ ((1/4)/((n:ℝ)+1)) * x^(n+1) :=
          mul_le_mul_of_nonneg_right ((le_div_iff₀ (hk n)).2 (by linarith)) (pow_nonneg hx.1.le _)
      _ = _ := by ring

/-- The ratio of complementary to direct hypergeometric periods. -/
def ratio (x : ℝ) : ℝ := F (1-x) / F x

private lemma ratio_deriv {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt ratio (-(1/(Real.sqrt 2 * Real.pi)) / (x * (1-x) * (F x)^2)) x := by
  have hf := F_hasDerivAt (abs_lt_one_of_mem hx)
  have hg := F_hasDerivAt (abs_one_sub_lt_one_of_mem hx)
  have hf0 : F x ≠ 0 := by linarith [period_ge_one hx]
  have hw := legendre_relation hx.1 hx.2
  rw [hf.deriv, hg.deriv] at hw
  have h := (hg.comp x ((hasDerivAt_id x).const_sub 1)).div hf hf0
  change HasDerivAt ratio ((F1 (1 - x) * (-1) * F x - F (1-x) * F1 x) / F x^2) x at h
  convert h using 1
  have hxx : x * (1-x) ≠ 0 := mul_ne_zero hx.1.ne' (by linarith [hx.2])
  rw [← hw]
  have hcancel (v : ℝ) : -(x * (1-x) * v) / (x * (1-x)) = -v := by
    apply (div_eq_iff hxx).2; ring
  rw [← div_div, hcancel]; ring

/-- The first term gives a uniform lower bound for the positive period. -/
theorem one_le_period {x : ℝ} (hx : x ∈ Ioo 0 1) : 1 ≤ F x := period_ge_one hx

/-- Derivative of the period ratio, including its normalization by π. -/
theorem ratio_hasDerivAt {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt ratio (-(1/(Real.sqrt 2 * Real.pi)) / (x * (1-x) * (F x)^2)) x := ratio_deriv hx

theorem ratio_strictAnti : StrictAntiOn ratio (Ioo 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
  · exact fun x hx => (ratio_deriv hx).continuousAt.continuousWithinAt
  · intro x hx
    have hi := interior_subset hx
    have hpos : 0 < F x := by linarith [period_ge_one hi]
    rw [(ratio_deriv hi).deriv]
    have h₁ := hi.1
    have h₂ : 0 < 1-x := by linarith [hi.2]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)

def endpoint (k : ℕ) : ℝ := ((2:ℝ)^k)⁻¹

private lemma log_endpoint (k : ℕ) : -Real.log (endpoint k) = k * Real.log 2 := by
  simp [endpoint, Real.log_pow]

private lemma complementary_bounds {x : ℝ} (hx : x ∈ Ioo 0 1) :
    1 + 3/16 * (-Real.log x) ≤ F (1-x) ∧ F (1-x) ≤ 1+1/4*(-Real.log x) := by
  have hr : 1-x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  simpa using boundsF hr

private lemma endpoint_comparison : ratio (endpoint 64) > Real.sqrt 29 ∧
    ratio (endpoint 24) < Real.sqrt 29 := by
  have h64 : endpoint 64 ∈ Ioo (0:ℝ) 1 := by norm_num [endpoint, mem_Ioo]
  have h24 : endpoint 24 ∈ Ioo (0:ℝ) 1 := by norm_num [endpoint, mem_Ioo]
  have H := (complementary_bounds h64).1
  have G := (complementary_bounds h24).2
  rw [log_endpoint] at H G
  have s0 := Real.sqrt_nonneg 29
  have s2 := Real.sq_sqrt (show (0:ℝ) ≤ 29 by norm_num)
  have sL : (53:ℝ)/10 < Real.sqrt 29 := by nlinarith
  have sU : Real.sqrt 29 < 6 := by nlinarith
  have H64 := (boundsF h64).2
  have log_lb : Real.log (1/2) ≤ Real.log (1-endpoint 64) := Real.log_le_log (by norm_num)
    (by norm_num [endpoint])
  rw [one_div, Real.log_inv] at log_lb
  have f64 : F (endpoint 64) < 5/4 := by linarith [Real.log_two_lt_d9]
  constructor
  · rw [ratio, gt_iff_lt, lt_div_iff₀ (by linarith [period_ge_one h64])]
    have hb := mul_lt_mul_of_pos_right sU (show 0 < F (endpoint 64) by linarith [period_ge_one h64])
    linarith [Real.log_two_gt_d9]
  · rw [ratio, div_lt_iff₀ (by linarith [period_ge_one h24])]
    have hb := mul_le_mul_of_nonneg_left (period_ge_one h24) s0
    linarith [Real.log_two_lt_d9]

/-- The complementary period ratio equals `√29` at exactly one point in `(0,1)`;
that point lies between `2⁻⁶⁴` and `2⁻²⁴`. -/
theorem existsUnique_degree29_point : ∃ x ∈ Icc (endpoint 64) (endpoint 24),
    ratio x = Real.sqrt 29 ∧ ∀ y ∈ Ioo 0 1, ratio y = Real.sqrt 29 → y = x := by
  have h64 : 0 < endpoint 64 := by norm_num [endpoint]
  have h24 : endpoint 24 < 1 := by norm_num [endpoint]
  have hh : endpoint 64 ≤ endpoint 24 := by norm_num [endpoint]
  have hsub : Icc (endpoint 64) (endpoint 24) ⊆ Ioo (0:ℝ) 1 :=
    fun _ h => ⟨h64.trans_le h.1, h.2.trans_lt h24⟩
  have hc : ContinuousOn ratio (Icc (endpoint 64) (endpoint 24)) :=
    fun x hx => (ratio_deriv (hsub hx)).continuousAt.continuousWithinAt
  obtain ⟨x,hx,heq⟩ := intermediate_value_Icc' hh hc
    (show Real.sqrt 29 ∈ Icc _ _ from ⟨endpoint_comparison.2.le, endpoint_comparison.1.le⟩)
  exact ⟨x,hx,heq,fun y hy he => ratio_strictAnti.injOn hy (hsub hx) (he.trans heq.symm)⟩

/-- The diagonal factorization from Guillera, equation in §4. -/
def diagonal (u : ℝ) : ℝ :=
  (19602*u-1) * (198*u+1)^2 * (6*u+1)^2 * (12996*u^2-3300*u+1)^2 *
    (8664*u^3+13164*u^2+12882*u+1)^2

private theorem small_diagonal_root {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1/4096) (hP : diagonal u = 0) :
    u = 1/19602 := by
  have hq : 0 < 12996*u^2-3300*u+1 := by nlinarith [sq_nonneg u]
  have hc : 0 < 8664*u^3+13164*u^2+12882*u+1 := by positivity
  have h198 : 0 < 198*u+1 := by positivity
  have h6 : 0 < 6*u+1 := by positivity
  simp [diagonal,hq.ne',hc.ne',h198.ne',h6.ne'] at hP
  linarith

/-- Once the degree-29 modular polynomial holds on the analytic CM locus, its diagonal equation
forces the *small* root to be the explicit radical in Ramanujan's formula. -/
theorem analytic_point_eq_alpha_of_diagonal
    (hmod : ∀ x ∈ Ioo (0:ℝ) 1, ratio x = Real.sqrt 29 → diagonal (Real.sqrt (x*(1-x))) = 0) :
    ratio alpha = Real.sqrt 29 := by
  obtain ⟨x,hx,he,_⟩ := existsUnique_degree29_point
  have H : x ∈ Ioo (0:ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num [endpoint]) hx.1,
    lt_of_le_of_lt hx.2 (by norm_num [endpoint])⟩
  have hxsmall : x ≤ (1/4096:ℝ)^2 := hx.2.trans_eq (by norm_num [endpoint])
  have hxx : 0 ≤ x*(1-x) := mul_nonneg H.1.le (by linarith [H.2])
  have hsq := Real.sq_sqrt hxx
  have hu : Real.sqrt (x*(1-x)) ≤ 1/4096 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by norm_num, by nlinarith [sq_nonneg x]⟩
  have huv := small_diagonal_root (Real.sqrt_nonneg _) hu (hmod x H he)
  rw [huv] at hsq
  have Hx : (1/2 - x)^2 = (910*Real.sqrt 29/9801)^2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 29 by norm_num)]
  have hpos : 0 ≤ 1/2-x := by nlinarith
  have hx0 := (sq_eq_sq_iff_abs_eq_abs _ _).1 Hx
  rw [abs_of_nonneg hpos, abs_of_nonneg (by positivity)] at hx0
  have hxa : x = alpha := by unfold alpha; linarith
  rwa [← hxa]

private lemma F_analytic {x : ℝ} (h : x ∈ Ioo 0 1) : AnalyticAt ℝ F x := by
  rw [F_eq_ordinaryHypergeometric]
  let p := ordinaryHypergeometricSeries ℝ (1/4 : ℝ) (3/4) 1
  have hrad : p.radius = 1 := ordinaryHypergeometricSeries_radius_eq_one _ _ _ _ (by
    intro n; have := Nat.cast_nonneg (α := ℝ) n; constructor <;> first | constructor <;> linarith | linarith)
  apply p.analyticOnNhd x
  rw [hrad, Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_of_pos h.1]
  simpa using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h.1.le).2 h.2

private lemma ratio_analytic {x : ℝ} (h : x ∈ Ioo 0 1) : AnalyticAt ℝ ratio x := by
  have hh : 1-x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [h.2], by linarith [h.1]⟩
  exact ((F_analytic hh).comp (analyticAt_const.sub analyticAt_id)).div (F_analytic h)
    (by linarith [period_ge_one h])

private lemma ratio_nonzero_deriv {x : ℝ} (h : x ∈ Ioo 0 1) : deriv ratio x ≠ 0 := by
  rw [(ratio_deriv h).deriv]
  have h0 : 0 < F x := by linarith [period_ge_one h]
  have h1 := h.1
  have h2 : 0 < 1 - x := by linarith [h.2]
  exact div_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)

/-- There is an actual real-analytic degree-29 branch in period-ratio coordinates. Its
identification with a particular algebraic modular equation is not part of this assertion. -/
theorem analytic_degree29_germ {x : ℝ} (hx : x ∈ Ioo 0 1) (hCM : ratio x = Real.sqrt 29) :
    ∃ B : ℝ → ℝ, AnalyticAt ℝ B x ∧ B x = 1-x ∧
      (fun t => ratio (B t)) =ᶠ[𝓝 x] (fun t => ratio t / 29) := by
  let y := 1-x
  have hy : y ∈ Ioo (0:ℝ) 1 := ⟨by dsimp [y]; linarith [hx.2], by dsimp [y]; linarith [hx.1]⟩
  have hrc : ratio y = ratio x / 29 := by
    have H : ratio y = (ratio x)⁻¹ := by simp [ratio,y]
    rw [H,hCM]
    have Hsq := Real.sq_sqrt (show (0:ℝ) ≤ 29 by norm_num)
    field_simp; nlinarith
  let h := (ratio_analytic hy).hasStrictDerivAt
  let inv := h.localInverse ratio (deriv ratio y) y (ratio_nonzero_deriv hy)
  let scale := fun t => ratio t / 29
  have hscale : AnalyticAt ℝ scale x := (ratio_analytic hx).div_const
  have hbase : scale x = ratio y := hrc.symm
  have hinv : AnalyticAt ℝ inv (ratio y) := (ratio_analytic hy).analyticAt_localInverse (ratio_nonzero_deriv hy)
  have hl : ∀ᶠ t in 𝓝 y, inv (ratio t) = t := h.eventually_left_inverse (ratio_nonzero_deriv hy)
  have hr : ∀ᶠ v in 𝓝 (ratio y), ratio (inv v) = v := h.eventually_right_inverse (ratio_nonzero_deriv hy)
  have hlim : Tendsto scale (𝓝 x) (𝓝 (ratio y)) := hbase ▸ hscale.continuousAt
  exact ⟨fun t => inv (scale t), (hbase ▸ hinv).comp hscale,
    by change inv (scale x) = y; rw [hbase]; exact hl.self_of_nhds, hlim.eventually hr⟩

/-- The ratio of periods parametrizes the full positive real axis. -/
theorem ratio_surjective_pos {v : ℝ} (hv : 0 < v) : ∃ x ∈ Ioo (0:ℝ) 1, ratio x = v := by
  obtain ⟨n,hn⟩ := exists_nat_gt (32*(v+v⁻¹+1))
  let e := endpoint (n+1)
  have he0 : 0 < e := by dsimp [e,endpoint]; positivity
  have hehalf : e ≤ 1/2 := by
    dsimp [e,endpoint]; rw [← one_div,one_div_le_one_div (by norm_num) (by positivity)]
    rw [pow_succ]; have := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := n); linarith
  have he1 : e < 1 := by linarith
  have he : e ∈ Ioo (0:ℝ) 1 := ⟨he0,he1⟩
  have h1e : 1-e ∈ Ioo (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have H := (complementary_bounds he).1
  change 1 + 3/16 * (-Real.log (endpoint (n+1))) ≤ _ at H
  rw [log_endpoint,Nat.cast_succ] at H
  have hd := (boundsF he).2
  have hlog := Real.log_le_log (show (0:ℝ) < 1/2 by norm_num) (show 1/2 ≤ 1-e by linarith)
  rw [one_div,Real.log_inv] at hlog
  have hb : F e ≤ 2 := by linarith [Real.log_two_lt_d9]
  have hf : 0 < F e := by linarith [period_ge_one he]
  have hn' : (↑n+1:ℝ) * (1/2) ≤ (↑n+1:ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (by positivity)
  have hV : max v v⁻¹ < ratio e := by
    rw [max_lt_iff]; constructor <;> rw [ratio,lt_div_iff₀ hf]
    · nlinarith [mul_le_mul_of_nonneg_left hb hv.le, inv_pos.mpr hv]
    · nlinarith [mul_le_mul_of_nonneg_left hb (inv_pos.mpr hv).le]
  have hEE : ratio (1-e) = (ratio e)⁻¹ := by simp [ratio]
  have hends : ratio (1-e) < v := by
    rw [hEE,inv_lt_comm₀ (lt_trans hv ((le_max_left v v⁻¹).trans_lt hV)) hv]
    exact (le_max_right v v⁻¹).trans_lt hV
  have hsub : Icc e (1-e) ⊆ Ioo (0:ℝ) 1 := fun t h => ⟨he0.trans_le h.1, h.2.trans_lt h1e.2⟩
  have hc : ContinuousOn ratio (Icc e (1-e)) := fun t ht =>
    (ratio_deriv (hsub ht)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,hval⟩ := intermediate_value_Icc' (show e ≤ 1-e by linarith) hc
    (show v ∈ Icc _ _ from ⟨hends.le,((le_max_left v v⁻¹).trans_lt hV).le⟩)
  exact ⟨t,hsub ht,hval⟩

/-- The unique branch `T(B(x))=T(x)/29`, in positive real period coordinates. -/
def degree29Map (x : ℝ) : ℝ := if h : x ∈ Ioo (0:ℝ) 1 then
    Classical.choose (ratio_surjective_pos (v := ratio x / 29) (by
      have hh : 1-x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [h.2],by linarith [h.1]⟩
      have h0 : 0 < F x := by linarith [period_ge_one h]
      have h1 : 0 < F (1-x) := by linarith [period_ge_one hh]
      dsimp [ratio]; positivity))
  else 0

theorem degree29Map_spec {x : ℝ} (h : x ∈ Ioo 0 1) :
    degree29Map x ∈ Ioo 0 1 ∧ ratio (degree29Map x) = ratio x / 29 := by
  have hv : 0 < ratio x / 29 := by
    have hh : 1-x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [h.2],by linarith [h.1]⟩
    have h0 : 0 < F x := by linarith [period_ge_one h]
    have h1 : 0 < F (1-x) := by linarith [period_ge_one hh]
    dsimp [ratio]; positivity
  simpa only [degree29Map, dite_eq_left h] using Classical.choose_spec (ratio_surjective_pos hv)

theorem degree29Map_analytic {x : ℝ} (h : x ∈ Ioo 0 1) : AnalyticAt ℝ degree29Map x := by
  let y := degree29Map x
  have ⟨hy,hm⟩ := degree29Map_spec h
  let hin := (ratio_analytic hy).hasStrictDerivAt
  let g := hin.localInverse ratio (deriv ratio y) y (ratio_nonzero_deriv hy)
  let S := fun t => ratio t/29
  have hs : AnalyticAt ℝ S x := (ratio_analytic h).div_const
  have hbase : S x = ratio y := hm.symm
  have hg : AnalyticAt ℝ g (ratio y) := (ratio_analytic hy).analyticAt_localInverse (ratio_nonzero_deriv hy)
  have hA : AnalyticAt ℝ (g ∘ S) x := ((hbase ▸ hg) : AnalyticAt ℝ g (S x)).comp hs
  have hl := hin.eventually_left_inverse (ratio_nonzero_deriv hy)
  have hr : ∀ᶠ t in 𝓝 (ratio y), ratio (g t) = t := hin.eventually_right_inverse (ratio_nonzero_deriv hy)
  have hvalue : (g ∘ S) x = y := by change g (S x) = y; rw [hbase]; exact hl.self_of_nhds
  have hu := hA.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (hvalue ▸ hy : (g ∘ S) x ∈ Ioo 0 1))
  have hlim : Tendsto S (𝓝 x) (𝓝 (ratio y)) := hbase ▸ hs.continuousAt
  apply hA.congr
  filter_upwards [isOpen_Ioo.mem_nhds h,hu,hlim.eventually hr] with t ht hu hr
  exact ratio_strictAnti.injOn hu (degree29Map_spec ht).1 (hr.trans (degree29Map_spec ht).2.symm)

private lemma sqrt_analytic {v : ℝ} (hv : 0 < v) : AnalyticAt ℝ Real.sqrt v := by
  let s := Real.sqrt v
  have hs : 0 < s := Real.sqrt_pos.mpr hv
  have he : s^2 = v := Real.sq_sqrt hv.le
  have hA : AnalyticAt ℝ (fun t : ℝ => t^2) s := analyticAt_id.pow 2
  have hD : deriv (fun t : ℝ => t^2) s ≠ 0 := by rw [(hasDerivAt_pow 2 s).deriv]; positivity
  rw [← he]
  apply (analyticAt_comp_iff_of_deriv_ne_zero hA hD).mp
  apply (analyticAt_id (𝕜 := ℝ) (z := s)).congr
  filter_upwards [lt_mem_nhds hs] with t ht
  exact (Real.sqrt_sq ht.le).symm

/-- Continuation from any open subinterval to the whole real branch. It suffices to certify the
Russell polynomial on a single open piece, for example by a convergent cusp expansion. -/
theorem continue_modular_equation {P : ℝ → ℝ → ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo 0 1)
    (hP : ∀ z : ℝ × ℝ, AnalyticAt ℝ (fun w : ℝ × ℝ => P w.1 w.2) z)
    (he : ∀ᶠ x in 𝓝 x₀, P (Real.sqrt (x*degree29Map x))
      (Real.sqrt ((1-x)*(1-degree29Map x))) = 0) :
    ∀ x ∈ Ioo (0:ℝ) 1, P (Real.sqrt (x*degree29Map x))
      (Real.sqrt ((1-x)*(1-degree29Map x))) = 0 := by
  let U := fun x => Real.sqrt (x*degree29Map x)
  let V := fun x => Real.sqrt ((1-x)*(1-degree29Map x))
  have H : AnalyticOnNhd ℝ (fun t => P (U t) (V t)) (Ioo 0 1) := by
    intro x hx
    have hy := (degree29Map_spec hx).1
    have h1 := hx.1
    have h2 := hy.1
    have h3 : 0 < 1-x := by linarith [hx.2]
    have h4 : 0 < 1-degree29Map x := by linarith [hy.2]
    have hb := degree29Map_analytic hx
    have hu : AnalyticAt ℝ U x := (sqrt_analytic (by positivity)).comp (analyticAt_id.mul hb)
    have hv : AnalyticAt ℝ V x := (sqrt_analytic (by positivity)).comp
      ((analyticAt_const.sub analyticAt_id).mul (analyticAt_const.sub hb))
    exact AnalyticAt.comp (f := fun t => (U t,V t)) (hP (U x,V x)) (hu.prod hv)
  exact H.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Ioo hx₀ he

/-- The two arguments are complementary at the CM point. -/
theorem degree29Map_complement {x : ℝ} (h : x ∈ Ioo 0 1) (he : ratio x = Real.sqrt 29) :
    degree29Map x = 1-x := by
  have hy : 1-x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [h.2],by linarith [h.1]⟩
  apply ratio_strictAnti.injOn (degree29Map_spec h).1 hy
  have hcomp : ratio (1-x) = (ratio x)⁻¹ := by simp [ratio]
  rw [(degree29Map_spec h).2,hcomp,he]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 29 by norm_num)
  field_simp; nlinarith

/-- On the canonical degree-29 branch the derivative at a complementary point is one. -/
theorem degree29Map_deriv_cm {x : ℝ} (hx : x ∈ Ioo 0 1) (hcm : ratio x = Real.sqrt 29) :
    HasDerivAt degree29Map 1 x := by
  let D := deriv degree29Map x
  have h := (degree29Map_analytic hx).differentiableAt.hasDerivAt
  have hc := degree29Map_complement hx hcm
  have hy := (degree29Map_spec hx).1
  have hT : (fun t => ratio (degree29Map t)) =ᶠ[𝓝 x] (fun t => ratio t / 29) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht; exact (degree29Map_spec ht).2
  have hJ := (((ratio_deriv hy).comp x h).congr_of_eventuallyEq hT.symm).unique ((ratio_deriv hx).div_const 29)
  have f0 : F x ≠ 0 := by linarith [period_ge_one hx]
  have f1 : F (1-x) = Real.sqrt 29 * F x := (div_eq_iff f0).1 hcm
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1-x ≠ 0 := by linarith [hx.2]
  rw [hc,sub_sub_cancel,f1,mul_pow,Real.sq_sqrt (show (0:ℝ) ≤ 29 by norm_num)] at hJ
  have hn : deriv degree29Map x = 1 := by field_simp at hJ; linarith
  exact hn ▸ h

end
end Ramanujan1103.Selector
