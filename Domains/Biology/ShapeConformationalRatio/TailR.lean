/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.TailL

/-! # The right tail of the Fisher integrand -/

@[expose] public section

open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ShapeConformationalRatio.Half

open Domains.Biology.ShapeConformationalRatio.GevCore Domains.Biology.ShapeConformationalRatio.Conv

theorem gg_pos_of_lt {z : ℝ} (h : -eE < z) : 0 < gg z := by
  have ht : 0 < xi0 / sg0 * z + (1 - xi0 * mu0 / sg0) := by
    have : xi0 / sg0 * z + (1 - xi0 * mu0 / sg0) = xi0 / sg0 * (z + eE) := by
      unfold eE; field_simp
    rw [this]
    have : (0 : ℝ) < xi0 / sg0 := by norm_num [xi0, sg0]
    nlinarith [mul_pos this (show 0 < z + eE by linarith)]
  obtain ⟨y, hy, rfl⟩ := exists_y_uf ht
  rw [gg_uf_eq_t hy]
  have := tf_pos hy
  have hs : (0 : ℝ) < sg0 := by norm_num [sg0]
  positivity

/- Score-type bounds for the density far to the right. -/
theorem psi_bounds {z : ℝ} (hz : 1 ≤ z) :
    |1 + z * (gg' z / gg z)| ≤ 1.32 ∧ |z * (gg' z / gg z)| ≤ 2.32 := by
  have hz0 : -eE < z := by have := eE_pos; linarith
  have hgp := gg_pos_of_lt hz0
  have ht : 0 < xi0 / sg0 * z + (1 - xi0 * mu0 / sg0) := by
    have : xi0 / sg0 * z + (1 - xi0 * mu0 / sg0) = xi0 / sg0 * (z + eE) := by
      unfold eE; field_simp
    rw [this]
    have : (0 : ℝ) < xi0 / sg0 := by norm_num [xi0, sg0]
    nlinarith [mul_pos this (show 0 < z + eE by linarith)]
  obtain ⟨y, hy, rfl⟩ := exists_y_uf ht
  have hty := tf_pos hy
  have hs : (0 : ℝ) < sg0 := by norm_num [sg0]
  have hx : (0 : ℝ) < xi0 := by norm_num [xi0]
  have hψ : gg' (uf y) / gg (uf y) = (y - 1 - xi0) / (sg0 * tf y) := by
    rw [gg'_uf hy]; field_simp
  rw [hψ]
  -- `y ≤ 1 + ξ`
  have hy1 : y ≤ 1 + xi0 := by
    by_contra hc
    have hy1 : 1 ≤ y := by norm_num [xi0] at hc ⊢; linarith
    have htf : tf y ≤ 1 := by
      unfold tf
      exact Real.rpow_le_one_of_one_le_of_nonpos hy1 (by norm_num [xi0])
    have hK : (0 : ℝ) ≤ sg0 / xi0 := by norm_num [sg0, xi0]
    have : uf y ≤ mu0 := by
      rw [uf_eq_tf]
      nlinarith [mul_le_mul_of_nonneg_left htf hK]
    norm_num [mu0] at this
    linarith
  have hKe : sg0 / xi0 * tf y = uf y + eE := by rw [uf_eq_tf]; unfold eE; ring
  have hr : uf y * ((y - 1 - xi0) / (sg0 * tf y)) =
      -((1 + xi0 - y) / xi0) * (uf y / (uf y + eE)) := by
    have hue : 0 < uf y + eE := by linarith
    have hsig : sg0 = xi0 * (sg0 / xi0) := by field_simp
    have : sg0 * tf y = xi0 * (uf y + eE) := by rw [← hKe, hsig]; ring
    rw [this]
    field_simp
    ring
  rw [hr]
  have hc0 : 0 ≤ (1 + xi0 - y) / xi0 := div_nonneg (by linarith) hx.le
  have hc1 : (1 + xi0 - y) / xi0 ≤ 2.3114 := by
    rw [div_le_iff₀ hx]; norm_num [xi0] ; linarith
  have hr0 : 0 ≤ uf y / (uf y + eE) := div_nonneg (by linarith) (by have := eE_pos; linarith)
  have hr1 : uf y / (uf y + eE) ≤ 1 := by
    rw [div_le_one (by have := eE_pos; linarith)]; have := eE_pos; linarith
  have hp0 : 0 ≤ (1 + xi0 - y) / xi0 * (uf y / (uf y + eE)) := mul_nonneg hc0 hr0
  have hp1 : (1 + xi0 - y) / xi0 * (uf y / (uf y + eE)) ≤ 2.3114 := by
    nlinarith
  constructor
  · rw [abs_le]; constructor <;> nlinarith
  · rw [abs_le]; constructor <;> nlinarith


theorem tendsto_Gc : Tendsto Gc atTop (𝓝 1) := by
  have h1 : Tendsto (fun W : ℝ => xi0 / sg0 * W + (1 - xi0 * mu0 / sg0)) atTop atTop := by
    refine tendsto_atTop_add_const_right _ _ ?_
    exact Tendsto.const_mul_atTop (by norm_num [xi0, sg0]) tendsto_id
  have h2 : Tendsto (fun W : ℝ => (xi0 / sg0 * W + (1 - xi0 * mu0 / sg0)) ^ (-(1 / xi0)))
      atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num [xi0] : 0 < 1 / xi0)).comp h1
  have h3 : Tendsto (fun W : ℝ => Real.exp (-((xi0 / sg0 * W + (1 - xi0 * mu0 / sg0)) ^
      (-(1 / xi0))))) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto (-(0 : ℝ))).comp h2.neg
    rw [neg_zero, Real.exp_zero] at h
    exact h
  refine h3.congr' ?_
  filter_upwards [h1.eventually_gt_atTop 0] with W hW
  unfold Gc gcdf
  rw [ite_eq_left hW]

theorem integral_gg_tail (X s : ℝ) :
    IntegrableOn (fun x => gg (2 * x - s)) (Set.Ioi X) ∧
      ∫ x in Set.Ioi X, gg (2 * x - s) = (1 - Gc (2 * X - s)) / 2 := by
  have hint : Integrable (fun x => gg (2 * x - s)) := by
    have := integrable_affine (integrable_gev (ξ := xi0) (σ := sg0) (μ := mu0) (by norm_num)
      (by norm_num) (by norm_num)) (α := 2) (by norm_num) (-s)
    refine this.congr (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [show (2 : ℝ) * x + -s = 2 * x - s by ring]; rfl
  refine ⟨hint.integrableOn, ?_⟩
  have hd : ∀ x ∈ Set.Ioi X, HasDerivAt (fun x => Gc (2 * x - s) / 2) (gg (2 * x - s)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => 2 * x - s) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).sub_const s
    exact (((hasDerivAt_Gc (2 * x - s)).comp x h1).div_const 2).congr_deriv (by ring)
  have hlim : Tendsto (fun x => Gc (2 * x - s) / 2) atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun x : ℝ => 2 * x - s) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop (by norm_num) tendsto_id)
    exact (tendsto_Gc.comp h1).div_const 2
  have hGcc : Continuous Gc := continuous_iff_continuousAt.2 fun W => (hasDerivAt_Gc W).continuousAt
  have hc : ContinuousWithinAt (fun x => Gc (2 * x - s) / 2) (Set.Ici X) X :=
    (((hGcc.comp (by fun_prop : Continuous fun x : ℝ => 2 * x - s)).div_const
        2).continuousAt).continuousWithinAt
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc hd hint.integrableOn hlim]
  ring


theorem sc_right_le {x s : ℝ} (hs : 0 ≤ s) (hz : 39 ≤ 2 * x - s) :
    sc xi0 sg0 mu0 (1 / 2) x s ≤ 8 * gg (2 * x - s) * (1.32 + 2.32 * s / 39) ^ 2 := by
  set z := 2 * x - s with hzdef
  have hg : 0 < gg z := gg_pos_of_lt (by have := eE_pos; linarith)
  obtain ⟨hb1, hb2⟩ := psi_bounds (z := z) (by linarith)
  have hsc : sc xi0 sg0 mu0 (1 / 2) x s =
      8 * (gg' z * (z - s) + gg z) ^ 2 / gg z := by
    unfold sc Hq' Hq
    rw [zf_eq]
    have : gev xi0 sg0 mu0 z = gg z := rfl
    have h' : gev' xi0 sg0 mu0 z = gg' z := rfl
    rw [this, h']
    field_simp
    ring
  rw [hsc]
  set ψ := gg' z / gg z with hψ
  have hN : gg' z * (z - s) + gg z = gg z * ((1 + z * ψ) - s * ψ) := by
    rw [hψ]; field_simp; ring
  have hsψ : |s * ψ| ≤ 2.32 * s / 39 := by
    have hzψ : |ψ| ≤ 2.32 / z := by
      have : |z * ψ| = z * |ψ| := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < z)]
      rw [le_div_iff₀ (by linarith)]
      nlinarith [hb2]
    calc |s * ψ| = s * |ψ| := by rw [abs_mul, abs_of_nonneg hs]
      _ ≤ s * (2.32 / z) := mul_le_mul_of_nonneg_left hzψ hs
      _ ≤ s * (2.32 / 39) := by
          apply mul_le_mul_of_nonneg_left _ hs
          exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hz
      _ = 2.32 * s / 39 := by ring
  have hbound : |(1 + z * ψ) - s * ψ| ≤ 1.32 + 2.32 * s / 39 := by
    calc _ ≤ |1 + z * ψ| + |s * ψ| := abs_sub _ _
      _ ≤ _ := add_le_add hb1 hsψ
  rw [hN]
  have hsq : ((1 + z * ψ) - s * ψ) ^ 2 ≤ (1.32 + 2.32 * s / 39) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hbound 2
  rw [div_le_iff₀ hg]
  calc 8 * (gg z * ((1 + z * ψ) - s * ψ)) ^ 2
      = 8 * gg z * gg z * ((1 + z * ψ) - s * ψ) ^ 2 := by ring
    _ ≤ 8 * gg z * gg z * (1.32 + 2.32 * s / 39) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring

end Domains.Biology.ShapeConformationalRatio.Half
