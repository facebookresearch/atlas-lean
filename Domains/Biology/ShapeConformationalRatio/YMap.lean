/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.Half

/-! # The `y`-coordinate of the GEV core

If `y = t ^ (-1/ξ)` (the exponential variable behind the GEV), then `t = y ^ (-ξ)` and
`g (u y) * u' y = - exp (-y)`.  Panel integrals of `e^{λ W} g` become integrals of a convex
function of `y`.
-/

@[expose] public section

open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ShapeConformationalRatio.Half

open Domains.Biology.ShapeConformationalRatio.GevCore
open Domains.Biology.ShapeConformationalRatio.Conv

/- The inverse of `W ↦ t ^ (-1/ξ)`: `W = μ + (σ/ξ) (y ^ (-ξ) - 1)`. -/
def uf (y : ℝ) : ℝ := mu0 + sg0 / xi0 * (y ^ (-xi0) - 1)

theorem hasDerivAt_uf {y : ℝ} (hy : 0 < y) :
    HasDerivAt uf (-(sg0 * y ^ (-xi0 - 1))) y := by
  have h := (Real.hasDerivAt_rpow_const (x := y) (p := -xi0) (Or.inl hy.ne')).sub_const 1
  have h2 := (h.const_mul (sg0 / xi0)).const_add mu0
  refine h2.congr_deriv ?_
  field_simp

theorem gg_uf {y : ℝ} (hy : 0 < y) : gg (uf y) = y ^ (1 + xi0) * Real.exp (-y) / sg0 := by
  have hτ : xi0 / sg0 * uf y + (1 - xi0 * mu0 / sg0) = y ^ (-xi0) := by
    unfold uf; field_simp; ring
  have hp : 0 < y ^ (-xi0) := Real.rpow_pos_of_pos hy _
  unfold gg gev
  rw [hτ]
  unfold gc
  rw [ite_eq_left hp]
  have : (y ^ (-xi0)) ^ (-(1 / xi0)) = y := by
    rw [← Real.rpow_mul hy.le]
    have : -xi0 * -(1 / xi0) = 1 := by field_simp
    rw [this, Real.rpow_one]
  rw [this]
  field_simp


/- The integrand `exp (-y + λ u y)` of the panel integral. -/
def Hf (y : ℝ) : ℝ := Real.exp (-y + lam0 * uf y)

/- `e^{λ W} A(W)` as a function of `y`. -/
def Phi (y : ℝ) : ℝ := Real.exp (lam0 * uf y) * Aw (uf y)

theorem uf_deriv_mul_gg {y : ℝ} (hy : 0 < y) :
    gg (uf y) * (-(sg0 * y ^ (-xi0 - 1))) = -Real.exp (-y) := by
  rw [gg_uf hy]
  have : y ^ (1 + xi0) * y ^ (-xi0 - 1) = 1 := by
    rw [← Real.rpow_add hy]; norm_num
  calc y ^ (1 + xi0) * Real.exp (-y) / sg0 * -(sg0 * y ^ (-xi0 - 1)) =
      -((y ^ (1 + xi0) * y ^ (-xi0 - 1)) * Real.exp (-y)) := by field_simp
    _ = -Real.exp (-y) := by rw [this]; ring

theorem hasDerivAt_Phi {y : ℝ} (hy : 0 < y) : HasDerivAt Phi (-(lam0 * Hf y)) y := by
  have hu := hasDerivAt_uf hy
  have hE := (hu.const_mul lam0).exp
  have hA := (hasDerivAt_Aw (uf y)).comp y hu
  have h := hE.mul hA
  refine h.congr_deriv ?_
  unfold Hf
  have e1 : Real.exp (-y + lam0 * uf y) = Real.exp (-y) * Real.exp (lam0 * uf y) := by
    rw [Real.exp_add]
  have key := uf_deriv_mul_gg hy
  rw [e1]
  simp only [Function.comp]
  calc _ = lam0 * Real.exp (lam0 * uf y) * (gg (uf y) * (-(sg0 * y ^ (-xi0 - 1)))) := by ring
    _ = _ := by rw [key]; ring

theorem continuousAt_Hf {y : ℝ} (hy : 0 < y) : ContinuousAt Hf y := by
  have hu := (hasDerivAt_uf hy).continuousAt
  unfold Hf
  exact Real.continuous_exp.continuousAt.comp ((continuousAt_id.neg).add (hu.const_mul lam0))

/- The panel identity: `e^{λ b} A(b) - e^{λ a} A(a) = λ ∫ H` for `a = u(y_a) ≤ b = u(y_b)`. -/
theorem panel_identity {yb ya : ℝ} (hyb : 0 < yb) (hba : yb ≤ ya) :
    Phi yb - Phi ya = lam0 * ∫ y in yb..ya, Hf y := by
  have hmem : ∀ y ∈ Set.uIcc yb ya, 0 < y := fun y hy => by
    rw [Set.uIcc_of_le hba] at hy; exact lt_of_lt_of_le hyb hy.1
  have hint : IntervalIntegrable (fun y => -(lam0 * Hf y)) volume yb ya := by
    refine ContinuousOn.intervalIntegrable fun y hy => ?_
    exact ((continuousAt_Hf (hmem y hy)).const_mul lam0).neg.continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy => hasDerivAt_Phi (hmem y hy)) hint
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at h
  linarith


theorem rpow_neg_convex_comb {y1 y2 a b : ℝ} (h1 : 0 < y1) (h2 : 0 < y2) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * y1 + b * y2) ^ (-xi0) ≤ a * y1 ^ (-xi0) + b * y2 ^ (-xi0) := by
  have hm : 0 < a * y1 + b * y2 := by
    rcases ha.eq_or_lt with h | h
    · have : b = 1 := by linarith
      rw [← h, this]; simpa using h2
    · nlinarith [mul_pos h h1, mul_nonneg hb h2.le]
  have hlog : a * Real.log y1 + b * Real.log y2 ≤ Real.log (a * y1 + b * y2) := by
    have := (strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 h1) (Set.mem_Ioi.2 h2) ha hb hab)
    simpa using this
  rw [Real.rpow_def_of_pos hm, Real.rpow_def_of_pos h1, Real.rpow_def_of_pos h2]
  have hx : Real.log (a * y1 + b * y2) * -xi0 ≤
      a * (Real.log y1 * -xi0) + b * (Real.log y2 * -xi0) := by
    have := mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ xi0)
    nlinarith
  calc Real.exp (Real.log (a * y1 + b * y2) * -xi0)
      ≤ Real.exp (a * (Real.log y1 * -xi0) + b * (Real.log y2 * -xi0)) := Real.exp_le_exp.2 hx
    _ ≤ a * Real.exp (Real.log y1 * -xi0) + b * Real.exp (Real.log y2 * -xi0) := by
        have := convexOn_exp.2 (Set.mem_univ (Real.log y1 * -xi0)) (Set.mem_univ (Real.log y2 *
            -xi0))
          ha hb hab
        simpa using this

theorem Hf_convex_comb {y1 y2 a b : ℝ} (h1 : 0 < y1) (h2 : 0 < y2) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    Hf (a * y1 + b * y2) ≤ a * Hf y1 + b * Hf y2 := by
  have hc := rpow_neg_convex_comb h1 h2 ha hb hab
  have hb' : b = 1 - a := by linarith
  have hx : -(a * y1 + b * y2) + lam0 * uf (a * y1 + b * y2) ≤
      a * (-y1 + lam0 * uf y1) + b * (-y2 + lam0 * uf y2) := by
    unfold uf
    have hk : 0 ≤ lam0 * (sg0 / xi0) := by norm_num
    have := mul_le_mul_of_nonneg_left hc hk
    subst hb'
    nlinarith
  unfold Hf
  calc Real.exp (-(a * y1 + b * y2) + lam0 * uf (a * y1 + b * y2))
      ≤ Real.exp (a * (-y1 + lam0 * uf y1) + b * (-y2 + lam0 * uf y2)) := Real.exp_le_exp.2 hx
    _ ≤ a * Real.exp (-y1 + lam0 * uf y1) + b * Real.exp (-y2 + lam0 * uf y2) := by
        have := convexOn_exp.2 (Set.mem_univ (-y1 + lam0 * uf y1)) (Set.mem_univ (-y2 + lam0 * uf
            y2))
          ha hb hab
        simpa using this


/- The `y`-derivative of the exponent of `Hf`. -/
def dphi (c : ℝ) : ℝ := -1 - lam0 * sg0 * c ^ (-xi0 - 1)

theorem rpow_neg_tangent {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    c ^ (-xi0) - xi0 * c ^ (-xi0 - 1) * (y - c) ≤ y ^ (-xi0) := by
  have hq : 0 < y / c := div_pos hy hc
  have h1 : 1 - xi0 * (y / c - 1) ≤ (y / c) ^ (-xi0) := by
    rw [Real.rpow_def_of_pos hq]
    have a := Real.add_one_le_exp (Real.log (y / c) * -xi0)
    have b := Real.log_le_sub_one_of_pos hq
    nlinarith [mul_le_mul_of_nonneg_left b (by norm_num : (0 : ℝ) ≤ xi0)]
  have h2 : y ^ (-xi0) = c ^ (-xi0) * (y / c) ^ (-xi0) := by
    rw [← Real.mul_rpow hc.le hq.le]; congr 1; field_simp
  have h3 : c ^ (-xi0 - 1) = c ^ (-xi0) / c := by
    rw [Real.rpow_sub hc, Real.rpow_one]
  have hcp : 0 < c ^ (-xi0) := Real.rpow_pos_of_pos hc _
  rw [h2, h3]
  have := mul_le_mul_of_nonneg_left h1 hcp.le
  have e : c ^ (-xi0) - xi0 * (c ^ (-xi0) / c) * (y - c) =
      c ^ (-xi0) * (1 - xi0 * (y / c - 1)) := by field_simp
  rw [e]; exact this

theorem Hf_tangent {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    Hf c * (1 + dphi c * (y - c)) ≤ Hf y := by
  have ht := rpow_neg_tangent hc hy
  have hx : dphi c * (y - c) ≤ (-y + lam0 * uf y) - (-c + lam0 * uf c) := by
    unfold dphi uf
    have := mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ lam0 * (sg0 / xi0))
    have e : lam0 * (sg0 / xi0) * (xi0 * c ^ (-xi0 - 1) * (y - c)) =
        lam0 * sg0 * c ^ (-xi0 - 1) * (y - c) := by field_simp
    nlinarith [e]
  have hH : Hf y = Hf c * Real.exp ((-y + lam0 * uf y) - (-c + lam0 * uf c)) := by
    unfold Hf; rw [← Real.exp_add]; congr 1; ring
  have hpos : 0 < Hf c := Real.exp_pos _
  rw [hH]
  have := Real.add_one_le_exp ((-y + lam0 * uf y) - (-c + lam0 * uf c))
  nlinarith [mul_le_mul_of_nonneg_left (show 1 + dphi c * (y - c) ≤
    Real.exp ((-y + lam0 * uf y) - (-c + lam0 * uf c)) by linarith) hpos.le]


theorem integral_affine_interval (a b p q : ℝ) :
    ∫ y in a..b, (p + q * y) = p * (b - a) + q * ((b ^ 2 - a ^ 2) / 2) := by
  have h1 : IntervalIntegrable (fun _ : ℝ => p) volume a b := by simp
  have h2 : IntervalIntegrable (fun y : ℝ => q * y) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul]
  simp [integral_id]
  ring

theorem intervalIntegrable_Hf {yb ya : ℝ} (hyb : 0 < yb) (hba : yb ≤ ya) :
    IntervalIntegrable Hf volume yb ya := by
  refine ContinuousOn.intervalIntegrable fun y hy => ?_
  rw [Set.uIcc_of_le hba] at hy
  exact (continuousAt_Hf (lt_of_lt_of_le hyb hy.1)).continuousWithinAt

theorem integral_Hf_le {yb ya : ℝ} (hyb : 0 < yb) (hba : yb ≤ ya) :
    ∫ y in yb..ya, Hf y ≤ (ya - yb) * (Hf yb + Hf ya) / 2 := by
  rcases hba.eq_or_lt with h | h
  · subst h; simp
  have hδ : 0 < ya - yb := sub_pos.2 h
  have hg : IntervalIntegrable
      (fun y : ℝ => (Hf yb - (Hf ya - Hf yb) / (ya - yb) * yb) +
        (Hf ya - Hf yb) / (ya - yb) * y) volume yb ya :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hba (intervalIntegrable_Hf hyb hba) hg
    (fun y hy => by
      have hy0 : 0 < y := lt_of_lt_of_le hyb hy.1
      have := Hf_convex_comb (a := (ya - y) / (ya - yb)) (b := (y - yb) / (ya - yb)) hyb
        (lt_of_lt_of_le hyb hba) (div_nonneg (by linarith [hy.2]) hδ.le)
        (div_nonneg (by linarith [hy.1]) hδ.le) (by field_simp; ring)
      have e : (ya - y) / (ya - yb) * yb + (y - yb) / (ya - yb) * ya = y := by
        field_simp; ring
      rw [e] at this
      refine this.trans (le_of_eq ?_)
      field_simp; ring)
  refine hmono.trans (le_of_eq ?_)
  rw [integral_affine_interval]
  field_simp; ring

theorem integral_Hf_ge {yb ya c : ℝ} (hyb : 0 < yb) (hba : yb ≤ ya) (hc : 0 < c) :
    (ya - yb) * (Hf c * (1 + dphi c * ((yb + ya) / 2 - c))) ≤ ∫ y in yb..ya, Hf y := by
  have hmono := intervalIntegral.integral_mono_on hba
    (by refine Continuous.intervalIntegrable ?_ _ _; fun_prop :
      IntervalIntegrable (fun y : ℝ => Hf c * (1 + dphi c * (y - c))) volume yb ya)
    (intervalIntegrable_Hf hyb hba)
    (fun y hy => Hf_tangent hc (lt_of_lt_of_le hyb hy.1))
  refine le_trans (le_of_eq ?_) hmono
  have := integral_affine_interval yb ya (Hf c * (1 - dphi c * c)) (Hf c * dphi c)
  have e : (fun y : ℝ => Hf c * (1 + dphi c * (y - c))) =
      fun y => (Hf c * (1 - dphi c * c)) + (Hf c * dphi c) * y := by funext y; ring
  rw [e, this]; ring

end Domains.Biology.ShapeConformationalRatio.Half
