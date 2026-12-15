/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.Panel

/-! # Exponential-linear quadrature bounds for the panel integral

`Hf = exp ∘ ph` with `ph` convex, so on a panel `∫ Hf` lies between the integral of the
exponential of the tangent line at an interior point and the exponential of the chord.
-/

@[expose] public section

open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ShapeConformationalRatio.Half

/- The exponent of `Hf`. -/
def ph (y : ℝ) : ℝ := -y + lam0 * uf y

theorem Hf_eq_exp_ph (y : ℝ) : Hf y = Real.exp (ph y) := rfl

theorem ph_convex_comb {y1 y2 a b : ℝ} (h1 : 0 < y1) (h2 : 0 < y2) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    ph (a * y1 + b * y2) ≤ a * ph y1 + b * ph y2 := by
  have hc := rpow_neg_convex_comb h1 h2 ha hb hab
  have hb' : b = 1 - a := by linarith
  unfold ph uf
  have hk : 0 ≤ lam0 * (sg0 / xi0) := by norm_num
  have := mul_le_mul_of_nonneg_left hc hk
  subst hb'
  nlinarith

theorem ph_tangent {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    ph c + dphi c * (y - c) ≤ ph y := by
  have ht := rpow_neg_tangent hc hy
  unfold dphi ph uf
  have := mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ lam0 * (sg0 / xi0))
  have e : lam0 * (sg0 / xi0) * (xi0 * c ^ (-xi0 - 1) * (y - c)) =
      lam0 * sg0 * c ^ (-xi0 - 1) * (y - c) := by field_simp
  nlinarith [e]

theorem integral_exp_affine (a b α s : ℝ) (hs : s ≠ 0) :
    ∫ y in a..b, Real.exp (α + s * y) = (Real.exp (α + s * b) - Real.exp (α + s * a)) / s := by
  have hd : ∀ y ∈ Set.uIcc a b,
      HasDerivAt (fun y => Real.exp (α + s * y) / s) (Real.exp (α + s * y)) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => α + s * y) s y := by
      simpa using ((hasDerivAt_id y).const_mul s).const_add α
    have := h1.exp.div_const s
    convert this using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by refine Continuous.intervalIntegrable ?_ _ _; fun_prop)]
  ring

theorem uf_sub_nonneg {yb ya : ℝ} (hyb : 0 < yb) (hba : yb ≤ ya) : 0 ≤ uf yb - uf ya := by
  unfold uf
  have : ya ^ (-xi0) ≤ yb ^ (-xi0) :=
    Real.rpow_le_rpow_of_nonpos hyb hba (by norm_num [xi0])
  have hk : 0 ≤ sg0 / xi0 := by norm_num
  nlinarith [mul_le_mul_of_nonneg_left this hk]

/- Upper bound for the panel integral (chord). -/
theorem quad_upper {yb ya : ℝ} (hyb : 0 < yb) (hba : yb < ya) :
    lam0 * Real.exp (-(lam0 * uf yb)) * ∫ y in yb..ya, Hf y ≤
      lam0 * (ya - yb) * (Real.exp (-yb) - Real.exp (-ya) * Real.exp (-(lam0 * (uf yb - uf ya)))) /
        ((ya - yb) + lam0 * (uf yb - uf ya)) := by
  have hD : 0 < ya - yb := sub_pos.2 hba
  have hya : 0 < ya := hyb.trans hba
  have hu := uf_sub_nonneg hyb hba.le
  set D := ya - yb with hDdef
  set φa := ph ya
  set φb := ph yb
  have hφ : φb - φa = D + lam0 * (uf yb - uf ya) := by
    simp only [φa, φb, ph]; rw [hDdef]; ring
  have hφpos : 0 < φb - φa := by rw [hφ]; nlinarith [mul_nonneg (by norm_num : (0:ℝ) ≤ lam0) hu]
  set s := (φa - φb) / D with hs
  have hs0 : s ≠ 0 := by
    rw [hs]; exact div_ne_zero (by linarith) hD.ne'
  have hchord : ∀ y ∈ Set.Icc yb ya, Hf y ≤ Real.exp (φb - s * yb + s * y) := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le hyb hy.1
    have h := ph_convex_comb (a := (y - yb) / D) (b := (ya - y) / D) hya hyb
      (div_nonneg (by linarith [hy.1]) hD.le) (div_nonneg (by linarith [hy.2]) hD.le)
      (by field_simp; ring)
    have e : (y - yb) / D * ya + (ya - y) / D * yb = y := by field_simp; ring
    rw [e] at h
    rw [Hf_eq_exp_ph]
    refine Real.exp_le_exp.2 (h.trans (le_of_eq ?_))
    rw [hs]; field_simp; ring
  have hint := intervalIntegral.integral_mono_on hba.le (intervalIntegrable_Hf hyb hba.le)
    (by refine Continuous.intervalIntegrable ?_ _ _; fun_prop :
      IntervalIntegrable (fun y : ℝ => Real.exp ((φb - s * yb) + s * y)) volume yb ya) hchord
  rw [integral_exp_affine yb ya (φb - s * yb) s hs0] at hint
  have e1 : φb - s * yb + s * ya = φa := by rw [hs]; field_simp; ring
  have e2 : φb - s * yb + s * yb = φb := by ring
  rw [e1, e2] at hint
  -- combine with the scale factor
  have hs' : (Real.exp φa - Real.exp φb) / s = D * (Real.exp φb - Real.exp φa) / (φb - φa) := by
    have hne1 : φb - φa ≠ 0 := hφpos.ne'
    have hne2 : φa - φb ≠ 0 := by intro h; apply hne1; linarith
    have hne3 : -φb + φa ≠ 0 := by intro h; apply hne1; linarith
    rw [hs, div_div_eq_mul_div, div_eq_div_iff hne2 hne1]
    ring
  rw [hs'] at hint
  have hb1 : Real.exp (-(lam0 * uf yb)) * Real.exp φb = Real.exp (-yb) := by
    rw [← Real.exp_add]; congr 1; simp only [φb, ph]; ring
  have ha1 : Real.exp (-(lam0 * uf yb)) * Real.exp φa =
      Real.exp (-ya) * Real.exp (-(lam0 * (uf yb - uf ya))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; simp only [φa, ph]; ring
  have hlam : (0 : ℝ) ≤ lam0 * Real.exp (-(lam0 * uf yb)) := by positivity
  have := mul_le_mul_of_nonneg_left hint hlam
  refine this.trans (le_of_eq ?_)
  rw [hφ]
  have : lam0 * Real.exp (-(lam0 * uf yb)) * (D * (Real.exp φb - Real.exp φa) / (D + lam0 * (uf yb
      - uf ya)))
      = lam0 * D * (Real.exp (-(lam0 * uf yb)) * Real.exp φb - Real.exp (-(lam0 * uf yb)) *
          Real.exp φa)
        / (D + lam0 * (uf yb - uf ya)) := by ring
  rw [this, hb1, ha1]

/- Lower bound for the panel integral (tangent line at an interior point `c`). -/
theorem quad_lower {yb ya c : ℝ} (hyb : 0 < yb) (hba : yb ≤ ya) (hcb : yb ≤ c) (_hca : c ≤ ya) :
    lam0 * (Real.exp (-c) * Real.exp (-(lam0 * (uf yb - uf c)))) *
      (Real.exp ((1 + lam0 * sg0 * c ^ (-xi0 - 1)) * (c - yb)) -
        Real.exp (-((1 + lam0 * sg0 * c ^ (-xi0 - 1)) * (ya - c)))) /
      (1 + lam0 * sg0 * c ^ (-xi0 - 1)) ≤
    lam0 * Real.exp (-(lam0 * uf yb)) * ∫ y in yb..ya, Hf y := by
  have hc : 0 < c := lt_of_lt_of_le hyb hcb
  set m := 1 + lam0 * sg0 * c ^ (-xi0 - 1) with hm
  have hm0 : 0 < m := by
    have : 0 < c ^ (-xi0 - 1) := Real.rpow_pos_of_pos hc _
    rw [hm]; positivity
  have hdphi : dphi c = -m := by simp only [dphi, hm]; ring
  have hmono := intervalIntegral.integral_mono_on hba
    (by refine Continuous.intervalIntegrable ?_ _ _; fun_prop :
      IntervalIntegrable (fun y : ℝ => Real.exp ((ph c - dphi c * c) + dphi c * y)) volume yb ya)
    (intervalIntegrable_Hf hyb hba)
    (fun y hy => by
      have := ph_tangent hc (lt_of_lt_of_le hyb hy.1)
      rw [Hf_eq_exp_ph]
      exact Real.exp_le_exp.2 (by linarith))
  have hd0 : dphi c ≠ 0 := by rw [hdphi]; exact neg_ne_zero.2 hm0.ne'
  rw [integral_exp_affine yb ya (ph c - dphi c * c) (dphi c) hd0] at hmono
  have hlam : (0 : ℝ) ≤ lam0 * Real.exp (-(lam0 * uf yb)) := by positivity
  have := mul_le_mul_of_nonneg_left hmono hlam
  refine le_trans (le_of_eq ?_) this
  -- identify the left side
  have e1 : Real.exp (-(lam0 * uf yb)) * Real.exp (ph c - dphi c * c + dphi c * ya) =
      Real.exp (-c) * Real.exp (-(lam0 * (uf yb - uf c))) * Real.exp (-(m * (ya - c))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1
    rw [hdphi]; simp only [ph]; ring
  have e2 : Real.exp (-(lam0 * uf yb)) * Real.exp (ph c - dphi c * c + dphi c * yb) =
      Real.exp (-c) * Real.exp (-(lam0 * (uf yb - uf c))) * Real.exp (m * (c - yb)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1
    rw [hdphi]; simp only [ph]; ring
  have : lam0 * Real.exp (-(lam0 * uf yb)) *
      ((Real.exp (ph c - dphi c * c + dphi c * ya) - Real.exp (ph c - dphi c * c + dphi c * yb)) /
          dphi c)
      = lam0 * (Real.exp (-(lam0 * uf yb)) * Real.exp (ph c - dphi c * c + dphi c * ya) -
          Real.exp (-(lam0 * uf yb)) * Real.exp (ph c - dphi c * c + dphi c * yb)) / dphi c := by
              ring
  rw [this, e1, e2, hdphi]
  field_simp
  ring

end Domains.Biology.ShapeConformationalRatio.Half
