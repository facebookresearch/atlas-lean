/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.Bins
public import Domains.Biology.ShapeConformationalRatio.Panel

/-! # Binned bounds on the Fisher information at `p = 1/2` -/

@[expose] public section

open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ShapeConformationalRatio.Half

open Domains.Biology.ShapeConformationalRatio.GevCore
open Domains.Biology.ShapeConformationalRatio.Conv
open WantedExt.Biology.ShapeConformationalRatioWanted
open MathlibExt.Probability.Statistics.FisherInformation

/- The density at `p = 1/2`. -/
def fh (x : ℝ) : ℝ := shapeDensity (1 / 2) x

/- Its `p`-derivative. -/
def gh (x : ℝ) : ℝ := deriv (fun q => shapeDensity q x) (1 / 2)

theorem fh_eq (x : ℝ) : fh x = 2 * Aw (2 * x) := shapeDensity_half x

theorem gh_eq (x : ℝ) : gh x = 4 * Psi' (2 * x) := deriv_shapeDensity_half x

theorem continuous_Psi' : Continuous Psi' := by
  unfold Psi'
  have := continuous_Aw
  have := continuous_Bw
  have := continuous_gg
  fun_prop

theorem fh_fun : fh = fun x => 2 * Aw (2 * x) := funext fh_eq

theorem gh_fun : gh = fun x => 4 * Psi' (2 * x) := funext gh_eq

theorem continuous_fh : Continuous fh := by
  rw [fh_fun]; have := continuous_Aw; fun_prop

theorem continuous_gh : Continuous gh := by
  rw [gh_fun]; have := continuous_Psi'; fun_prop

theorem fh_nonneg (x : ℝ) : 0 ≤ fh x := shapeDensity_nonneg _ _

theorem gh_zero {x : ℝ} (h : fh x = 0) : gh x = 0 := deriv_shapeDensity_eq_zero h

theorem integral_fh {x1 x2 : ℝ} (h : x1 ≤ x2) :
    ∫ x in Set.Icc x1 x2, fh x = Pw (2 * x2) - Pw (2 * x1) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x1) (b := x2)
    (f := fun x => Pw (2 * x)) (f' := fh)
    (fun x _ => by
      have h1 := (hasDerivAt_Pw (2 * x)).comp x ((hasDerivAt_id' x).const_mul 2)
      rw [fh_eq]
      exact h1.congr_deriv (by ring))
    (continuous_fh.intervalIntegrable _ _)
  exact this

theorem integral_gh {x1 x2 : ℝ} (h : x1 ≤ x2) :
    ∫ x in Set.Icc x1 x2, gh x = 2 * (Psi (2 * x2) - Psi (2 * x1)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x1) (b := x2)
    (f := fun x => 2 * Psi (2 * x)) (f' := gh)
    (fun x _ => by
      have h1 := (hasDerivAt_Psi (2 * x)).comp x ((hasDerivAt_id' x).const_mul 2)
      rw [gh_eq]
      exact (h1.const_mul 2).congr_deriv (by ring))
    (continuous_gh.intervalIntegrable _ _)
  rw [this]; ring


/- The score in the variable `W = 2x`. -/
def rW (W : ℝ) : ℝ := 2 * Psi' W / Aw W

theorem gh_div_fh (x : ℝ) : gh x / fh x = rW (2 * x) := by
  rw [gh_eq, fh_eq]
  unfold rW
  by_cases h : Aw (2 * x) = 0
  · simp [h]
  · field_simp; ring

theorem integrable_F : Integrable (fun x => gh x ^ 2 / fh x) := integrable_fisher_shape half_mem

theorem information_half : information (1 / 2) = ∫ x, gh x ^ 2 / fh x := rfl

theorem bin_lower_W {a b : ℝ} (hab : a < b) (_hP : 0 < Pw b - Pw a) :
    4 * (Psi b - Psi a) ^ 2 / (Pw b - Pw a) ≤ ∫ x in Set.Icc (a / 2) (b / 2), gh x ^ 2 / fh x := by
  have hab' : a / 2 ≤ b / 2 := by linarith
  have h := Bins.bin_lower (a := a / 2) (b := b / 2) fh_nonneg continuous_fh.measurable
    continuous_gh.measurable (fun x => gh_zero)
    (continuous_fh.continuousOn.integrableOn_Icc) (continuous_gh.continuousOn.integrableOn_Icc)
    integrable_F.integrableOn
  rw [integral_fh hab', integral_gh hab'] at h
  have e1 : 2 * (b / 2) = b := by ring
  have e2 : 2 * (a / 2) = a := by ring
  rw [e1, e2] at h
  calc 4 * (Psi b - Psi a) ^ 2 / (Pw b - Pw a) = (2 * (Psi b - Psi a)) ^ 2 / (Pw b - Pw a) := by
        ring
    _ ≤ _ := h

theorem bin_upper_W {a b ρ : ℝ} (hab : a < b) (hP : 0 < Pw b - Pw a) (hρ : 0 ≤ ρ)
    (hosc : ∀ W1 ∈ Set.Icc a b, ∀ W2 ∈ Set.Icc a b, |rW W1 - rW W2| ≤ ρ) :
    ∫ x in Set.Icc (a / 2) (b / 2), gh x ^ 2 / fh x ≤
      4 * (Psi b - Psi a) ^ 2 / (Pw b - Pw a) + (Pw b - Pw a) * ρ ^ 2 := by
  have hab' : a / 2 ≤ b / 2 := by linarith
  have e1 : 2 * (b / 2) = b := by ring
  have e2 : 2 * (a / 2) = a := by ring
  have hM : 0 < ∫ x in Set.Icc (a / 2) (b / 2), fh x := by
    rw [integral_fh hab', e1, e2]; exact hP
  have h := Bins.bin_upper (a := a / 2) (b := b / 2) fh_nonneg (fun x => gh_zero)
    (continuous_fh.continuousOn.integrableOn_Icc) (continuous_gh.continuousOn.integrableOn_Icc)
    integrable_F.integrableOn hρ
    (fun x hx y hy => by
      rw [gh_div_fh, gh_div_fh]
      exact hosc _ ⟨by linarith [hx.1], by linarith [hx.2]⟩ _ ⟨by linarith [hy.1], by linarith
          [hy.2]⟩)
    hM
  rw [integral_fh hab', integral_gh hab', e1, e2] at h
  calc _ ≤ _ := h
    _ = _ := by ring


theorem W_mono {n : ℕ} {W : ℕ → ℝ} (hW : ∀ j < n, W j < W (j + 1)) : W 0 ≤ W n := by
  induction n with
  | zero => exact le_rfl
  | succ m ih =>
    exact (ih (fun j hj => hW j (by omega))).trans (hW m (by omega)).le

theorem sum_integral_bins {n : ℕ} {W : ℕ → ℝ} (hW : ∀ j < n, W j < W (j + 1)) :
    ∑ j ∈ Finset.range n, ∫ x in Set.Icc (W j / 2) (W (j + 1) / 2), gh x ^ 2 / fh x =
      ∫ x in (W 0 / 2)..(W n / 2), gh x ^ 2 / fh x := by
  have : ∀ j ∈ Finset.range n, ∫ x in Set.Icc (W j / 2) (W (j + 1) / 2), gh x ^ 2 / fh x =
      ∫ x in (W j / 2)..(W (j + 1) / 2), gh x ^ 2 / fh x := fun j hj => by
    have := hW j (Finset.mem_range.1 hj)
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]
  rw [Finset.sum_congr rfl this]
  exact intervalIntegral.sum_integral_adjacent_intervals (a := fun j => W j / 2)
    (fun k _ => integrable_F.intervalIntegrable)

theorem info_lower (n : ℕ) (W : ℕ → ℝ) (hW : ∀ j < n, W j < W (j + 1))
    (hP : ∀ j < n, 0 < Pw (W (j + 1)) - Pw (W j)) :
    ∑ j ∈ Finset.range n, 4 * (Psi (W (j + 1)) - Psi (W j)) ^ 2 / (Pw (W (j + 1)) - Pw (W j)) ≤
      information (1 / 2) := by
  calc _ ≤ ∑ j ∈ Finset.range n, ∫ x in Set.Icc (W j / 2) (W (j + 1) / 2), gh x ^ 2 / fh x :=
        Finset.sum_le_sum fun j hj =>
          bin_lower_W (hW j (Finset.mem_range.1 hj)) (hP j (Finset.mem_range.1 hj))
    _ = ∫ x in (W 0 / 2)..(W n / 2), gh x ^ 2 / fh x := sum_integral_bins hW
    _ ≤ ∫ x, gh x ^ 2 / fh x := by
        have h0 : W 0 / 2 ≤ W n / 2 := by linarith [W_mono hW]
        rw [intervalIntegral.integral_of_le h0]
        exact setIntegral_le_integral integrable_F
          (Eventually.of_forall fun x => div_nonneg (sq_nonneg _) (fh_nonneg x))
    _ = _ := information_half.symm

theorem info_upper (n : ℕ) (W : ℕ → ℝ) (ρ : ℕ → ℝ) (hW : ∀ j < n, W j < W (j + 1))
    (hP : ∀ j < n, 0 < Pw (W (j + 1)) - Pw (W j)) (hρ : ∀ j < n, 0 ≤ ρ j)
    (hosc : ∀ j < n, ∀ W1 ∈ Set.Icc (W j) (W (j + 1)), ∀ W2 ∈ Set.Icc (W j) (W (j + 1)),
      |rW W1 - rW W2| ≤ ρ j) {TL TR : ℝ}
    (hTL : ∫ x in Set.Iic (W 0 / 2), gh x ^ 2 / fh x ≤ TL)
    (hTR : ∫ x in Set.Ioi (W n / 2), gh x ^ 2 / fh x ≤ TR) :
    information (1 / 2) ≤
      (∑ j ∈ Finset.range n, (4 * (Psi (W (j + 1)) - Psi (W j)) ^ 2 / (Pw (W (j + 1)) - Pw (W j)) +
        (Pw (W (j + 1)) - Pw (W j)) * ρ j ^ 2)) + TL + TR := by
  have h0 : W 0 / 2 ≤ W n / 2 := by linarith [W_mono hW]
  have hsum : ∫ x in (W 0 / 2)..(W n / 2), gh x ^ 2 / fh x ≤
      ∑ j ∈ Finset.range n, (4 * (Psi (W (j + 1)) - Psi (W j)) ^ 2 / (Pw (W (j + 1)) - Pw (W j)) +
        (Pw (W (j + 1)) - Pw (W j)) * ρ j ^ 2) := by
    rw [← sum_integral_bins hW]
    exact Finset.sum_le_sum fun j hj =>
      bin_upper_W (hW j (Finset.mem_range.1 hj)) (hP j (Finset.mem_range.1 hj))
        (hρ j (Finset.mem_range.1 hj)) (hosc j (Finset.mem_range.1 hj))
  have hsplit : ∫ x, gh x ^ 2 / fh x =
      (∫ x in Set.Iic (W 0 / 2), gh x ^ 2 / fh x) + (∫ x in (W 0 / 2)..(W n / 2), gh x ^ 2 / fh x) +
        ∫ x in Set.Ioi (W n / 2), gh x ^ 2 / fh x := by
    rw [intervalIntegral.integral_of_le h0]
    have u1 := setIntegral_union (μ := volume) (f := fun x => gh x ^ 2 / fh x)
      (Set.Iic_disjoint_Ioc le_rfl : Disjoint (Set.Iic (W 0 / 2)) (Set.Ioc (W 0 / 2) (W n / 2)))
      measurableSet_Ioc integrable_F.integrableOn integrable_F.integrableOn
    rw [Set.Iic_union_Ioc_eq_Iic h0] at u1
    have u2 := setIntegral_union (μ := volume) (f := fun x => gh x ^ 2 / fh x)
      (Set.Iic_disjoint_Ioi le_rfl : Disjoint (Set.Iic (W n / 2)) (Set.Ioi (W n / 2)))
      measurableSet_Ioi integrable_F.integrableOn integrable_F.integrableOn
    rw [Set.Iic_union_Ioi, Measure.restrict_univ] at u2
    rw [u2, u1]
  rw [information_half, hsplit]
  linarith


/- The derivative of `Ψ'`. -/
def Psi2 (W : ℝ) : ℝ :=
  lam0 * W * gg' W - lam0 ^ 2 * W * gg W + (2 * lam0 + lam0 ^ 2 * W) * Aw W -
    2 * lam0 ^ 2 * Bw W

theorem hasDerivAt_Psi' (W : ℝ) : HasDerivAt Psi' (Psi2 W) W := by
  have h1 := (((hasDerivAt_id' W).const_mul lam0).mul (hasDerivAt_gg W))
  have h2 := ((((hasDerivAt_id' W).const_mul lam0).const_add 1).mul (hasDerivAt_Aw W))
  have h3 := (hasDerivAt_Bw W).const_mul (2 * lam0)
  have h := (h1.sub h2).add h3
  unfold Psi'
  exact h.congr_deriv (by unfold Psi2; ring)

theorem hasDerivAt_rW {W : ℝ} (hA : Aw W ≠ 0) :
    HasDerivAt rW (2 * (Psi2 W * Aw W - Psi' W * (lam0 * (gg W - Aw W))) / Aw W ^ 2) W := by
  have h := ((hasDerivAt_Psi' W).const_mul 2).div (hasDerivAt_Aw W) hA
  unfold rW
  convert h using 1
  ring

theorem rW_osc {a b Alo P1 P2 A1 : ℝ} (hab : a ≤ b) (hAlo : 0 < Alo)
    (hA : ∀ W ∈ Set.Icc a b, Alo ≤ Aw W)
    (hP1 : ∀ W ∈ Set.Icc a b, |Psi' W| ≤ P1)
    (hP2 : ∀ W ∈ Set.Icc a b, |Psi2 W| ≤ P2)
    (hA1 : ∀ W ∈ Set.Icc a b, |lam0 * (gg W - Aw W)| ≤ A1) :
    ∀ W1 ∈ Set.Icc a b, ∀ W2 ∈ Set.Icc a b,
      |rW W1 - rW W2| ≤ 2 * (P2 / Alo + P1 * A1 / Alo ^ 2) * (b - a) := by
  intro W1 h1 W2 h2
  have hP1' : 0 ≤ P1 := le_trans (abs_nonneg _) (hP1 a ⟨le_rfl, hab⟩)
  have hP2' : 0 ≤ P2 := le_trans (abs_nonneg _) (hP2 a ⟨le_rfl, hab⟩)
  have hA1' : 0 ≤ A1 := le_trans (abs_nonneg _) (hA1 a ⟨le_rfl, hab⟩)
  have hder : ∀ W ∈ Set.Icc a b, HasDerivWithinAt rW
      (2 * (Psi2 W * Aw W - Psi' W * (lam0 * (gg W - Aw W))) / Aw W ^ 2) (Set.Icc a b) W :=
    fun W hW => (hasDerivAt_rW (ne_of_gt (lt_of_lt_of_le hAlo (hA W hW)))).hasDerivWithinAt
  have hbound : ∀ W ∈ Set.Icc a b,
      ‖2 * (Psi2 W * Aw W - Psi' W * (lam0 * (gg W - Aw W))) / Aw W ^ 2‖ ≤
        2 * (P2 / Alo + P1 * A1 / Alo ^ 2) := by
    intro W hW
    have hAW := hA W hW
    have hApos : 0 < Aw W := lt_of_lt_of_le hAlo hAW
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < Aw W ^ 2)]
    have e : |2 * (Psi2 W * Aw W - Psi' W * (lam0 * (gg W - Aw W)))| ≤
        2 * (P2 * Aw W + P1 * A1) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc |Psi2 W * Aw W - Psi' W * (lam0 * (gg W - Aw W))|
          ≤ |Psi2 W * Aw W| + |Psi' W * (lam0 * (gg W - Aw W))| := abs_sub _ _
        _ ≤ P2 * Aw W + P1 * A1 := by
            rw [abs_mul, abs_mul, abs_of_pos hApos]
            exact add_le_add (mul_le_mul_of_nonneg_right (hP2 W hW) hApos.le)
              (mul_le_mul (hP1 W hW) (hA1 W hW) (abs_nonneg _) hP1')
    calc _ ≤ 2 * (P2 * Aw W + P1 * A1) / Aw W ^ 2 :=
          div_le_div_of_nonneg_right e (by positivity)
      _ = 2 * (P2 / Aw W + P1 * A1 / Aw W ^ 2) := by field_simp
      _ ≤ _ := by
          have h1 : P2 / Aw W ≤ P2 / Alo := div_le_div_of_nonneg_left hP2' hAlo hAW
          have h2 : P1 * A1 / Aw W ^ 2 ≤ P1 * A1 / Alo ^ 2 :=
            div_le_div_of_nonneg_left (mul_nonneg hP1' hA1') (by positivity)
              (by nlinarith)
          linarith
  have := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound h2 h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Domains.Biology.ShapeConformationalRatio.Half
