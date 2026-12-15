/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib

/-! # The core of the generalized extreme value density -/

@[expose] public section

open MeasureTheory Filter Topology Real

noncomputable section
namespace Domains.Biology.ShapeConformationalRatio.GevCore

/- Core of the GEV density in the variable `t = 1 + ξ (x - μ)/σ`: `t ^ (-1 - 1/ξ) exp(-t ^ (-1/ξ))`
written via `s = t ^ (-1/ξ)` as `s ^ (1 + ξ) exp(-s)`; zero for `t ≤ 0`. -/
def gc (ξ t : ℝ) : ℝ := if 0 < t then (t ^ (-(1 / ξ))) ^ (1 + ξ) * Real.exp (-(t ^ (-(1 / ξ))))
    else 0

def gc' (ξ t : ℝ) : ℝ :=
  if 0 < t then Real.exp (-(t ^ (-(1 / ξ)))) *
    ((1 / ξ) * (t ^ (-(1 / ξ))) ^ (2 + 2 * ξ) - (1 + 1 / ξ) * (t ^ (-(1 / ξ))) ^ (1 + 2 * ξ)) else 0

theorem tendsto_s_atTop {ξ : ℝ} (hξ : 0 < ξ) : Tendsto (fun t : ℝ => t ^ (-(1 / ξ))) (𝓝[>] 0) atTop
    :=
  tendsto_rpow_neg_nhdsGT_zero (by simpa using one_div_pos.2 hξ)

theorem tendsto_rpow_mul_exp {b : ℝ} : Tendsto (fun s : ℝ => s ^ b * Real.exp (-s)) atTop (𝓝 0) :=
    by
  simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero b 1 one_pos

theorem tendsto_gc_nhdsGT {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (gc ξ) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_rpow_mul_exp (b := 1 + ξ) |>.comp (tendsto_s_atTop hξ)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [gc, Set.mem_Ioi.1 ht, Function.comp]


theorem gev_pow_eq {ξ t : ℝ} (hξ : 0 < ξ) (ht : 0 < t) :
    t ^ (-(1 / ξ) - 1) = (t ^ (-(1 / ξ))) ^ (1 + ξ) := by
  rw [← Real.rpow_mul ht.le]
  congr 1
  field_simp
  ring

theorem tendsto_gc'_nhdsGT {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (gc' ξ) (𝓝[>] 0) (𝓝 0) := by
  have h1 := (tendsto_rpow_mul_exp (b := 2 + 2 * ξ)).comp (tendsto_s_atTop hξ)
  have h2 := (tendsto_rpow_mul_exp (b := 1 + 2 * ξ)).comp (tendsto_s_atTop hξ)
  have h := (h1.const_mul (1 / ξ)).sub (h2.const_mul (1 + 1 / ξ))
  simp only [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [gc', Set.mem_Ioi.1 ht, Function.comp, ite_true]
  ring

theorem hasDerivAt_gc_pos {ξ t : ℝ} (hξ : 0 < ξ) (ht : 0 < t) :
    HasDerivAt (gc ξ) (gc' ξ t) t := by
  have hs : HasDerivAt (fun t : ℝ => t ^ (-(1 / ξ))) (-(1 / ξ) * t ^ (-(1 / ξ) - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hpos : 0 < t ^ (-(1 / ξ)) := Real.rpow_pos_of_pos ht _
  have h1 := hs.rpow_const (p := 1 + ξ) (Or.inl hpos.ne')
  have h2 := (hs.neg).exp
  have h := h1.mul h2
  have heq : (fun t => (t ^ (-(1 / ξ))) ^ (1 + ξ) * Real.exp (-(t ^ (-(1 / ξ))))) =ᶠ[𝓝 t] gc ξ := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    simp [gc, Set.mem_Ioi.1 hu]
  refine (h.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  simp only [gc', ht, ite_true]
  rw [gev_pow_eq hξ ht]
  set s := t ^ (-(1 / ξ)) with hs_def
  have e1 : s ^ (1 + ξ - 1) * s ^ (1 + ξ) = s ^ (1 + 2 * ξ) := by
    rw [← Real.rpow_add hpos]; congr 1; ring
  have e2 : s ^ (1 + ξ) * s ^ (1 + ξ) = s ^ (2 + 2 * ξ) := by
    rw [← Real.rpow_add hpos]; congr 1; ring
  have hξ' : (1 / ξ) * ξ = 1 := by field_simp
  have : (1 + ξ) * s ^ (1 + ξ - 1) * (-(1 / ξ) * s ^ (1 + ξ)) * Real.exp (-s) +
      s ^ (1 + ξ) * (Real.exp (-s) * -(-(1 / ξ) * s ^ (1 + ξ))) =
      Real.exp (-s) * ((1 / ξ) * (s ^ (1 + ξ) * s ^ (1 + ξ)) -
        (1 + 1 / ξ) * (s ^ (1 + ξ - 1) * s ^ (1 + ξ))) := by
    have : (1 + 1 / ξ) = (1 + ξ) * (1 / ξ) := by field_simp; ring
    rw [this]; ring
  rw [e1, e2] at this
  simp only [Pi.neg_apply]
  rw [← this]
  ring


theorem gc_of_nonpos (ξ : ℝ) {t : ℝ} (ht : t ≤ 0) : gc ξ t = 0 := by simp [gc, not_lt.2 ht]
theorem gc'_of_nonpos (ξ : ℝ) {t : ℝ} (ht : t ≤ 0) : gc' ξ t = 0 := by simp [gc', not_lt.2 ht]

theorem continuousAt_zero_of_tendsto {f : ℝ → ℝ} (h0 : f 0 = 0) (hneg : ∀ t ≤ 0, f t = 0)
    (hpos : Tendsto f (𝓝[>] 0) (𝓝 0)) : ContinuousAt f 0 := by
  rw [continuousAt_iff_continuous_left_right]
  constructor
  · refine (continuousWithinAt_const (b := 0)).congr (fun t ht => hneg t ht) h0
  · rw [← continuousWithinAt_Ioi_iff_Ici]
    rw [ContinuousWithinAt, h0]
    exact hpos

theorem hasDerivAt_gc {ξ : ℝ} (hξ : 0 < ξ) (t : ℝ) : HasDerivAt (gc ξ) (gc' ξ t) t := by
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := 0) (f := gc ξ) (g := gc' ξ) ?_ ?_ ?_ t
  · intro y hy
    rcases lt_or_gt_of_ne hy with h | h
    · have : gc ξ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds h] with u hu
        exact gc_of_nonpos ξ (le_of_lt hu)
      rw [gc'_of_nonpos ξ h.le]
      exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq this
    · exact hasDerivAt_gc_pos hξ h
  · exact continuousAt_zero_of_tendsto (gc_of_nonpos ξ le_rfl) (fun t ht => gc_of_nonpos ξ ht)
      (tendsto_gc_nhdsGT hξ)
  · exact continuousAt_zero_of_tendsto (gc'_of_nonpos ξ le_rfl) (fun t ht => gc'_of_nonpos ξ ht)
      (tendsto_gc'_nhdsGT hξ)


theorem rpow_mul_exp_neg_le' {b s : ℝ} (hb : b ≤ 4) (hb0 : 0 ≤ b) (hs : 0 < s) :
    s ^ b * Real.exp (-s) ≤ 25 := by
  have h1 : s ^ b ≤ 1 + s ^ 4 := by
    rcases le_total s 1 with h | h
    · have := Real.rpow_le_one hs.le h hb0
      nlinarith [pow_nonneg hs.le 4]
    · have := Real.rpow_le_rpow_of_exponent_le h hb
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
      linarith
  have h2 : s ^ 4 * Real.exp (-s) ≤ 24 := by
    have h := Real.pow_div_factorial_le_exp s hs.le 4
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos s)]
    norm_num [Nat.factorial] at h
    nlinarith [Real.exp_pos s]
  have h3 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-s)).le
  nlinarith

theorem abs_rpow_mul_exp_le {b s : ℝ} (hb : b ≤ 4) (hb0 : 0 ≤ b) (hs : 0 < s) :
    |s ^ b * Real.exp (-s)| ≤ 25 := by
  rw [abs_of_nonneg (by positivity)]
  exact rpow_mul_exp_neg_le' hb hb0 hs

theorem abs_gc_le {ξ : ℝ} (t : ℝ) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) : |gc ξ t| ≤ 25 := by
  unfold gc
  split_ifs with ht
  · exact abs_rpow_mul_exp_le (by linarith) (by linarith) (Real.rpow_pos_of_pos ht _)
  · simp

set_option linter.flexible false in
theorem abs_gc'_le {ξ : ℝ} (t : ℝ) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) :
    |gc' ξ t| ≤ 25 * ((1 / ξ) + (1 + 1 / ξ)) := by
  unfold gc'
  split_ifs with ht
  · set s := t ^ (-(1 / ξ))
    have hs : 0 < s := Real.rpow_pos_of_pos ht _
    have h1 := abs_rpow_mul_exp_le (b := 2 + 2 * ξ) (s := s) (by linarith) (by linarith) hs
    have h2 := abs_rpow_mul_exp_le (b := 1 + 2 * ξ) (s := s) (by linarith) (by linarith) hs
    have ha : (0 : ℝ) ≤ 1 / ξ := by positivity
    calc |Real.exp (-s) * (1 / ξ * s ^ (2 + 2 * ξ) - (1 + 1 / ξ) * s ^ (1 + 2 * ξ))|
        = |1 / ξ * (s ^ (2 + 2 * ξ) * Real.exp (-s)) - (1 + 1 / ξ) * (s ^ (1 + 2 * ξ) * Real.exp
            (-s))| := by
          congr 1; ring
      _ ≤ |1 / ξ * (s ^ (2 + 2 * ξ) * Real.exp (-s))| + |(1 + 1 / ξ) * (s ^ (1 + 2 * ξ) * Real.exp
          (-s))| :=
          abs_sub _ _
      _ ≤ 1 / ξ * 25 + (1 + 1 / ξ) * 25 := by
          have hc : |1 + 1 / ξ| = 1 + 1 / ξ := abs_of_nonneg (by positivity)
          rw [abs_mul (1 / ξ), abs_mul (1 + 1 / ξ), abs_of_nonneg ha, hc]
          exact add_le_add (mul_le_mul_of_nonneg_left h1 ha)
            (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = _ := by ring
  · simp; positivity


theorem integrable_of_tail {f : ℝ → ℝ} {c : ℝ} (hc : c < -1) (hf : AEStronglyMeasurable f)
    (h0 : ∀ t ≤ 0, f t = 0) {B K : ℝ} (hB : ∀ t, |f t| ≤ B)
    (htail : ∀ t, 1 ≤ t → |f t| ≤ K * t ^ c) : Integrable f := by
  rw [← integrableOn_univ]
  have hU : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ioc, Set.mem_Ioi, true_iff]
    rcases le_or_gt t 0 with h | h
    · exact Or.inl (Or.inl h)
    · rcases le_or_gt t 1 with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr h'
  rw [hU]
  refine ((?_ : IntegrableOn f (Set.Iic 0)).union ?_).union ?_
  · refine (integrableOn_zero (μ := volume) (s := Set.Iic 0)).congr_fun
      (fun t ht => (h0 t ht).symm) measurableSet_Iic
  · refine Measure.integrableOn_of_bounded (M := B) (by simp) hf ?_
    exact (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ => by
      rw [Real.norm_eq_abs]; exact hB t)
  · refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt hc one_pos).const_mul K)
      hf.restrict ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs]; exact htail t (le_of_lt ht)


theorem t_eq_s {ξ t : ℝ} (hξ : 0 < ξ) (ht : 0 < t) : t = (t ^ (-(1 / ξ))) ^ (-ξ) := by
  rw [← Real.rpow_mul ht.le]
  have : -(1 / ξ) * -ξ = 1 := by field_simp
  rw [this, Real.rpow_one]

theorem s_le_one {ξ t : ℝ} (hξ : 0 < ξ) (ht : 1 ≤ t) : t ^ (-(1 / ξ)) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos ht (by simpa using (one_div_pos.2 hξ).le)

theorem rpow_le_rpow_of_le_one {s b c : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (h : b ≤ c) :
    s ^ c ≤ s ^ b := Real.rpow_le_rpow_of_exponent_ge hs hs1 h

theorem abs_gc_tail {ξ t : ℝ} (hξ : 0 < ξ) (ht : 1 ≤ t) :
    |gc ξ t| ≤ 1 * t ^ (-(1 / ξ) - 1) := by
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hs0 : 0 < t ^ (-(1 / ξ)) := Real.rpow_pos_of_pos ht0 _
  simp only [gc, ht0, ite_true, one_mul]
  rw [gev_pow_eq hξ ht0, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by linarith))

theorem abs_gc'_tail {ξ t : ℝ} (hξ : 0 < ξ) (ht : 1 ≤ t) :
    |gc' ξ t| ≤ (2 / ξ + 1) * t ^ (-(1 / ξ) - 1) := by
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hs0 : 0 < t ^ (-(1 / ξ)) := Real.rpow_pos_of_pos ht0 _
  have hs1 := s_le_one hξ ht
  set s := t ^ (-(1 / ξ))
  simp only [gc', ht0, ite_true]
  rw [gev_pow_eq hξ ht0]
  have e1 : s ^ (2 + 2 * ξ) ≤ s ^ (1 + ξ) := rpow_le_rpow_of_le_one hs0 hs1 (by linarith)
  have e2 : s ^ (1 + 2 * ξ) ≤ s ^ (1 + ξ) := rpow_le_rpow_of_le_one hs0 hs1 (by linarith)
  have ex : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have ha : (0 : ℝ) ≤ 1 / ξ := by positivity
  have p1 : 0 ≤ s ^ (2 + 2 * ξ) := by positivity
  have p2 : 0 ≤ s ^ (1 + 2 * ξ) := by positivity
  have p3 : 0 ≤ s ^ (1 + ξ) := by positivity
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-s) * |1 / ξ * s ^ (2 + 2 * ξ) - (1 + 1 / ξ) * s ^ (1 + 2 * ξ)|
      ≤ 1 * |1 / ξ * s ^ (2 + 2 * ξ) - (1 + 1 / ξ) * s ^ (1 + 2 * ξ)| :=
        mul_le_mul_of_nonneg_right ex (abs_nonneg _)
    _ ≤ 1 / ξ * s ^ (2 + 2 * ξ) + (1 + 1 / ξ) * s ^ (1 + 2 * ξ) := by
        rw [one_mul]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    _ ≤ 1 / ξ * s ^ (1 + ξ) + (1 + 1 / ξ) * s ^ (1 + ξ) := by gcongr
    _ = (2 / ξ + 1) * s ^ (1 + ξ) := by ring

theorem abs_mul_gc'_tail {ξ t : ℝ} (hξ : 0 < ξ) (ht : 1 ≤ t) :
    |t * gc' ξ t| ≤ (2 / ξ + 1) * t ^ (-(1 / ξ) - 1) := by
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hs0 : 0 < t ^ (-(1 / ξ)) := Real.rpow_pos_of_pos ht0 _
  have hs1 := s_le_one hξ ht
  have hteq := t_eq_s hξ ht0
  set s := t ^ (-(1 / ξ))
  simp only [gc', ht0, ite_true]
  rw [gev_pow_eq hξ ht0]
  have e1 : s ^ (2 + ξ) ≤ s ^ (1 + ξ) := rpow_le_rpow_of_le_one hs0 hs1 (by linarith)
  have ex : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have ha : (0 : ℝ) ≤ 1 / ξ := by positivity
  have p1 : 0 ≤ s ^ (2 + ξ) := by positivity
  have p3 : 0 ≤ s ^ (1 + ξ) := by positivity
  have k1 : t * s ^ (2 + 2 * ξ) = s ^ (2 + ξ) := by
    rw [hteq, ← Real.rpow_add hs0]; congr 1; ring
  have k2 : t * s ^ (1 + 2 * ξ) = s ^ (1 + ξ) := by
    rw [hteq, ← Real.rpow_add hs0]; congr 1; ring
  have : t * (Real.exp (-s) * (1 / ξ * s ^ (2 + 2 * ξ) - (1 + 1 / ξ) * s ^ (1 + 2 * ξ))) =
      Real.exp (-s) * (1 / ξ * s ^ (2 + ξ) - (1 + 1 / ξ) * s ^ (1 + ξ)) := by
    rw [← k1, ← k2]; ring
  rw [this, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-s) * |1 / ξ * s ^ (2 + ξ) - (1 + 1 / ξ) * s ^ (1 + ξ)|
      ≤ 1 * |1 / ξ * s ^ (2 + ξ) - (1 + 1 / ξ) * s ^ (1 + ξ)| :=
        mul_le_mul_of_nonneg_right ex (abs_nonneg _)
    _ ≤ 1 / ξ * s ^ (2 + ξ) + (1 + 1 / ξ) * s ^ (1 + ξ) := by
        rw [one_mul]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    _ ≤ 1 / ξ * s ^ (1 + ξ) + (1 + 1 / ξ) * s ^ (1 + ξ) := by gcongr
    _ = (2 / ξ + 1) * s ^ (1 + ξ) := by ring


theorem gc'_eq_deriv {ξ : ℝ} (hξ : 0 < ξ) : gc' ξ = deriv (gc ξ) := by
  funext t; exact (hasDerivAt_gc hξ t).deriv.symm

theorem measurable_gc {ξ : ℝ} (hξ : 0 < ξ) : Measurable (gc ξ) :=
  (continuous_iff_continuousAt.2 fun t => (hasDerivAt_gc hξ t).continuousAt).measurable

theorem measurable_gc' {ξ : ℝ} (hξ : 0 < ξ) : Measurable (gc' ξ) := by
  rw [gc'_eq_deriv hξ]; exact measurable_deriv _

set_option linter.flexible false in
theorem abs_mul_gc'_le {ξ : ℝ} (t : ℝ) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) :
    |t * gc' ξ t| ≤ 25 * ((1 / ξ) + (1 + 1 / ξ)) := by
  by_cases ht : 0 < t
  · have hs0 : 0 < t ^ (-(1 / ξ)) := Real.rpow_pos_of_pos ht _
    have hteq := t_eq_s hξ ht
    set s := t ^ (-(1 / ξ))
    simp only [gc', ht, ite_true]
    have k1 : t * s ^ (2 + 2 * ξ) = s ^ (2 + ξ) := by
      rw [hteq, ← Real.rpow_add hs0]; congr 1; ring
    have k2 : t * s ^ (1 + 2 * ξ) = s ^ (1 + ξ) := by
      rw [hteq, ← Real.rpow_add hs0]; congr 1; ring
    have h1 := abs_rpow_mul_exp_le (b := 2 + ξ) (s := s) (by linarith) (by linarith) hs0
    have h2 := abs_rpow_mul_exp_le (b := 1 + ξ) (s := s) (by linarith) (by linarith) hs0
    have ha : (0 : ℝ) ≤ 1 / ξ := by positivity
    have : t * (Real.exp (-s) * (1 / ξ * s ^ (2 + 2 * ξ) - (1 + 1 / ξ) * s ^ (1 + 2 * ξ))) =
        1 / ξ * (s ^ (2 + ξ) * Real.exp (-s)) - (1 + 1 / ξ) * (s ^ (1 + ξ) * Real.exp (-s)) := by
      rw [← k1, ← k2]; ring
    rw [this]
    have hc : |1 + 1 / ξ| = 1 + 1 / ξ := abs_of_nonneg (by positivity)
    calc _ ≤ |1 / ξ * (s ^ (2 + ξ) * Real.exp (-s))| + |(1 + 1 / ξ) * (s ^ (1 + ξ) * Real.exp
        (-s))| :=
          abs_sub _ _
      _ ≤ 1 / ξ * 25 + (1 + 1 / ξ) * 25 := by
          rw [abs_mul (1 / ξ), abs_mul (1 + 1 / ξ), abs_of_nonneg ha, hc]
          exact add_le_add (mul_le_mul_of_nonneg_left h1 ha)
            (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = _ := by ring
  · simp [gc', ht]; positivity

theorem integrable_gc {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) : Integrable (gc ξ) := by
  refine integrable_of_tail (c := -(1 / ξ) - 1) (B := 25) (K := 1) ?_
    (measurable_gc hξ).aestronglyMeasurable (fun t ht => gc_of_nonpos ξ ht)
    (fun t => abs_gc_le t hξ hξ1) (fun t ht => abs_gc_tail hξ ht)
  have : 0 < 1 / ξ := one_div_pos.2 hξ
  linarith

theorem integrable_gc' {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) : Integrable (gc' ξ) := by
  refine integrable_of_tail (c := -(1 / ξ) - 1) (B := 25 * ((1 / ξ) + (1 + 1 / ξ)))
    (K := 2 / ξ + 1) ?_ (measurable_gc' hξ).aestronglyMeasurable
    (fun t ht => gc'_of_nonpos ξ ht) (fun t => abs_gc'_le t hξ hξ1)
    (fun t ht => abs_gc'_tail hξ ht)
  have : 0 < 1 / ξ := one_div_pos.2 hξ
  linarith

theorem integrable_mul_gc' {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) :
    Integrable (fun t => t * gc' ξ t) := by
  refine integrable_of_tail (c := -(1 / ξ) - 1) (B := 25 * ((1 / ξ) + (1 + 1 / ξ)))
    (K := 2 / ξ + 1) ?_ (measurable_id.mul (measurable_gc' hξ)).aestronglyMeasurable
    (fun t ht => by simp [gc'_of_nonpos ξ ht]) (fun t => abs_mul_gc'_le t hξ hξ1)
    (fun t ht => abs_mul_gc'_tail hξ ht)
  have : 0 < 1 / ξ := one_div_pos.2 hξ
  linarith


/- The GEV distribution function `exp(-t ^ (-1/ξ))` for `t > 0`, zero for `t ≤ 0`. -/
def gcdf (ξ t : ℝ) : ℝ := if 0 < t then Real.exp (-(t ^ (-(1 / ξ)))) else 0

theorem hasDerivAt_gcdf_pos {ξ t : ℝ} (hξ : 0 < ξ) (ht : 0 < t) :
    HasDerivAt (gcdf ξ) ((1 / ξ) * gc ξ t) t := by
  have hs : HasDerivAt (fun t : ℝ => t ^ (-(1 / ξ))) (-(1 / ξ) * t ^ (-(1 / ξ) - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have h := (hs.neg).exp
  have heq : (fun x => Real.exp ((-fun t : ℝ => t ^ (-(1 / ξ))) x)) =ᶠ[𝓝 t] gcdf ξ := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    simp [gcdf, Set.mem_Ioi.1 hu]
  refine (h.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  simp only [gc, ht, ite_true, Pi.neg_apply]
  rw [gev_pow_eq hξ ht]
  ring

theorem tendsto_gcdf_atTop {ξ : ℝ} (hξ : 0 < ξ) : Tendsto (gcdf ξ) atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => t ^ (-(1 / ξ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (one_div_pos.2 hξ)
  have h2 : Tendsto (fun t : ℝ => Real.exp (-(t ^ (-(1 / ξ))))) atTop (𝓝 1) := by
    have h' : Tendsto (fun t : ℝ => -(t ^ (-(1 / ξ)))) atTop (𝓝 0) := by simpa using h.neg
    have := (Real.continuous_exp.tendsto 0).comp h'
    simp only [Real.exp_zero] at this
    exact this.congr (fun t => rfl)
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp [gcdf, ht]

theorem tendsto_gcdf_nhdsGT {ξ : ℝ} (hξ : 0 < ξ) : Tendsto (gcdf ξ) (𝓝[>] 0) (𝓝 0) := by
  have h2 : Tendsto (fun s : ℝ => Real.exp (-s)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero
  have := h2.comp (tendsto_s_atTop hξ)
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [gcdf, Set.mem_Ioi.1 ht, Function.comp]

theorem integral_gc {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) : ∫ t, gc ξ t = ξ := by
  have hnn : ∀ t, 0 ≤ gc ξ t := fun t => by
    unfold gc; split_ifs <;> positivity
  have hint : IntegrableOn (fun t => (1 / ξ) * gc ξ t) (Set.Ioi 0) :=
    ((integrable_gc hξ hξ1).const_mul _).integrableOn
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (f := gcdf ξ)
    (f' := fun t => (1 / ξ) * gc ξ t) (m := 1)
    (by
      rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
      have h0 : gcdf ξ 0 = 0 := by simp [gcdf]
      rw [h0]; exact tendsto_gcdf_nhdsGT hξ)
    (fun t ht => hasDerivAt_gcdf_pos hξ ht) hint (tendsto_gcdf_atTop hξ)
  have h0 : gcdf ξ 0 = 0 := by simp [gcdf]
  rw [h0, sub_zero, integral_const_mul] at h
  have hzero : ∫ t in Set.Ioi 0, gc ξ t = ∫ t, gc ξ t := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    exact gc_of_nonpos ξ (not_lt.1 ht)
  rw [hzero] at h
  calc ∫ t, gc ξ t = ξ * (1 / ξ * ∫ t, gc ξ t) := by field_simp
    _ = ξ := by rw [h]; ring


theorem tendsto_gc_atBot (ξ : ℝ) : Tendsto (gc ξ) atBot (𝓝 0) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [eventually_le_atBot 0] with t ht
    exact (gc_of_nonpos ξ ht).symm)

theorem tendsto_gc_atTop {ξ : ℝ} (hξ : 0 < ξ) : Tendsto (gc ξ) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t ^ (-(1 / ξ) - 1)) atTop (𝓝 0) := by
    have := tendsto_rpow_neg_atTop (y := 1 / ξ + 1) (by positivity)
    convert this using 2; ring_nf
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop 1] with t ht
  have := abs_gc_tail hξ ht
  rw [one_mul] at this
  simpa [Real.norm_eq_abs] using this

theorem integral_gc'_eq {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) : ∫ t, gc' ξ t = 0 := by
  have := integral_of_hasDerivAt_of_tendsto (f := gc ξ) (f' := gc' ξ) (m := 0) (n := 0)
    (hasDerivAt_gc hξ) (integrable_gc' hξ hξ1) (tendsto_gc_atBot ξ) (tendsto_gc_atTop hξ)
  simpa using this

theorem tendsto_mul_gc_atTop {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun t => t * gc ξ t) atTop (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop (y := 1 / ξ) (by positivity)
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hs0 : 0 < t ^ (-(1 / ξ)) := Real.rpow_pos_of_pos ht _
  have hteq := t_eq_s hξ ht
  set s := t ^ (-(1 / ξ))
  simp only [gc, ht, ite_true, Real.norm_eq_abs]
  have k : t * s ^ (1 + ξ) = s := by
    rw [hteq, ← Real.rpow_add hs0]
    have : -ξ + (1 + ξ) = 1 := by ring
    rw [this, Real.rpow_one]
  have : t * (s ^ (1 + ξ) * Real.exp (-s)) = s * Real.exp (-s) := by
    calc t * (s ^ (1 + ξ) * Real.exp (-s)) = (t * s ^ (1 + ξ)) * Real.exp (-s) := by ring
      _ = s * Real.exp (-s) := by rw [k]
  rw [this, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right hs0.le (Real.exp_le_one_iff.2 (by linarith))

theorem integral_mul_gc'_eq {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ∫ t, t * gc' ξ t = -ξ := by
  have hd : ∀ t, HasDerivAt (fun t => t * gc ξ t) (gc ξ t + t * gc' ξ t) t := fun t => by
    have := (hasDerivAt_id' t).mul (hasDerivAt_gc hξ t)
    rw [one_mul] at this
    exact this
  have hint : Integrable (fun t => gc ξ t + t * gc' ξ t) :=
    (integrable_gc hξ hξ1).add (integrable_mul_gc' hξ hξ1)
  have hbot : Tendsto (fun t => t * gc ξ t) atBot (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_le_atBot 0] with t ht
      simp [gc_of_nonpos ξ ht])
  have := integral_of_hasDerivAt_of_tendsto hd hint hbot (tendsto_mul_gc_atTop hξ)
  rw [integral_add (integrable_gc hξ hξ1) (integrable_mul_gc' hξ hξ1),
    integral_gc hξ hξ1] at this
  linarith

end Domains.Biology.ShapeConformationalRatio.GevCore
