/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Moments.Variance
public import MathlibExt.Probability.Statistics.FisherInformation
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Fisher information for estimating conformational ratios from SHAPE data

A SHAPE reactivity at a position that is unpaired in one structure is a weighted sum of an
exponential (unpaired) and a generalized-extreme-value (center-paired) variable. This module
proves `shape_conformational_ratio_information_bound`, the statement of the target
`theorem_wanted` of the same name, with all five conjuncts.

Only the declarations of that statement are public: the densities, the sample space and the
sample density, `RegularEstimator`, `cramerRao_sample`, `sampleDensity_nonneg` and the main
theorem. Everything else is private to this module, in sections, in dependency order:

* the generalized-extreme-value density with positive shape and its score;
* the family of weighted sums, the zero mean and finiteness of its score (conjuncts 1 and 2);
* moments of sums of scores over independent coordinates, and independent samples (conjunct 4);
* the variance bounds of regular estimators (conjunct 5);
* the numerical enclosure `2.145 ≤ I(1/2) ≤ 2.155` (conjunct 3): an analysis of
  the density of the sum in the variable `y = exp ℓ`, bin and panel bounds for its Fisher integrand,
  tail bounds, a fixed-point interval computation on natural numbers, and its soundness. The
  computation is checked by the kernel (`decide +kernel`).
-/

section GevCore

/-! # The core of the generalized extreme value density -/


open MeasureTheory Filter Topology Real

noncomputable section
namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore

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

theorem tendsto_gc_nhdsGT {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (gc ξ) (𝓝[>] 0) (𝓝 0) := by
  have hT : Tendsto (fun s : ℝ => s ^ (1 + ξ) * Real.exp (-s)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 + ξ) 1 one_pos
  have h := hT.comp (tendsto_s_atTop hξ)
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
  have hT1 : Tendsto (fun s : ℝ => s ^ (2 + 2 * ξ) * Real.exp (-s)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 + 2 * ξ) 1 one_pos
  have h1 := hT1.comp (tendsto_s_atTop hξ)
  have hT2 : Tendsto (fun s : ℝ => s ^ (1 + 2 * ξ) * Real.exp (-s)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 + 2 * ξ) 1 one_pos
  have h2 := hT2.comp (tendsto_s_atTop hξ)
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
  have e1 : s ^ (2 + 2 * ξ) ≤ s ^ (1 + ξ) := Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith)
  have e2 : s ^ (1 + 2 * ξ) ≤ s ^ (1 + ξ) := Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith)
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
  have e1 : s ^ (2 + ξ) ≤ s ^ (1 + ξ) := Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith)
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

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore

end

end GevCore

section GevDensity

/-! # The generalized extreme value density with positive shape

For `0 < ξ ≤ 1`, `σ > 0` and `μ`, `gev ξ σ μ` is the density
`σ⁻¹ t ^ (-1 - 1/ξ) exp (-t ^ (-1/ξ))`, `t = 1 + ξ (x - μ)/σ > 0` (zero otherwise). -/


open MeasureTheory Filter Topology Real

noncomputable section

namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore

theorem integral_affine (f : ℝ → ℝ) {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    ∫ z, f (α * z + β) = |α⁻¹| * ∫ t, f t := by
  have h1 : ∫ z, f (α * z + β) = ∫ z, (fun w => f (α * w)) (z + β / α) := by
    congr 1; funext z; congr 1; field_simp
  rw [h1, integral_add_right_eq_self (fun w => f (α * w)) (β / α)]
  rw [Measure.integral_comp_mul_left f α]; simp

theorem integrable_affine {f : ℝ → ℝ} (hf : Integrable f) {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    Integrable (fun z => f (α * z + β)) := by
  have h1 : Integrable (fun w => f (α * w)) := hf.comp_mul_left' hα
  have := h1.comp_add_right (β / α)
  refine this.congr (Eventually.of_forall fun z => ?_)
  simp only; congr 1; field_simp

/- The GEV density with shape `ξ`, scale `σ` and location `μ`. -/
def gev (ξ σ μ x : ℝ) : ℝ := (1 / σ) * gc ξ (ξ / σ * x + (1 - ξ * μ / σ))

/- Its derivative. -/
def gev' (ξ σ μ x : ℝ) : ℝ := (1 / σ) * ((ξ / σ) * gc' ξ (ξ / σ * x + (1 - ξ * μ / σ)))

variable {ξ σ μ : ℝ}

theorem hasDerivAt_gev (hξ : 0 < ξ) (x : ℝ) : HasDerivAt (gev ξ σ μ) (gev' ξ σ μ x) x := by
  have h1 : HasDerivAt (fun x => ξ / σ * x + (1 - ξ * μ / σ)) (ξ / σ) x := by
    simpa using ((hasDerivAt_id' x).const_mul (ξ / σ)).add_const (1 - ξ * μ / σ)
  have h2 := (hasDerivAt_gc hξ _).comp x h1
  have := h2.const_mul (1 / σ)
  exact this.congr_deriv (by unfold gev'; ring)

theorem measurable_gev (hξ : 0 < ξ) : Measurable (gev ξ σ μ) :=
  (continuous_iff_continuousAt.2 fun t => (hasDerivAt_gev hξ t).continuousAt).measurable

theorem gev'_eq_deriv (hξ : 0 < ξ) : gev' ξ σ μ = deriv (gev ξ σ μ) := by
  funext t; exact (hasDerivAt_gev hξ t).deriv.symm

theorem measurable_gev' (hξ : 0 < ξ) : Measurable (gev' ξ σ μ) := by
  rw [gev'_eq_deriv hξ]; exact measurable_deriv _

theorem gev_nonneg (hσ : 0 < σ) (x : ℝ) : 0 ≤ gev ξ σ μ x := by
  unfold gev gc
  split_ifs
  · positivity
  · simp

theorem abs_gev_le (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (x : ℝ) : |gev ξ σ μ x| ≤ 25 / σ := by
  unfold gev
  rw [abs_mul, abs_of_pos (one_div_pos.2 hσ)]
  calc _ ≤ 1 / σ * 25 := mul_le_mul_of_nonneg_left (abs_gc_le _ hξ hξ1) (by positivity)
    _ = _ := by ring

theorem abs_gev'_le (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (x : ℝ) :
    |gev' ξ σ μ x| ≤ 1 / σ * (ξ / σ) * (25 * ((1 / ξ) + (1 + 1 / ξ))) := by
  unfold gev'
  rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.2 hσ), abs_of_pos (by positivity : 0 < ξ / σ)]
  calc 1 / σ * (ξ / σ * |gc' ξ _|) ≤ 1 / σ * (ξ / σ * (25 * ((1 / ξ) + (1 + 1 / ξ)))) := by
        gcongr; exact abs_gc'_le _ hξ hξ1
    _ = _ := by ring


theorem mul_gev'_eq (hσ : 0 < σ) (_hξ : 0 < ξ) (x : ℝ) :
    x * gev' ξ σ μ x = (1 / σ) * ((ξ / σ * x + (1 - ξ * μ / σ)) - (1 - ξ * μ / σ)) *
      gc' ξ (ξ / σ * x + (1 - ξ * μ / σ)) := by
  unfold gev'; field_simp; ring

theorem integrable_gev (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) : Integrable (gev ξ σ μ) :=
  (integrable_affine (integrable_gc hξ hξ1) (by positivity) _).const_mul (1 / σ)

theorem integrable_gev' (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) : Integrable (gev' ξ σ μ) :=
  ((integrable_affine (integrable_gc' hξ hξ1) (by positivity) _).const_mul (ξ / σ)).const_mul (1 /
      σ)

theorem integrable_mul_gev' (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) :
    Integrable (fun x => x * gev' ξ σ μ x) := by
  have h : Integrable (fun t => (t - (1 - ξ * μ / σ)) * gc' ξ t) :=
    (integrable_mul_gc' hξ hξ1).sub ((integrable_gc' hξ hξ1).const_mul (1 - ξ * μ / σ)) |>.congr
      (Eventually.of_forall fun t => by simp only [Pi.sub_apply]; ring)
  have := (integrable_affine h (by positivity : ξ / σ ≠ 0) (1 - ξ * μ / σ)).const_mul (1 / σ)
  refine this.congr (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [mul_gev'_eq hσ hξ]; ring

theorem abs_mul_gev'_le (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (x : ℝ) :
    |x * gev' ξ σ μ x| ≤ 1 / σ * (25 * ((1 / ξ) + (1 + 1 / ξ)) +
      |1 - ξ * μ / σ| * (25 * ((1 / ξ) + (1 + 1 / ξ)))) := by
  rw [mul_gev'_eq hσ hξ]
  set τ := ξ / σ * x + (1 - ξ * μ / σ)
  have h1 := abs_mul_gc'_le τ hξ hξ1
  have h2 := abs_gc'_le τ hξ hξ1
  have : (1 / σ) * (τ - (1 - ξ * μ / σ)) * gc' ξ τ =
      (1 / σ) * (τ * gc' ξ τ - (1 - ξ * μ / σ) * gc' ξ τ) := by ring
  rw [this, abs_mul, abs_of_pos (one_div_pos.2 hσ)]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (by positivity)
  rw [abs_mul (1 - ξ * μ / σ)]
  exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))

theorem integral_gev (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) : ∫ x, gev ξ σ μ x = 1 := by
  have : ∫ x, gev ξ σ μ x = (1 / σ) * ∫ x, gc ξ (ξ / σ * x + (1 - ξ * μ / σ)) := by
    unfold gev; rw [integral_const_mul]
  rw [this, integral_affine _ (by positivity) _, integral_gc hξ hξ1]
  have : |(ξ / σ)⁻¹| = σ / ξ := by
    rw [inv_div]; exact abs_of_pos (by positivity)
  rw [this]; field_simp

theorem integral_gev' (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) : ∫ x, gev' ξ σ μ x = 0 := by
  have : ∫ x, gev' ξ σ μ x =
      (1 / σ) * ((ξ / σ) * ∫ x, gc' ξ (ξ / σ * x + (1 - ξ * μ / σ))) := by
    unfold gev'; rw [integral_const_mul, integral_const_mul]
  rw [this, integral_affine _ (by positivity) _, integral_gc'_eq hξ hξ1]; simp

theorem integral_mul_gev' (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) :
    ∫ x, x * gev' ξ σ μ x = -1 := by
  set β := 1 - ξ * μ / σ
  have e : ∫ x, x * gev' ξ σ μ x =
      (1 / σ) * ∫ x, (fun t => (t - β) * gc' ξ t) (ξ / σ * x + β) := by
    rw [← integral_const_mul]
    congr 1; funext x; rw [mul_gev'_eq hσ hξ]; simp only [β]; ring
  rw [e, integral_affine (fun t => (t - β) * gc' ξ t) (by positivity) β]
  have hint : ∫ t, (t - β) * gc' ξ t = -ξ := by
    have : (fun t => (t - β) * gc' ξ t) = fun t => t * gc' ξ t - β * gc' ξ t := by
      funext t; ring
    rw [this, integral_sub (integrable_mul_gc' hξ hξ1) ((integrable_gc' hξ hξ1).const_mul β),
      integral_const_mul, integral_gc'_eq hξ hξ1, integral_mul_gc'_eq hξ hξ1]; ring
  rw [hint]
  have : |(ξ / σ)⁻¹| = σ / ξ := by
    rw [inv_div]; exact abs_of_pos (by positivity)
  rw [this]; field_simp

theorem tendsto_gev_atTop (hξ : 0 < ξ) (hσ : 0 < σ) : Tendsto (gev ξ σ μ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => ξ / σ * x + (1 - ξ * μ / σ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (by positivity : 0 < ξ / σ))
  have h := (tendsto_gc_atTop hξ).comp h1
  have h2 := h.const_mul (1 / σ)
  rw [mul_zero] at h2
  exact h2

theorem tendsto_gev_atBot (hξ : 0 < ξ) (hσ : 0 < σ) : Tendsto (gev ξ σ μ) atBot (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => ξ / σ * x + (1 - ξ * μ / σ)) atBot atBot :=
    tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atBot (by positivity : 0 < ξ / σ))
  have h := (tendsto_gc_atBot ξ).comp h1
  have h2 := h.const_mul (1 / σ)
  rw [mul_zero] at h2
  exact h2

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore

end

end GevDensity

section Family

/-! # The one-parameter family of weighted sums

For `0 < q < 1`, the density of `q X₁ + (1 - q) X₂` with `X₁` exponential and `X₂` GEV is
`x ↦ ∫ s, w s * H q x s`, `H q x s = g ((x - q s)/(1 - q)) / (1 - q)`, `w` the exponential
density. -/


open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore

variable {lam r ξ σ μ : ℝ}

theorem exponentialPDFReal_eq (r x : ℝ) :
    exponentialPDFReal r x = if 0 ≤ x then r * Real.exp (-(r * x)) else 0 := by
  rw [exponentialPDFReal, gammaPDFReal]
  simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]

theorem exponentialPDFReal_nonneg' (hr : 0 ≤ r) (x : ℝ) : 0 ≤ exponentialPDFReal r x := by
  rw [exponentialPDFReal_eq]; split_ifs <;> positivity

theorem integrable_exponentialPDFReal (hr : 0 < r) : Integrable (exponentialPDFReal r) := by
  have h := lintegral_exponentialPDF_eq_one hr
  refine ⟨(measurable_exponentialPDFReal r).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (exponentialPDFReal_nonneg' hr.le))]
  simp only [exponentialPDF] at h
  rw [h]; exact ENNReal.one_lt_top

theorem integrable_mul_exponentialPDFReal (hr : 0 < r) :
    Integrable (fun s => s * exponentialPDFReal r s) := by
  have h1 : IntegrableOn (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-r * x ^ (1 : ℝ))) (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) one_pos hr
  have h2 : IntegrableOn (fun x : ℝ => x * (r * Real.exp (-(r * x)))) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun (h1.const_mul r) (fun x _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_one]; ring_nf
  have h3 : Integrable (Set.indicator (Set.Ioi 0) (fun x : ℝ => x * (r * Real.exp (-(r * x))))) :=
    (integrable_indicator_iff measurableSet_Ioi).2 h2
  refine h3.congr (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [exponentialPDFReal_eq]
  by_cases hx : 0 < x
  · simp [Set.indicator, hx, hx.le]
  · rcases (not_lt.1 hx).eq_or_lt with h | h
    · simp [h]
    · simp [Set.indicator, hx, not_le.2 h]

/- The integrand of the family: `g ((x - q s)/(1 - q)) / (1 - q)`. -/
def Hq (ξ σ μ q x s : ℝ) : ℝ := gev ξ σ μ ((x - q * s) / (1 - q)) / (1 - q)

/- Its derivative in `q`: `(g' (z) (z - s) + g z) / (1 - q)^2`. -/
def Hq' (ξ σ μ q x s : ℝ) : ℝ :=
  (gev' ξ σ μ ((x - q * s) / (1 - q)) * ((x - q * s) / (1 - q) - s) +
    gev ξ σ μ ((x - q * s) / (1 - q))) / (1 - q) ^ 2

theorem hasDerivAt_Hq (hξ : 0 < ξ) {q : ℝ} (hq : q < 1) (x s : ℝ) :
    HasDerivAt (fun q => Hq ξ σ μ q x s) (Hq' ξ σ μ q x s) q := by
  have hd : 1 - q ≠ 0 := by linarith
  have hz : HasDerivAt (fun q : ℝ => (x - q * s) / (1 - q)) ((x - s) / (1 - q) ^ 2) q := by
    have h1 : HasDerivAt (fun q : ℝ => x - q * s) (-s) q := by
      simpa using ((hasDerivAt_id' q).mul_const s).const_sub x
    have h2 : HasDerivAt (fun q : ℝ => 1 - q) (-1) q := by
      simpa using (hasDerivAt_id' q).const_sub 1
    have := h1.div h2 hd
    refine this.congr_deriv ?_
    field_simp; ring
  have hg := (hasDerivAt_gev (σ := σ) (μ := μ) hξ ((x - q * s) / (1 - q))).comp q hz
  have hi : HasDerivAt (fun q : ℝ => 1 - q) (-1) q := by
    simpa using (hasDerivAt_id' q).const_sub 1
  have := hg.div hi hd
  have hzs : (x - q * s) / (1 - q) - s = (x - s) / (1 - q) := by field_simp; ring
  refine this.congr_deriv ?_
  unfold Hq'
  rw [hzs]
  simp only [Function.comp_apply]
  field_simp
  ring


theorem measurable_Hq (hξ : 0 < ξ) (q x : ℝ) : Measurable (fun s => Hq ξ σ μ q x s) := by
  unfold Hq
  exact ((measurable_gev hξ).comp (by fun_prop)).div_const _

theorem measurable_Hq' (hξ : 0 < ξ) (q x : ℝ) : Measurable (fun s => Hq' ξ σ μ q x s) := by
  unfold Hq'
  have h1 := measurable_gev' (σ := σ) (μ := μ) hξ
  have h2 := measurable_gev (σ := σ) (μ := μ) hξ
  exact (((h1.comp (by fun_prop : Measurable fun s : ℝ => (x - q * s) / (1 - q))).mul
    (by fun_prop)).add (h2.comp (by fun_prop))).div_const _

/- The bound for the derivative of the integrand. -/
theorem abs_Hq'_le (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) {q δ : ℝ} (hδ : 0 < δ)
    (hq : δ ≤ 1 - q) (x s : ℝ) :
    |Hq' ξ σ μ q x s| ≤
      (1 / σ * (25 * ((1 / ξ) + (1 + 1 / ξ)) + |1 - ξ * μ / σ| * (25 * ((1 / ξ) + (1 + 1 / ξ)))) +
        |s| * (1 / σ * (ξ / σ) * (25 * ((1 / ξ) + (1 + 1 / ξ)))) + 25 / σ) / δ ^ 2 := by
  unfold Hq'
  set z := (x - q * s) / (1 - q)
  have h2 := abs_mul_gev'_le (μ := μ) hξ hξ1 hσ z
  have h1 := abs_gev'_le (μ := μ) hξ hξ1 hσ z
  have h0 := abs_gev_le (μ := μ) hξ hξ1 hσ z
  have hpos : 0 < 1 - q := lt_of_lt_of_le hδ hq
  rw [abs_div, abs_of_pos (by positivity : 0 < (1 - q) ^ 2)]
  have hnum : |gev' ξ σ μ z * (z - s) + gev ξ σ μ z| ≤
      (1 / σ * (25 * ((1 / ξ) + (1 + 1 / ξ)) + |1 - ξ * μ / σ| * (25 * ((1 / ξ) + (1 + 1 / ξ)))) +
        |s| * (1 / σ * (ξ / σ) * (25 * ((1 / ξ) + (1 + 1 / ξ)))) + 25 / σ) := by
    have e : gev' ξ σ μ z * (z - s) + gev ξ σ μ z =
        z * gev' ξ σ μ z - s * gev' ξ σ μ z + gev ξ σ μ z := by ring
    rw [e]
    calc _ ≤ |z * gev' ξ σ μ z| + |s * gev' ξ σ μ z| + |gev ξ σ μ z| := by
          refine (abs_add_le _ _).trans ?_
          gcongr; exact abs_sub _ _
      _ ≤ _ := by
          rw [abs_mul s]
          gcongr
  have hB := le_trans (abs_nonneg _) hnum
  have hd2 : δ ^ 2 ≤ (1 - q) ^ 2 := by gcongr
  refine (div_le_div_of_nonneg_right hnum (by positivity)).trans ?_
  exact div_le_div_of_nonneg_left hB (by positivity) hd2


theorem abs_Hq_le (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) {q δ : ℝ} (hδ : 0 < δ)
    (hq : δ ≤ 1 - q) (x s : ℝ) : |Hq ξ σ μ q x s| ≤ (25 / σ) / δ := by
  unfold Hq
  have hpos : 0 < 1 - q := lt_of_lt_of_le hδ hq
  rw [abs_div, abs_of_pos hpos]
  calc _ ≤ (25 / σ) / (1 - q) := by
        gcongr; exact abs_gev_le (μ := μ) hξ hξ1 hσ _
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hδ hq

/- Differentiation of the family under the integral sign, at every `x`. -/
theorem hasDerivAt_family (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (hlam : 0 < lam)
    {p : ℝ} (hp1 : p < 1) (x : ℝ) :
    Integrable (fun s => exponentialPDFReal lam s * Hq' ξ σ μ p x s) ∧
      HasDerivAt (fun q => ∫ s, exponentialPDFReal lam s * Hq ξ σ μ q x s)
        (∫ s, exponentialPDFReal lam s * Hq' ξ σ μ p x s) p := by
  set δ : ℝ := (1 - p) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  set w := exponentialPDFReal lam with hw
  have hw0 : ∀ s, 0 ≤ w s := exponentialPDFReal_nonneg' hlam.le
  set A := 1 / σ * (25 * ((1 / ξ) + (1 + 1 / ξ)) + |1 - ξ * μ / σ| * (25 * ((1 / ξ) + (1 + 1 / ξ))))
  set K1 := 1 / σ * (ξ / σ) * (25 * ((1 / ξ) + (1 + 1 / ξ)))
  set C := 25 / σ
  have hbound_int : Integrable (fun s => w s * ((A + C) + |s| * K1) / δ ^ 2) := by
    have h1 := (integrable_exponentialPDFReal hlam).const_mul ((A + C) / δ ^ 2)
    have h2 := ((integrable_mul_exponentialPDFReal hlam).norm.const_mul (K1 / δ ^ 2))
    refine (h1.add h2).congr (Eventually.of_forall fun s => ?_)
    have hw0' : 0 ≤ exponentialPDFReal lam s := hw0 s
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0']
    field_simp
    ring
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun q s => w s * Hq ξ σ μ q x s) (F' := fun q s => w s * Hq' ξ σ μ q x s)
    (bound := fun s => w s * ((A + C) + |s| * K1) / δ ^ 2) (Metric.ball_mem_nhds p hδ)
    ?_ ?_ ?_ ?_ hbound_int ?_
  · exact Eventually.of_forall fun q =>
      ((measurable_exponentialPDFReal lam).mul (measurable_Hq hξ q x)).aestronglyMeasurable
  · have hp' : δ ≤ 1 - p := by rw [hδdef]; linarith
    refine Integrable.mono' ((integrable_exponentialPDFReal hlam).mul_const (C / δ))
      ((measurable_exponentialPDFReal lam).mul (measurable_Hq hξ p x)).aestronglyMeasurable
      (Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 s)]
    exact mul_le_mul_of_nonneg_left (abs_Hq_le hξ hξ1 hσ hδ hp' x s) (hw0 s)
  · exact ((measurable_exponentialPDFReal lam).mul (measurable_Hq' hξ p x)).aestronglyMeasurable
  · refine Eventually.of_forall fun s q hq => ?_
    have hq1 : δ ≤ 1 - q := by
      have := (Metric.mem_ball.1 hq); rw [Real.dist_eq, abs_lt] at this; rw [hδdef] at *; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 s)]
    have := abs_Hq'_le (μ := μ) hξ hξ1 hσ hδ hq1 x s
    calc w s * |Hq' ξ σ μ q x s| ≤ w s * ((A + |s| * K1 + C) / δ ^ 2) :=
          mul_le_mul_of_nonneg_left this (hw0 s)
      _ = _ := by ring
  · refine Eventually.of_forall fun s q hq => ?_
    have hq1 : q < 1 := by
      have := (Metric.mem_ball.1 hq); rw [Real.dist_eq, abs_lt] at this; rw [hδdef] at *; linarith
    exact (hasDerivAt_Hq hξ hq1 x s).const_mul (w s)

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore

end

end Family

section Score

/-! # The score of the family has mean zero -/


open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore

variable {lam r ξ σ μ : ℝ}

/- The numerator in `Hq'`, as a function of `z`. -/
def Phi (ξ σ μ s z : ℝ) : ℝ := gev' ξ σ μ z * (z - s) + gev ξ σ μ z

theorem Hq'_eq (p x s : ℝ) :
    Hq' ξ σ μ p x s = Phi ξ σ μ s ((x - p * s) / (1 - p)) / (1 - p) ^ 2 := rfl

theorem integrable_Phi (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (s : ℝ) :
    Integrable (Phi ξ σ μ s) := by
  have h1 := integrable_mul_gev' (μ := μ) hξ hξ1 hσ
  have h2 := (integrable_gev' (μ := μ) hξ hξ1 hσ).const_mul s
  have h3 := integrable_gev (μ := μ) hξ hξ1 hσ
  refine ((h1.sub h2).add h3).congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, Phi]; ring

theorem integral_Phi (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (s : ℝ) :
    ∫ z, Phi ξ σ μ s z = 0 := by
  have h1 := integrable_mul_gev' (μ := μ) hξ hξ1 hσ
  have h2 := (integrable_gev' (μ := μ) hξ hξ1 hσ).const_mul s
  have h3 := integrable_gev (μ := μ) hξ hξ1 hσ
  have e2 : ∫ z, Phi ξ σ μ s z = ∫ z, ((z * gev' ξ σ μ z - s * gev' ξ σ μ z) + gev ξ σ μ z) := by
    congr 1; funext z; simp only [Phi]; ring
  have h12 : Integrable (fun z => z * gev' ξ σ μ z - s * gev' ξ σ μ z) := h1.sub h2
  rw [e2, integral_add h12 h3, integral_sub h1 h2, integral_const_mul,
    integral_mul_gev' hξ hξ1 hσ, integral_gev' hξ hξ1 hσ, integral_gev hξ hξ1 hσ]
  ring

theorem integrable_Hq'_x (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) {p : ℝ} (hp : p < 1) (s : ℝ) :
    Integrable (fun x => Hq' ξ σ μ p x s) := by
  have hα : (1 / (1 - p)) ≠ 0 := by
    have : 0 < 1 - p := by linarith
    positivity
  have := (integrable_affine (integrable_Phi (μ := μ) hξ hξ1 hσ s) hα (-(p * s) / (1 -
      p))).div_const
    ((1 - p) ^ 2)
  refine this.congr (Eventually.of_forall fun x => ?_)
  have h1p : (1 - p) ≠ 0 := by linarith
  simp only [Hq'_eq]
  congr 2; field_simp; ring

theorem integral_Hq'_x (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) {p : ℝ} (hp : p < 1) (s : ℝ) :
    ∫ x, Hq' ξ σ μ p x s = 0 := by
  have h1p : (1 - p) ≠ 0 := by linarith
  have hα : (1 / (1 - p)) ≠ 0 := by
    have : 0 < 1 - p := by linarith
    positivity
  have e : (fun x => Hq' ξ σ μ p x s) =
      fun x => (fun z => Phi ξ σ μ s z / (1 - p) ^ 2) (1 / (1 - p) * x + (-(p * s) / (1 - p))) := by
    funext x; simp only [Hq'_eq]; congr 2; field_simp; ring
  rw [e, integral_affine (fun z => Phi ξ σ μ s z / (1 - p) ^ 2) hα (-(p * s) / (1 - p)),
    integral_div, integral_Phi hξ hξ1 hσ]; simp


theorem measurable_Hq'_prod (hξ : 0 < ξ) (p : ℝ) :
    Measurable (fun z : ℝ × ℝ => Hq' ξ σ μ p z.1 z.2) := by
  unfold Hq'
  have h1 := measurable_gev' (σ := σ) (μ := μ) hξ
  have h2 := measurable_gev (σ := σ) (μ := μ) hξ
  have hz : Measurable fun z : ℝ × ℝ => (z.1 - p * z.2) / (1 - p) := by fun_prop
  exact (((h1.comp hz).mul (hz.sub measurable_snd)).add (h2.comp hz)).div_const _

/- The `L¹` size in `x` of `Φ_s`, bounded affinely in `|s|`. -/
theorem integral_abs_Phi_le (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (s : ℝ) :
    ∫ z, |Phi ξ σ μ s z| ≤ ((∫ z, |z * gev' ξ σ μ z|) + ∫ z, |gev ξ σ μ z|) +
      |s| * ∫ z, |gev' ξ σ μ z| := by
  have h1 := (integrable_mul_gev' (μ := μ) hξ hξ1 hσ).abs
  have h2 := (integrable_gev' (μ := μ) hξ hξ1 hσ).abs
  have h3 := (integrable_gev (μ := μ) hξ hξ1 hσ).abs
  have hP := (integrable_Phi (μ := μ) hξ hξ1 hσ s).abs
  have hb : Integrable (fun z => |z * gev' ξ σ μ z| + |s| * |gev' ξ σ μ z| + |gev ξ σ μ z|) :=
    (h1.add (h2.const_mul |s|)).add h3
  calc ∫ z, |Phi ξ σ μ s z| ≤ ∫ z, (|z * gev' ξ σ μ z| + |s| * |gev' ξ σ μ z| + |gev ξ σ μ z|) := by
        refine integral_mono hP hb fun z => ?_
        have e : Phi ξ σ μ s z = z * gev' ξ σ μ z - s * gev' ξ σ μ z + gev ξ σ μ z := by
          simp only [Phi]; ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_sub _ _).trans ?_
        rw [abs_mul s]
    _ = _ := by
        have h2' : Integrable (fun z => |s| * |gev' ξ σ μ z|) := h2.const_mul |s|
        have h12 : Integrable (fun z => |z * gev' ξ σ μ z| + |s| * |gev' ξ σ μ z|) := h1.add h2'
        rw [integral_add h12 h3, integral_add h1 h2', integral_const_mul]
        ring


theorem integral_abs_Hq'_x (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) {p : ℝ} (hp : p < 1) (s : ℝ) :
    ∫ x, |Hq' ξ σ μ p x s| ≤
      (((∫ z, |z * gev' ξ σ μ z|) + ∫ z, |gev ξ σ μ z|) + |s| * ∫ z, |gev' ξ σ μ z|) /
        (1 - p) := by
  have h1p : 0 < 1 - p := by linarith
  have hα : (1 / (1 - p)) ≠ 0 := by positivity
  have e : (fun x => |Hq' ξ σ μ p x s|) =
      fun x => (fun z => |Phi ξ σ μ s z| / (1 - p) ^ 2)
        (1 / (1 - p) * x + (-(p * s) / (1 - p))) := by
    funext x
    simp only [Hq'_eq]
    rw [abs_div, abs_of_pos (by positivity : 0 < (1 - p) ^ 2)]
    congr 3; field_simp; ring
  rw [e, integral_affine (fun z => |Phi ξ σ μ s z| / (1 - p) ^ 2) hα (-(p * s) / (1 - p)),
    integral_div]
  have : |(1 / (1 - p))⁻¹| = 1 - p := by
    rw [one_div, inv_inv]; exact abs_of_pos h1p
  rw [this]
  have hb := integral_abs_Phi_le (μ := μ) hξ hξ1 hσ s
  calc (1 - p) * ((∫ z, |Phi ξ σ μ s z|) / (1 - p) ^ 2)
      = (∫ z, |Phi ξ σ μ s z|) / (1 - p) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hb h1p.le

theorem integrable_family_prod (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (hlam : 0 < lam)
    {p : ℝ} (hp : p < 1) :
    Integrable (fun z : ℝ × ℝ => exponentialPDFReal lam z.2 * Hq' ξ σ μ p z.1 z.2)
      (volume.prod volume) := by
  have hmeas : Measurable (fun z : ℝ × ℝ => exponentialPDFReal lam z.2 * Hq' ξ σ μ p z.1 z.2) :=
    ((measurable_exponentialPDFReal lam).comp measurable_snd).mul (measurable_Hq'_prod hξ p)
  have hw0 : ∀ s, 0 ≤ exponentialPDFReal lam s := exponentialPDFReal_nonneg' hlam.le
  have h1p : 0 < 1 - p := by linarith
  rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun s => ?_, ?_⟩
  · change Integrable (fun x : ℝ => exponentialPDFReal lam s * Hq' ξ σ μ p x s)
    exact (integrable_Hq'_x (μ := μ) hξ hξ1 hσ hp s).const_mul _
  · set a0 := (∫ z, |z * gev' ξ σ μ z|) + ∫ z, |gev ξ σ μ z|
    set a1 := ∫ z, |gev' ξ σ μ z|
    have hbound : Integrable (fun s => (exponentialPDFReal lam s * (a0 + |s| * a1)) / (1 - p)) := by
      have h1 := (integrable_exponentialPDFReal hlam).const_mul (a0 / (1 - p))
      have h2 := (integrable_mul_exponentialPDFReal hlam).norm.const_mul (a1 / (1 - p))
      refine (h1.add h2).congr (Eventually.of_forall fun s => ?_)
      have hw0' := hw0 s
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0']
      field_simp
    refine Integrable.mono' hbound ?_ (Eventually.of_forall fun s => ?_)
    · exact (hmeas.stronglyMeasurable.norm.integral_prod_left).aestronglyMeasurable
    · have hw0' := hw0 s
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0']
      rw [integral_const_mul]
      have := integral_abs_Hq'_x (μ := μ) hξ hξ1 hσ hp s
      calc exponentialPDFReal lam s * ∫ x, |Hq' ξ σ μ p x s|
          ≤ exponentialPDFReal lam s * ((a0 + |s| * a1) / (1 - p)) :=
            mul_le_mul_of_nonneg_left this hw0'
        _ = _ := by ring

/- The score has mean zero. -/
theorem integral_family_deriv (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (hlam : 0 < lam)
    {p : ℝ} (hp : p < 1) :
    ∫ x, ∫ s, exponentialPDFReal lam s * Hq' ξ σ μ p x s = 0 := by
  have hf := integrable_family_prod (lam := lam) (μ := μ) hξ hξ1 hσ hlam hp
  have := integral_integral_swap (f := fun x s => exponentialPDFReal lam s * Hq' ξ σ μ p x s)
    (μ := volume) (ν := volume) hf
  rw [this]
  simp [integral_const_mul, integral_Hq'_x hξ hξ1 hσ hp]

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore

end

end Score

section GevScore

/-! # The Fisher integrand of the GEV core -/


open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore

variable {ξ σ μ : ℝ}

/- `gc'² / gc`. -/
def R0 (ξ t : ℝ) : ℝ := gc' ξ t ^ 2 / gc ξ t

theorem R0_of_nonpos (ξ : ℝ) {t : ℝ} (ht : t ≤ 0) : R0 ξ t = 0 := by
  simp [R0, gc'_of_nonpos ξ ht]

theorem R0_pos_eq {ξ t : ℝ} (hξ : 0 < ξ) (ht : 0 < t) :
    R0 ξ t = Real.exp (-(t ^ (-(1 / ξ)))) * (t ^ (-(1 / ξ))) ^ (1 + 3 * ξ) *
      ((1 / ξ) * t ^ (-(1 / ξ)) - (1 + 1 / ξ)) ^ 2 := by
  have hs0 : 0 < t ^ (-(1 / ξ)) := Real.rpow_pos_of_pos ht _
  set s := t ^ (-(1 / ξ))
  have e1 : s ^ (2 + 2 * ξ) = s * s ^ (1 + 2 * ξ) := by
    rw [← Real.rpow_one_add' hs0.le (by linarith)]; congr 1; ring
  have e2 : s ^ (1 + 2 * ξ) * s ^ (1 + 2 * ξ) = s ^ (1 + 3 * ξ) * s ^ (1 + ξ) := by
    rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]; congr 1; ring
  have hP : 0 < s ^ (1 + ξ) := Real.rpow_pos_of_pos hs0 _
  have hE := Real.exp_pos (-s)
  have hg : gc ξ t = s ^ (1 + ξ) * Real.exp (-s) := by simp [gc, ht, s]
  have hg' : gc' ξ t = Real.exp (-s) * (s ^ (1 + 2 * ξ) * (1 / ξ * s - (1 + 1 / ξ))) := by
    simp only [gc', ht, ite_true]; rw [e1]; ring
  rw [R0, hg, hg', div_eq_iff (by positivity)]
  calc _ = Real.exp (-s) ^ 2 * (s ^ (1 + 2 * ξ) * s ^ (1 + 2 * ξ)) * (1 / ξ * s - (1 + 1 / ξ)) ^ 2
      := by
        ring
    _ = _ := by rw [e2]; ring


theorem rpow_mul_exp_neg_le6 {b s : ℝ} (hb : b ≤ 6) (hb0 : 0 ≤ b) (hs : 0 < s) :
    s ^ b * Real.exp (-s) ≤ 721 := by
  have h1 : s ^ b ≤ 1 + s ^ 6 := by
    rcases le_total s 1 with h | h
    · have := Real.rpow_le_one hs.le h hb0
      nlinarith [pow_nonneg hs.le 6]
    · have := Real.rpow_le_rpow_of_exponent_le h hb
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
      linarith
  have h2 : s ^ 6 * Real.exp (-s) ≤ 720 := by
    have h := Real.pow_div_factorial_le_exp s hs.le 6
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos s)]
    norm_num [Nat.factorial] at h
    nlinarith [Real.exp_pos s]
  have h3 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-s)).le
  nlinarith

theorem R0_nonneg (ξ t : ℝ) : 0 ≤ R0 ξ t := by
  unfold R0 gc
  split_ifs
  · positivity
  · simp

theorem R0_le {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (t : ℝ) :
    R0 ξ t ≤ 2 * (1 / ξ) ^ 2 * 721 + 2 * (1 + 1 / ξ) ^ 2 * 721 := by
  by_cases ht : 0 < t
  · rw [R0_pos_eq hξ ht]
    have hs0 : 0 < t ^ (-(1 / ξ)) := Real.rpow_pos_of_pos ht _
    set s := t ^ (-(1 / ξ))
    have hb1 := rpow_mul_exp_neg_le6 (b := 3 + 3 * ξ) (s := s) (by linarith) (by linarith) hs0
    have hb2 := rpow_mul_exp_neg_le6 (b := 1 + 3 * ξ) (s := s) (by linarith) (by linarith) hs0
    have e1 : s ^ (3 + 3 * ξ) = s ^ (2 : ℕ) * s ^ (1 + 3 * ξ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hs0]; congr 1; push_cast; ring
    have hK : ((1 / ξ) * s - (1 + 1 / ξ)) ^ 2 ≤ 2 * (1 / ξ) ^ 2 * s ^ 2 + 2 * (1 + 1 / ξ) ^ 2 := by
      nlinarith [sq_nonneg ((1 / ξ) * s + (1 + 1 / ξ))]
    have hp : 0 ≤ s ^ (1 + 3 * ξ) * Real.exp (-s) := by positivity
    calc Real.exp (-s) * s ^ (1 + 3 * ξ) * ((1 / ξ) * s - (1 + 1 / ξ)) ^ 2
        = (s ^ (1 + 3 * ξ) * Real.exp (-s)) * ((1 / ξ) * s - (1 + 1 / ξ)) ^ 2 := by ring
      _ ≤ (s ^ (1 + 3 * ξ) * Real.exp (-s)) *
            (2 * (1 / ξ) ^ 2 * s ^ 2 + 2 * (1 + 1 / ξ) ^ 2) := mul_le_mul_of_nonneg_left hK hp
      _ = 2 * (1 / ξ) ^ 2 * (s ^ (3 + 3 * ξ) * Real.exp (-s)) +
            2 * (1 + 1 / ξ) ^ 2 * (s ^ (1 + 3 * ξ) * Real.exp (-s)) := by rw [e1]; ring
      _ ≤ _ := by
          gcongr
  · rw [R0_of_nonpos ξ (not_lt.1 ht)]; positivity


theorem R0_tail {ξ t : ℝ} (hξ : 0 < ξ) (ht : 1 ≤ t) :
    R0 ξ t ≤ (1 + 2 * (1 / ξ)) ^ 2 * t ^ (-(1 / ξ) - 3) := by
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  rw [R0_pos_eq hξ ht0]
  have hs0 : 0 < t ^ (-(1 / ξ)) := Real.rpow_pos_of_pos ht0 _
  have hs1 := s_le_one hξ ht
  set s := t ^ (-(1 / ξ)) with hs
  have hpow : s ^ (1 + 3 * ξ) = t ^ (-(1 / ξ) - 3) := by
    rw [hs, ← Real.rpow_mul ht0.le]; congr 1; field_simp; ring
  have ha : (0 : ℝ) ≤ 1 / ξ := by positivity
  have hK : ((1 / ξ) * s - (1 + 1 / ξ)) ^ 2 ≤ (1 + 2 * (1 / ξ)) ^ 2 := by
    have h1 : -(1 + 2 * (1 / ξ)) ≤ (1 / ξ) * s - (1 + 1 / ξ) := by nlinarith
    have h2 : (1 / ξ) * s - (1 + 1 / ξ) ≤ 1 + 2 * (1 / ξ) := by nlinarith
    nlinarith
  have hE : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hp : 0 ≤ s ^ (1 + 3 * ξ) := by positivity
  rw [← hpow]
  calc Real.exp (-s) * s ^ (1 + 3 * ξ) * ((1 / ξ) * s - (1 + 1 / ξ)) ^ 2
      ≤ 1 * s ^ (1 + 3 * ξ) * (1 + 2 * (1 / ξ)) ^ 2 := by gcongr
    _ = _ := by ring

theorem measurable_R0 (hξ : 0 < ξ) : Measurable (R0 ξ) :=
  ((measurable_gc' hξ).pow_const 2).div (measurable_gc hξ)

theorem integrable_R0 (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) : Integrable (R0 ξ) := by
  refine integrable_of_tail (c := -(1 / ξ) - 3) (B := 2 * (1 / ξ) ^ 2 * 721 + 2 * (1 + 1 / ξ) ^ 2 *
      721)
    (K := (1 + 2 * (1 / ξ)) ^ 2) ?_ (measurable_R0 hξ).aestronglyMeasurable
    (fun t ht => R0_of_nonpos ξ ht) (fun t => ?_) (fun t ht => ?_)
  · have : 0 < 1 / ξ := one_div_pos.2 hξ
    linarith
  · rw [abs_of_nonneg (R0_nonneg ξ t)]; exact R0_le hξ hξ1 t
  · rw [abs_of_nonneg (R0_nonneg ξ t)]; exact R0_tail hξ ht

theorem integrable_sq_mul_R0 (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) : Integrable (fun t => t ^ 2 * R0 ξ t) := by
  refine integrable_of_tail (c := -(1 / ξ) - 1)
    (B := 2 * (1 / ξ) ^ 2 * 721 + 2 * (1 + 1 / ξ) ^ 2 * 721 + (1 + 2 * (1 / ξ)) ^ 2)
    (K := (1 + 2 * (1 / ξ)) ^ 2) ?_
    ((measurable_id.pow_const 2).mul (measurable_R0 hξ)).aestronglyMeasurable
    (fun t ht => by simp [R0_of_nonpos ξ ht]) (fun t => ?_) (fun t ht => ?_)
  · have : 0 < 1 / ξ := one_div_pos.2 hξ
    linarith
  · rw [abs_of_nonneg (mul_nonneg (sq_nonneg t) (R0_nonneg ξ t))]
    by_cases h1 : 1 ≤ t
    · have ht0 : 0 < t := lt_of_lt_of_le one_pos h1
      have := R0_tail hξ h1
      have e : t ^ 2 * t ^ (-(1 / ξ) - 3) = t ^ (-(1 / ξ) - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add ht0]; congr 1; push_cast; ring
      have hle : t ^ (-(1 / ξ) - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h1 (by have : 0 < 1 / ξ := one_div_pos.2 hξ; linarith)
      calc t ^ 2 * R0 ξ t ≤ t ^ 2 * ((1 + 2 * (1 / ξ)) ^ 2 * t ^ (-(1 / ξ) - 3)) :=
            mul_le_mul_of_nonneg_left this (sq_nonneg t)
        _ = (1 + 2 * (1 / ξ)) ^ 2 * t ^ (-(1 / ξ) - 1) := by rw [← e]; ring
        _ ≤ (1 + 2 * (1 / ξ)) ^ 2 * 1 := by gcongr
        _ ≤ _ := by
            have := R0_le hξ hξ1 0
            have h0 := R0_nonneg ξ 0
            nlinarith
    · push Not at h1
      by_cases h0 : 0 ≤ t
      · have : t ^ 2 ≤ 1 := by nlinarith
        calc t ^ 2 * R0 ξ t ≤ 1 * R0 ξ t := mul_le_mul_of_nonneg_right this (R0_nonneg ξ t)
          _ ≤ _ := by
            have := R0_le hξ hξ1 t
            nlinarith [sq_nonneg (1 + 2 * (1 / ξ))]
      · push Not at h0
        rw [R0_of_nonpos ξ h0.le]; simp only [mul_zero, one_div, inv_pow]
        positivity
  · rw [abs_of_nonneg (mul_nonneg (sq_nonneg t) (R0_nonneg ξ t))]
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
    have := R0_tail hξ ht
    have e : t ^ 2 * t ^ (-(1 / ξ) - 3) = t ^ (-(1 / ξ) - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ht0]; congr 1; push_cast; ring
    calc t ^ 2 * R0 ξ t ≤ t ^ 2 * ((1 + 2 * (1 / ξ)) ^ 2 * t ^ (-(1 / ξ) - 3)) :=
          mul_le_mul_of_nonneg_left this (sq_nonneg t)
      _ = _ := by rw [← e]; ring


theorem gc_pos {ξ t : ℝ} (ht : 0 < t) : 0 < gc ξ t := by
  unfold gc; simp only [ht, ite_true]; positivity

theorem gc'_eq_zero_of_gc_eq_zero {ξ t : ℝ} (h : gc ξ t = 0) : gc' ξ t = 0 := by
  by_cases ht : 0 < t
  · exact absurd h (gc_pos ht).ne'
  · exact gc'_of_nonpos ξ (not_lt.1 ht)

theorem gev'_eq_zero_of_gev_eq_zero (hσ : 0 < σ) {z : ℝ} (h : gev ξ σ μ z = 0) :
    gev' ξ σ μ z = 0 := by
  unfold gev at h
  have h0 : gc ξ (ξ / σ * z + (1 - ξ * μ / σ)) = 0 := by
    rcases mul_eq_zero.1 h with h | h
    · exfalso; have : 0 < 1 / σ := one_div_pos.2 hσ; linarith
    · exact h
  unfold gev'; rw [gc'_eq_zero_of_gc_eq_zero h0]; simp

/- `gev'² / gev`. -/
def Rg (ξ σ μ z : ℝ) : ℝ := gev' ξ σ μ z ^ 2 / gev ξ σ μ z

theorem Rg_eq (ξ σ μ z : ℝ) :
    Rg ξ σ μ z = (1 / σ) * (ξ / σ) ^ 2 * R0 ξ (ξ / σ * z + (1 - ξ * μ / σ)) := by
  unfold Rg R0 gev gev'
  by_cases h : gc ξ (ξ / σ * z + (1 - ξ * μ / σ)) = 0
  · simp [h]
  · by_cases hσ : σ = 0
    · simp [hσ]
    · field_simp

theorem integrable_Rg (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) : Integrable (Rg ξ σ μ) := by
  have := (integrable_affine (integrable_R0 hξ hξ1) (by positivity : ξ / σ ≠ 0)
    (1 - ξ * μ / σ)).const_mul ((1 / σ) * (ξ / σ) ^ 2)
  refine this.congr (Eventually.of_forall fun z => ?_)
  simp only [Rg_eq]

theorem integrable_sq_mul_Rg (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) :
    Integrable (fun z => z ^ 2 * Rg ξ σ μ z) := by
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 1 - ξ * μ / σ := ⟨_, rfl⟩
  have h1 : Integrable (fun t => (t - β) ^ 2 * R0 ξ t) := by
    have e : (fun t => (t - β) ^ 2 * R0 ξ t) =
        fun t => 2 * (t ^ 2 * R0 ξ t) + (2 * β ^ 2) * R0 ξ t - (t + β) ^ 2 * R0 ξ t := by
      funext t; ring
    refine Integrable.mono' (((integrable_sq_mul_R0 hξ hξ1).const_mul 2).add
      ((integrable_R0 hξ hξ1).const_mul (2 * β ^ 2)))
      (((measurable_id.sub_const β).pow_const 2).mul (measurable_R0 hξ)).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (R0_nonneg ξ t))]
    have := R0_nonneg ξ t
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (t + β)]
  have h2 := (integrable_affine h1 (by positivity : ξ / σ ≠ 0) β).const_mul
    ((1 / σ) * (ξ / σ) ^ 2 * (σ / ξ) ^ 2)
  refine h2.congr (Eventually.of_forall fun z => ?_)
  simp only [Rg_eq, ← hβ]
  have e : ξ / σ * z + β - β = ξ / σ * z := by ring
  rw [e]
  field_simp

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore

end

end GevScore

section Fisher

/-! # Finiteness of the Fisher information of the family -/


open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore

variable {lam r ξ σ μ : ℝ}

theorem Rg_nonneg (hσ : 0 < σ) (z : ℝ) : 0 ≤ Rg ξ σ μ z :=
  div_nonneg (sq_nonneg _) (gev_nonneg hσ z)

/- The pointwise bound for the joint Fisher integrand. -/
theorem sc_le (hσ : 0 < σ) {p : ℝ} (hp : p < 1) (x s : ℝ) :
    Hq' ξ σ μ p x s ^ 2 / Hq ξ σ μ p x s ≤
      ((4 * ((x - p * s) / (1 - p)) ^ 2 + 4 * s ^ 2) * Rg ξ σ μ ((x - p * s) / (1 - p)) +
        2 * gev ξ σ μ ((x - p * s) / (1 - p))) / (1 - p) ^ 3 := by
  have h1p : 0 < 1 - p := by linarith
  set z := (x - p * s) / (1 - p) with hz
  have hR := Rg_nonneg (ξ := ξ) (μ := μ) hσ z
  have hg0 := gev_nonneg (ξ := ξ) (μ := μ) hσ z
  by_cases hg : gev ξ σ μ z = 0
  · have : Hq ξ σ μ p x s = 0 := by simp [Hq, ← hz, hg]
    rw [this, div_zero]
    positivity
  · have hgpos : 0 < gev ξ σ μ z := lt_of_le_of_ne hg0 (Ne.symm hg)
    have e : Hq' ξ σ μ p x s ^ 2 / Hq ξ σ μ p x s =
        (gev' ξ σ μ z * (z - s) + gev ξ σ μ z) ^ 2 / gev ξ σ μ z / (1 - p) ^ 3 := by
      simp only [Hq', Hq, ← hz]
      field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ hgpos]
    have hRg : Rg ξ σ μ z * gev ξ σ μ z = gev' ξ σ μ z ^ 2 := by
      unfold Rg; field_simp
    have : (gev' ξ σ μ z * (z - s) + gev ξ σ μ z) ^ 2 ≤
        2 * (gev' ξ σ μ z ^ 2 * (z - s) ^ 2) + 2 * gev ξ σ μ z ^ 2 := by
      nlinarith [sq_nonneg (gev' ξ σ μ z * (z - s) - gev ξ σ μ z)]
    refine this.trans ?_
    rw [← hRg]
    have hzs : (z - s) ^ 2 ≤ 2 * z ^ 2 + 2 * s ^ 2 := by nlinarith [sq_nonneg (z + s)]
    nlinarith [mul_nonneg hR hgpos.le, mul_nonneg (mul_nonneg hR hgpos.le) (sq_nonneg (z - s)),
      mul_le_mul_of_nonneg_left hzs (mul_nonneg hR hgpos.le), sq_nonneg (gev ξ σ μ z)]


/- Cauchy–Schwarz for a weight `u ≥ 0`: `(∫ u r)² / ∫ u ≤ ∫ u r²`, as an inequality in `ℝ≥0∞`
without any integrability assumption on `u r²`. -/
theorem cs_lintegral {u v r : ℝ → ℝ} (hu0 : ∀ s, 0 ≤ u s) (hu : Integrable u) (hv : Integrable v)
    (hr : Measurable r) (hvr : ∀ s, v s = u s * r s) :
    ENNReal.ofReal ((∫ s, v s) ^ 2 / ∫ s, u s) ≤ ∫⁻ s, ENNReal.ofReal (u s * r s ^ 2) := by
  by_cases hfin : ∫⁻ s, ENNReal.ofReal (u s * r s ^ 2) = ⊤
  · rw [hfin]; exact le_top
  have hmeas : AEStronglyMeasurable (fun s => u s * r s ^ 2) volume :=
    hu.aestronglyMeasurable.mul (hr.pow_const 2).aestronglyMeasurable
  have hw : Integrable (fun s => u s * r s ^ 2) := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun s => mul_nonneg (hu0 s) (sq_nonneg
        _))]
    exact lt_top_iff_ne_top.2 hfin
  rw [← ofReal_integral_eq_lintegral_ofReal hw
    (Eventually.of_forall fun s => mul_nonneg (hu0 s) (sq_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  -- Cauchy–Schwarz via the discriminant
  have hvu : ∫ s, v s = ∫ s, u s * r s := by congr 1; funext s; exact hvr s
  have hur : Integrable (fun s => u s * r s) := hv.congr (Eventually.of_forall hvr)
  have hdisc := discrim_le_zero (K := ℝ) (a := ∫ s, u s) (b := -2 * ∫ s, u s * r s)
    (c := ∫ s, u s * r s ^ 2) fun t => by
      have hi : ∫ s, u s * (r s - t) ^ 2 =
          (∫ s, u s) * (t * t) + (-2 * ∫ s, u s * r s) * t + ∫ s, u s * r s ^ 2 := by
        have e : (fun s => u s * (r s - t) ^ 2) =
            fun s => (t * t) * u s + (-2 * t) * (u s * r s) + u s * r s ^ 2 := by
          funext s; ring
        have h1 : Integrable (fun s => (t * t) * u s) := hu.const_mul _
        have h2 : Integrable (fun s => (-2 * t) * (u s * r s)) := hur.const_mul _
        have h12 : Integrable (fun s => (t * t) * u s + (-2 * t) * (u s * r s)) := h1.add h2
        rw [e, integral_add h12 hw, integral_add h1 h2, integral_const_mul,
          integral_const_mul]
        ring
      rw [← hi]
      exact integral_nonneg fun s => mul_nonneg (hu0 s) (sq_nonneg _)
  rw [discrim] at hdisc
  have hu1 : 0 ≤ ∫ s, u s := integral_nonneg hu0
  rw [hvu]
  rcases hu1.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]
    exact integral_nonneg fun s => mul_nonneg (hu0 s) (sq_nonneg _)
  · rw [div_le_iff₀ hpos]
    nlinarith


theorem Hq_nonneg (hσ : 0 < σ) {p : ℝ} (hp : p < 1) (x s : ℝ) : 0 ≤ Hq ξ σ μ p x s :=
  div_nonneg (gev_nonneg hσ _) (by linarith)

theorem Hq'_eq_zero_of_Hq_eq_zero (hσ : 0 < σ) {p : ℝ} (hp : p < 1) {x s : ℝ}
    (h : Hq ξ σ μ p x s = 0) : Hq' ξ σ μ p x s = 0 := by
  have h1p : 1 - p ≠ 0 := by linarith
  have hg : gev ξ σ μ ((x - p * s) / (1 - p)) = 0 := by
    unfold Hq at h
    rcases div_eq_zero_iff.1 h with h | h
    · exact h
    · exact absurd h h1p
  unfold Hq'
  rw [gev'_eq_zero_of_gev_eq_zero hσ hg, hg]; simp

theorem measurable_Hq_prod (hξ : 0 < ξ) (p : ℝ) :
    Measurable (fun z : ℝ × ℝ => Hq ξ σ μ p z.1 z.2) := by
  unfold Hq
  have hz : Measurable fun z : ℝ × ℝ => (z.1 - p * z.2) / (1 - p) := by fun_prop
  exact ((measurable_gev (σ := σ) (μ := μ) hξ).comp hz).div_const _

/- The joint Fisher integrand. -/
def sc (ξ σ μ p x s : ℝ) : ℝ := Hq' ξ σ μ p x s ^ 2 / Hq ξ σ μ p x s

theorem sc_nonneg (hσ : 0 < σ) {p : ℝ} (hp : p < 1) (x s : ℝ) : 0 ≤ sc ξ σ μ p x s :=
  div_nonneg (sq_nonneg _) (Hq_nonneg hσ hp x s)

theorem measurable_sc_prod (hξ : 0 < ξ) (p : ℝ) :
    Measurable (fun z : ℝ × ℝ => sc ξ σ μ p z.1 z.2) :=
  ((measurable_Hq'_prod hξ p).pow_const 2).div (measurable_Hq_prod hξ p)

theorem integrable_w_Hq (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (hlam : 0 < lam) {p : ℝ}
    (hp : p < 1) (x : ℝ) :
    Integrable (fun s => exponentialPDFReal lam s * Hq ξ σ μ p x s) := by
  have h1p : 0 < 1 - p := by linarith
  refine Integrable.mono' ((integrable_exponentialPDFReal hlam).mul_const ((25 / σ) / (1 - p)))
    ((measurable_exponentialPDFReal lam).mul (measurable_Hq hξ p x)).aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  have hw0 := exponentialPDFReal_nonneg' hlam.le s
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
  exact mul_le_mul_of_nonneg_left (abs_Hq_le hξ hξ1 hσ h1p le_rfl x s) hw0

/- The bound for the joint Fisher integrand integrates in `x`. -/
theorem integral_sc_bound (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) {p : ℝ} (hp : p < 1) (s : ℝ) :
    Integrable (fun x => ((4 * ((x - p * s) / (1 - p)) ^ 2 + 4 * s ^ 2) *
        Rg ξ σ μ ((x - p * s) / (1 - p)) + 2 * gev ξ σ μ ((x - p * s) / (1 - p))) / (1 - p) ^ 3) ∧
    ∫ x, ((4 * ((x - p * s) / (1 - p)) ^ 2 + 4 * s ^ 2) *
        Rg ξ σ μ ((x - p * s) / (1 - p)) + 2 * gev ξ σ μ ((x - p * s) / (1 - p))) / (1 - p) ^ 3 =
      (4 * (∫ z, z ^ 2 * Rg ξ σ μ z) + 4 * s ^ 2 * (∫ z, Rg ξ σ μ z) + 2) / (1 - p) ^ 2 := by
  have h1p : 0 < 1 - p := by linarith
  have hα : (1 / (1 - p)) ≠ 0 := by positivity
  set F : ℝ → ℝ := fun z => ((4 * z ^ 2 + 4 * s ^ 2) * Rg ξ σ μ z + 2 * gev ξ σ μ z) / (1 - p) ^ 3
    with hF
  have hFi : Integrable F := by
    have a1 := (integrable_sq_mul_Rg (μ := μ) hξ hξ1 hσ).const_mul 4
    have a2 := (integrable_Rg (μ := μ) hξ hξ1 hσ).const_mul (4 * s ^ 2)
    have a3 := (integrable_gev (μ := μ) hξ hξ1 hσ).const_mul 2
    refine (((a1.add a2).add a3).div_const ((1 - p) ^ 3)).congr (Eventually.of_forall fun z => ?_)
    simp only [hF, Pi.add_apply]; ring
  have e : (fun x => ((4 * ((x - p * s) / (1 - p)) ^ 2 + 4 * s ^ 2) *
        Rg ξ σ μ ((x - p * s) / (1 - p)) + 2 * gev ξ σ μ ((x - p * s) / (1 - p))) / (1 - p) ^ 3) =
      fun x => F (1 / (1 - p) * x + (-(p * s) / (1 - p))) := by
    funext x; simp only [hF]; congr 4 <;> field_simp <;> ring
  rw [e]
  refine ⟨integrable_affine hFi hα _, ?_⟩
  rw [integral_affine F hα]
  have : |(1 / (1 - p))⁻¹| = 1 - p := by rw [one_div, inv_inv]; exact abs_of_pos h1p
  rw [this]
  have hF' : ∫ z, F z = (4 * (∫ z, z ^ 2 * Rg ξ σ μ z) + 4 * s ^ 2 * (∫ z, Rg ξ σ μ z) + 2) /
      (1 - p) ^ 3 := by
    have a1 := (integrable_sq_mul_Rg (μ := μ) hξ hξ1 hσ).const_mul 4
    have a2 := (integrable_Rg (μ := μ) hξ hξ1 hσ).const_mul (4 * s ^ 2)
    have a3 := (integrable_gev (μ := μ) hξ hξ1 hσ).const_mul 2
    have e2 : F = fun z => (4 * (z ^ 2 * Rg ξ σ μ z) + 4 * s ^ 2 * Rg ξ σ μ z +
        2 * gev ξ σ μ z) / (1 - p) ^ 3 := by funext z; simp only [hF]; ring
    have a12 : Integrable (fun z => 4 * (z ^ 2 * Rg ξ σ μ z) + 4 * s ^ 2 * Rg ξ σ μ z) := a1.add a2
    rw [e2, integral_div, integral_add a12 a3, integral_add a1 a2, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_gev hξ hξ1 hσ]
    ring
  rw [hF']
  field_simp


theorem integrable_sq_mul_exponentialPDFReal (hr : 0 < r) :
    Integrable (fun s => s ^ 2 * exponentialPDFReal r s) := by
  have h1 : IntegrableOn (fun x : ℝ => x ^ (2 : ℝ) * Real.exp (-r * x ^ (1 : ℝ))) (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) one_pos hr
  have h2 : IntegrableOn (fun x : ℝ => x ^ 2 * (r * Real.exp (-(r * x)))) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun (h1.const_mul r) (fun x _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_one, Real.rpow_two]; ring_nf
  have h3 : Integrable (Set.indicator (Set.Ioi 0) (fun x : ℝ => x ^ 2 * (r * Real.exp (-(r * x)))))
      :=
    (integrable_indicator_iff measurableSet_Ioi).2 h2
  refine h3.congr (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [exponentialPDFReal_eq]
  by_cases hx : 0 < x
  · simp [Set.indicator, hx, hx.le]
  · rcases (not_lt.1 hx).eq_or_lt with h | h
    · simp [h]
    · simp [Set.indicator, hx, not_le.2 h]


/- The density of the weighted sum, as an integral over the exponential variable. -/
def fam (lam ξ σ μ q x : ℝ) : ℝ := ∫ s, exponentialPDFReal lam s * Hq ξ σ μ q x s

/- Its derivative in `q`. -/
def fam' (lam ξ σ μ q x : ℝ) : ℝ := ∫ s, exponentialPDFReal lam s * Hq' ξ σ μ q x s

theorem measurable_fam (hξ : 0 < ξ) (p : ℝ) : Measurable (fam lam ξ σ μ p) := by
  have : Measurable (fun z : ℝ × ℝ => exponentialPDFReal lam z.2 * Hq ξ σ μ p z.1 z.2) :=
    ((measurable_exponentialPDFReal lam).comp measurable_snd).mul (measurable_Hq_prod hξ p)
  exact (this.stronglyMeasurable.integral_prod_right (f := fun x s =>
    exponentialPDFReal lam s * Hq ξ σ μ p x s)).measurable

theorem measurable_fam' (hξ : 0 < ξ) (p : ℝ) : Measurable (fam' lam ξ σ μ p) := by
  have : Measurable (fun z : ℝ × ℝ => exponentialPDFReal lam z.2 * Hq' ξ σ μ p z.1 z.2) :=
    ((measurable_exponentialPDFReal lam).comp measurable_snd).mul (measurable_Hq'_prod hξ p)
  exact (this.stronglyMeasurable.integral_prod_right (f := fun x s =>
    exponentialPDFReal lam s * Hq' ξ σ μ p x s)).measurable

theorem fam_nonneg (hσ : 0 < σ) (hlam : 0 < lam) {p : ℝ} (hp : p < 1) (x : ℝ) :
    0 ≤ fam lam ξ σ μ p x :=
  integral_nonneg fun s => mul_nonneg (exponentialPDFReal_nonneg' hlam.le s) (Hq_nonneg hσ hp x s)

theorem cs_family (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (hlam : 0 < lam) {p : ℝ}
    (hp : p < 1) (x : ℝ) :
    ENNReal.ofReal (fam' lam ξ σ μ p x ^ 2 / fam lam ξ σ μ p x) ≤
      ∫⁻ s, ENNReal.ofReal (exponentialPDFReal lam s * sc ξ σ μ p x s) := by
  have hw0 : ∀ s, 0 ≤ exponentialPDFReal lam s := exponentialPDFReal_nonneg' hlam.le
  have := cs_lintegral (u := fun s => exponentialPDFReal lam s * Hq ξ σ μ p x s)
    (v := fun s => exponentialPDFReal lam s * Hq' ξ σ μ p x s)
    (r := fun s => Hq' ξ σ μ p x s / Hq ξ σ μ p x s)
    (fun s => mul_nonneg (hw0 s) (Hq_nonneg hσ hp x s))
    (integrable_w_Hq (μ := μ) hξ hξ1 hσ hlam hp x)
    (hasDerivAt_family hξ hξ1 hσ hlam hp x).1
    ((measurable_Hq' hξ p x).div (measurable_Hq hξ p x))
    (fun s => by
      by_cases h : Hq ξ σ μ p x s = 0
      · simp [h, Hq'_eq_zero_of_Hq_eq_zero hσ hp h]
      · field_simp)
  refine this.trans (le_of_eq ?_)
  congr 1; funext s
  congr 1
  by_cases h : Hq ξ σ μ p x s = 0
  · simp [sc, h]
  · simp only [sc]; field_simp

theorem lintegral_x_sc_le (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (hlam : 0 < lam) {p : ℝ}
    (hp : p < 1) (s : ℝ) :
    ∫⁻ x, ENNReal.ofReal (exponentialPDFReal lam s * sc ξ σ μ p x s) ≤
      ENNReal.ofReal (exponentialPDFReal lam s *
        ((4 * (∫ z, z ^ 2 * Rg ξ σ μ z) + 4 * s ^ 2 * (∫ z, Rg ξ σ μ z) + 2) / (1 - p) ^ 2)) := by
  have h1p : 0 < 1 - p := by linarith
  have hw0 : 0 ≤ exponentialPDFReal lam s := exponentialPDFReal_nonneg' hlam.le s
  obtain ⟨hbi, hbint⟩ := integral_sc_bound (μ := μ) hξ hξ1 hσ hp s
  have hscm : Measurable (fun x => sc ξ σ μ p x s) := by
    have h := measurable_sc_prod (ξ := ξ) (σ := σ) (μ := μ) hξ p
    exact h.comp (f := fun x : ℝ => (x, s)) (measurable_id.prodMk measurable_const)
  have hbn : ∀ x, 0 ≤ ((4 * ((x - p * s) / (1 - p)) ^ 2 + 4 * s ^ 2) *
      Rg ξ σ μ ((x - p * s) / (1 - p)) + 2 * gev ξ σ μ ((x - p * s) / (1 - p))) / (1 - p) ^ 3 :=
    fun x => by
      have h1 := Rg_nonneg (ξ := ξ) (μ := μ) hσ ((x - p * s) / (1 - p))
      have h2 := gev_nonneg (ξ := ξ) (μ := μ) hσ ((x - p * s) / (1 - p))
      positivity
  have hBn : 0 ≤ (4 * (∫ z, z ^ 2 * Rg ξ σ μ z) + 4 * s ^ 2 * (∫ z, Rg ξ σ μ z) + 2) / (1 - p) ^ 2
      := by
    have a : 0 ≤ ∫ z : ℝ, z ^ 2 * Rg ξ σ μ z :=
      integral_nonneg fun z : ℝ => mul_nonneg (sq_nonneg z) (Rg_nonneg hσ z)
    have b : 0 ≤ ∫ z : ℝ, Rg ξ σ μ z := integral_nonneg fun z : ℝ => Rg_nonneg hσ z
    positivity
  calc ∫⁻ x, ENNReal.ofReal (exponentialPDFReal lam s * sc ξ σ μ p x s)
      = ∫⁻ x, ENNReal.ofReal (exponentialPDFReal lam s) * ENNReal.ofReal (sc ξ σ μ p x s) := by
        congr 1; funext x; rw [ENNReal.ofReal_mul hw0]
    _ = ENNReal.ofReal (exponentialPDFReal lam s) * ∫⁻ x, ENNReal.ofReal (sc ξ σ μ p x s) := by
        rw [lintegral_const_mul _ (hscm.ennreal_ofReal)]
    _ ≤ ENNReal.ofReal (exponentialPDFReal lam s) * ∫⁻ x, ENNReal.ofReal (((4 * ((x - p * s) /
          (1 - p)) ^ 2 + 4 * s ^ 2) * Rg ξ σ μ ((x - p * s) / (1 - p)) +
          2 * gev ξ σ μ ((x - p * s) / (1 - p))) / (1 - p) ^ 3) := by
        exact mul_le_mul' le_rfl (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (sc_le hσ hp x
            s))
    _ = ENNReal.ofReal (exponentialPDFReal lam s) * ENNReal.ofReal
          ((4 * (∫ z, z ^ 2 * Rg ξ σ μ z) + 4 * s ^ 2 * (∫ z, Rg ξ σ μ z) + 2) / (1 - p) ^ 2) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hbi (Eventually.of_forall hbn), hbint]
    _ = _ := by rw [ENNReal.ofReal_mul hw0]

/- Finiteness of the Fisher information of the family. -/
theorem integrable_fisher (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (hlam : 0 < lam) {p : ℝ}
    (hp : p < 1) :
    Integrable (fun x => fam' lam ξ σ μ p x ^ 2 / fam lam ξ σ μ p x) := by
  have h1p : 0 < 1 - p := by linarith
  set J2 := ∫ z, z ^ 2 * Rg ξ σ μ z with hJ2
  set J0 := ∫ z, Rg ξ σ μ z with hJ0
  have hmeasF : Measurable (fun x => fam' lam ξ σ μ p x ^ 2 / fam lam ξ σ μ p x) :=
    ((measurable_fam' hξ p).pow_const 2).div (measurable_fam hξ p)
  have hnn : ∀ x, 0 ≤ fam' lam ξ σ μ p x ^ 2 / fam lam ξ σ μ p x := fun x =>
    div_nonneg (sq_nonneg _) (fam_nonneg hσ hlam hp x)
  have hBint : Integrable (fun s => exponentialPDFReal lam s *
      ((4 * J2 + 4 * s ^ 2 * J0 + 2) / (1 - p) ^ 2)) := by
    have a1 := (integrable_exponentialPDFReal hlam).const_mul ((4 * J2 + 2) / (1 - p) ^ 2)
    have a2 := (integrable_sq_mul_exponentialPDFReal hlam).const_mul (4 * J0 / (1 - p) ^ 2)
    refine (a1.add a2).congr (Eventually.of_forall fun s => ?_)
    simp only [Pi.add_apply]; ring
  have hjm : Measurable (Function.uncurry fun (x : ℝ) (s : ℝ) =>
      ENNReal.ofReal (exponentialPDFReal lam s * sc ξ σ μ p x s)) := by
    have : Measurable (fun z : ℝ × ℝ => exponentialPDFReal lam z.2 * sc ξ σ μ p z.1 z.2) :=
      ((measurable_exponentialPDFReal lam).comp measurable_snd).mul (measurable_sc_prod hξ p)
    exact this.ennreal_ofReal
  have hfin : ∫⁻ x, ENNReal.ofReal (fam' lam ξ σ μ p x ^ 2 / fam lam ξ σ μ p x) < ⊤ := by
    calc ∫⁻ x, ENNReal.ofReal (fam' lam ξ σ μ p x ^ 2 / fam lam ξ σ μ p x)
        ≤ ∫⁻ x, ∫⁻ s, ENNReal.ofReal (exponentialPDFReal lam s * sc ξ σ μ p x s) :=
          lintegral_mono (cs_family hξ hξ1 hσ hlam hp)
      _ = ∫⁻ s, ∫⁻ x, ENNReal.ofReal (exponentialPDFReal lam s * sc ξ σ μ p x s) :=
          lintegral_lintegral_swap hjm.aemeasurable
      _ ≤ ∫⁻ s, ENNReal.ofReal (exponentialPDFReal lam s *
            ((4 * J2 + 4 * s ^ 2 * J0 + 2) / (1 - p) ^ 2)) :=
          lintegral_mono (lintegral_x_sc_le hξ hξ1 hσ hlam hp)
      _ < ⊤ := hBint.lintegral_lt_top
  refine ⟨hmeasF.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)]
  exact hfin

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore

end

end Fisher

section Bins

/-! # Binned bounds on `∫ g² / f` -/


open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Bins

open Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem g_eq_mul (hz : ∀ x, f x = 0 → g x = 0) (x : ℝ) : g x = f x * (g x / f x) := by
  by_cases h : f x = 0
  · simp [h, hz x h]
  · field_simp

theorem sq_div_eq (x : ℝ) : g x ^ 2 / f x = f x * (g x / f x) ^ 2 := by
  by_cases h : f x = 0
  · simp [h]
  · field_simp

/- Cauchy–Schwarz on a bin. -/
theorem bin_lower (hf0 : ∀ x, 0 ≤ f x) (hfm : Measurable f) (hgm : Measurable g)
    (hz : ∀ x, f x = 0 → g x = 0) (hfi : IntegrableOn f (Set.Icc a b))
    (hgi : IntegrableOn g (Set.Icc a b)) (hFi : IntegrableOn (fun x => g x ^ 2 / f x) (Set.Icc a
        b)) :
    (∫ x in Set.Icc a b, g x) ^ 2 / (∫ x in Set.Icc a b, f x) ≤
      ∫ x in Set.Icc a b, g x ^ 2 / f x := by
  set K := Set.Icc a b with hK
  have hKm : MeasurableSet K := measurableSet_Icc
  have h := cs_lintegral (u := K.indicator f) (v := K.indicator g)
    (r := fun x => g x / f x)
    (fun s => by by_cases hs : s ∈ K <;> simp [Set.indicator, hs, hf0 s])
    ((integrable_indicator_iff hKm).2 hfi) ((integrable_indicator_iff hKm).2 hgi)
    (hgm.div hfm)
    (fun s => by
      by_cases hs : s ∈ K
      · simp only [Set.indicator, hs, ite_true]; exact g_eq_mul hz s
      · simp [Set.indicator, hs])
  rw [integral_indicator hKm, integral_indicator hKm] at h
  have e : ∀ s, K.indicator f s * (g s / f s) ^ 2 = K.indicator (fun x => g x ^ 2 / f x) s := by
    intro s
    by_cases hs : s ∈ K
    · simp only [Set.indicator, hs, ite_true]; rw [sq_div_eq s]
    · simp [Set.indicator, hs]
  simp_rw [e] at h
  have hnn : 0 ≤ᵐ[volume] K.indicator (fun x => g x ^ 2 / f x) :=
    Eventually.of_forall fun s => by
      by_cases hs : s ∈ K
      · simp only [Set.indicator, hs, ite_true]; exact div_nonneg (sq_nonneg _) (hf0 s)
      · simp [Set.indicator, hs]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_indicator_iff hKm).2 hFi) hnn,
    integral_indicator hKm] at h
  exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg hKm fun x _ =>
    div_nonneg (sq_nonneg _) (hf0 x))).1 h


/- Upper bound on a bin from the oscillation of the score. -/
theorem bin_upper (hf0 : ∀ x, 0 ≤ f x) (hz : ∀ x, f x = 0 → g x = 0)
    (hfi : IntegrableOn f (Set.Icc a b)) (hgi : IntegrableOn g (Set.Icc a b))
    (hFi : IntegrableOn (fun x => g x ^ 2 / f x) (Set.Icc a b)) {ρ : ℝ} (_hρ : 0 ≤ ρ)
    (hosc : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |g x / f x - g y / f y| ≤ ρ)
    (hM : 0 < ∫ x in Set.Icc a b, f x) :
    ∫ x in Set.Icc a b, g x ^ 2 / f x ≤
      (∫ x in Set.Icc a b, g x) ^ 2 / (∫ x in Set.Icc a b, f x) +
        (∫ x in Set.Icc a b, f x) * ρ ^ 2 := by
  set K := Set.Icc a b with hK
  have hKm : MeasurableSet K := measurableSet_Icc
  set M := ∫ x in K, f x with hMdef
  set D := ∫ x in K, g x with hDdef
  set r : ℝ → ℝ := fun x => g x / f x with hr
  have hgr : ∀ x, g x = f x * r x := fun x => g_eq_mul hz x
  have hF : ∀ x, g x ^ 2 / f x = f x * r x ^ 2 := fun x => sq_div_eq x
  have hD : D = ∫ x in K, f x * r x := by
    rw [hDdef]; congr 1; funext x; exact hgr x
  set c := D / M with hc
  -- pointwise bound on `r - c`
  have hrc : ∀ x ∈ K, |r x - c| ≤ ρ := by
    intro x hx
    have h1 : IntegrableOn (fun y => f y * (r x - r y)) K := by
      have : IntegrableOn (fun y => r x * f y - g y) K := (hfi.const_mul (r x)).sub hgi
      refine this.congr_fun (fun y _ => ?_) hKm
      simp only; rw [hgr y]; ring
    have e : M * (r x - c) = ∫ y in K, f y * (r x - r y) := by
      have : ∫ y in K, f y * (r x - r y) = r x * M - D := by
        have h2 : ∫ y in K, f y * (r x - r y) = ∫ y in K, (r x * f y - g y) := by
          congr 1; funext y; rw [hgr y]; ring
        rw [h2, integral_sub (hfi.const_mul (r x)) hgi, integral_const_mul]
      rw [this, hc]; field_simp
    have hb : |∫ y in K, f y * (r x - r y)| ≤ M * ρ := by
      calc |∫ y in K, f y * (r x - r y)| ≤ ∫ y in K, |f y * (r x - r y)| := by
            have := norm_integral_le_integral_norm (μ := volume.restrict K)
              (fun y => f y * (r x - r y))
            simpa using this
        _ ≤ ∫ y in K, f y * ρ := by
            refine setIntegral_mono_on h1.abs (hfi.mul_const ρ) hKm fun y hy => ?_
            rw [abs_mul, abs_of_nonneg (hf0 y)]
            exact mul_le_mul_of_nonneg_left (hosc x hx y hy) (hf0 y)
        _ = M * ρ := by rw [integral_mul_const]
    rw [← e, abs_mul, abs_of_pos hM] at hb
    exact le_of_mul_le_mul_left hb hM
  -- the variance decomposition
  have hI1 : IntegrableOn (fun x => f x * r x) K := hgi.congr_fun (fun x _ => hgr x) hKm
  have hI2 : IntegrableOn (fun x => f x * r x ^ 2) K := hFi.congr_fun (fun x _ => hF x) hKm
  have hdec : ∫ x in K, f x * r x ^ 2 =
      (∫ x in K, f x * (r x - c) ^ 2) + 2 * c * D - c ^ 2 * M := by
    have e : ∀ x, f x * (r x - c) ^ 2 = f x * r x ^ 2 - 2 * c * (f x * r x) + c ^ 2 * f x :=
      fun x => by ring
    simp_rw [e]
    have h12 : IntegrableOn (fun x => f x * r x ^ 2 - 2 * c * (f x * r x)) K :=
      hI2.sub (hI1.const_mul (2 * c))
    have h3 : IntegrableOn (fun x => c ^ 2 * f x) K := hfi.const_mul _
    have h4 : IntegrableOn (fun x => 2 * c * (f x * r x)) K := hI1.const_mul _
    rw [integral_add h12 h3, integral_sub hI2 h4, integral_const_mul, integral_const_mul, ← hD]
    ring
  have hle : ∫ x in K, f x * (r x - c) ^ 2 ≤ M * ρ ^ 2 := by
    calc ∫ x in K, f x * (r x - c) ^ 2 ≤ ∫ x in K, f x * ρ ^ 2 := by
          have hi : IntegrableOn (fun x => f x * (r x - c) ^ 2) K := by
            have e : ∀ x, f x * (r x - c) ^ 2 =
                f x * r x ^ 2 - 2 * c * (f x * r x) + c ^ 2 * f x := fun x => by ring
            simp_rw [e]
            have h12 : IntegrableOn (fun x => f x * r x ^ 2 - 2 * c * (f x * r x)) K :=
              hI2.sub (hI1.const_mul (2 * c))
            exact h12.add (hfi.const_mul (c ^ 2))
          refine setIntegral_mono_on hi (hfi.mul_const _) hKm fun x hx => ?_
          have := hrc x hx
          have h2 : (r x - c) ^ 2 ≤ ρ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
          exact mul_le_mul_of_nonneg_left h2 (hf0 x)
      _ = M * ρ ^ 2 := by rw [integral_mul_const]
  have : ∫ x in K, g x ^ 2 / f x = ∫ x in K, f x * r x ^ 2 := by
    congr 1; funext x; exact hF x
  rw [this, hdec]
  have e2 : 2 * c * D - c ^ 2 * M = D ^ 2 / M := by rw [hc]; field_simp; ring
  linarith

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Bins

end

end Bins

section Block

/-! # Moments of sums of scores over independent coordinates -/


open MeasureTheory

noncomputable section

namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Block

variable {n : ℕ} {φ α : ℝ → ℝ}

/- `∏ i, φ (x i) * α (x i) ^ e i` and its integral. -/
theorem integral_term (e : Fin n → ℕ) :
    ∫ x : Fin n → ℝ, ∏ j, (φ (x j) * α (x j) ^ e j) = ∏ j, ∫ y : ℝ, φ y * α y ^ e j :=
  integral_fintype_prod_volume_eq_prod (fun j y => φ y * α y ^ e j)

theorem integrable_term (e : Fin n → ℕ) (h : ∀ j, Integrable (fun y => φ y * α y ^ e j)) :
    Integrable (fun x : Fin n → ℝ => ∏ j, (φ (x j) * α (x j) ^ e j)) :=
  Integrable.fintype_prod_dep (μ := fun _ => volume) (f := fun j y => φ y * α y ^ e j) h

theorem pair_term (x : Fin n → ℝ) (i i' : Fin n) :
    (∏ j, φ (x j)) * (α (x i) * α (x i')) =
      ∏ j, (φ (x j) * α (x j) ^ ((if j = i then 1 else 0) + (if j = i' then 1 else 0))) := by
  rw [Finset.prod_mul_distrib]
  congr 1
  simp_rw [pow_add]
  rw [Finset.prod_mul_distrib]
  congr 1
  · simp_rw [pow_ite, pow_one, pow_zero]
    simp
  · simp_rw [pow_ite, pow_one, pow_zero]
    simp

theorem single_term (x : Fin n → ℝ) (i : Fin n) :
    (∏ j, φ (x j)) * α (x i) = ∏ j, (φ (x j) * α (x j) ^ (if j = i then 1 else 0)) := by
  rw [Finset.prod_mul_distrib]
  congr 1
  simp_rw [pow_ite, pow_one, pow_zero]
  simp


/- The hypotheses on one coordinate: a probability density `φ`, with a mean-zero square
integrable score `α`. -/
structure Data (φ α : ℝ → ℝ) : Prop where
  int0 : Integrable φ
  one : ∫ y, φ y = 1
  int1 : Integrable (fun y => φ y * α y)
  mean : ∫ y, φ y * α y = 0
  int2 : Integrable (fun y => φ y * α y ^ 2)

theorem Data.neg (h : Data φ α) : Data φ (fun y => -α y) where
  int0 := h.int0
  one := h.one
  int1 := by simpa using h.int1.neg
  mean := by simp [integral_neg, h.mean]
  int2 := by simpa using h.int2

theorem Data.int_pow (h : Data φ α) {m : ℕ} (hm : m ≤ 2) :
    Integrable (fun y => φ y * α y ^ m) := by
  interval_cases m
  · simpa using h.int0
  · simpa using h.int1
  · exact h.int2

theorem Data.integral_pow_zero (h : Data φ α) : ∫ y, φ y * α y ^ 0 = 1 := by simpa using h.one
theorem Data.integral_pow_one (h : Data φ α) : ∫ y, φ y * α y ^ 1 = 0 := by simpa using h.mean

theorem integral_P (h : Data φ α) :
    ∫ x : Fin n → ℝ, ∏ j, φ (x j) = 1 := by
  have := integral_term (φ := φ) (α := α) (n := n) (fun _ => 0)
  simp only [pow_zero, mul_one] at this
  rw [this]; simp [h.one]

theorem integrable_P (h : Data φ α) : Integrable (fun x : Fin n → ℝ => ∏ j, φ (x j)) := by
  have := integrable_term (φ := φ) (α := α) (n := n) (fun _ => 0)
    (fun j => by simpa using h.int0)
  simpa using this

theorem integral_PA (h : Data φ α) :
    ∫ x : Fin n → ℝ, (∏ j, φ (x j)) * ∑ i, α (x i) = 0 := by
  have e : (fun x : Fin n → ℝ => (∏ j, φ (x j)) * ∑ i, α (x i)) =
      fun x => ∑ i, ∏ j, (φ (x j) * α (x j) ^ (if j = i then 1 else 0)) := by
    funext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => single_term x i
  have hint : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ =>
      ∏ j, (φ (x j) * α (x j) ^ (if j = i then 1 else 0))) := fun i =>
    integrable_term _ fun j => h.int_pow (by split_ifs <;> norm_num)
  rw [e, integral_finsetSum _ fun i _ => hint i]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_term]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using h.mean)

theorem integrable_PA (h : Data φ α) :
    Integrable (fun x : Fin n → ℝ => (∏ j, φ (x j)) * ∑ i, α (x i)) := by
  have e : (fun x : Fin n → ℝ => (∏ j, φ (x j)) * ∑ i, α (x i)) =
      fun x => ∑ i, ∏ j, (φ (x j) * α (x j) ^ (if j = i then 1 else 0)) := by
    funext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => single_term x i
  rw [e]
  exact integrable_finsetSum _ fun i _ =>
    integrable_term _ fun j => h.int_pow (by split_ifs <;> norm_num)

theorem pair_expand (x : Fin n → ℝ) :
    (∏ j, φ (x j)) * (∑ i, α (x i)) ^ 2 = ∑ i, ∑ i', ∏ j, (φ (x j) *
      α (x j) ^ ((if j = i then 1 else 0) + (if j = i' then 1 else 0))) := by
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i' _ => pair_term x i i'

theorem integrable_PA2 (h : Data φ α) :
    Integrable (fun x : Fin n → ℝ => (∏ j, φ (x j)) * (∑ i, α (x i)) ^ 2) := by
  simp_rw [pair_expand]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ =>
    integrable_term _ fun j => h.int_pow (by split_ifs <;> norm_num)

theorem integral_PA2 (h : Data φ α) :
    ∫ x : Fin n → ℝ, (∏ j, φ (x j)) * (∑ i, α (x i)) ^ 2 = n * ∫ y, φ y * α y ^ 2 := by
  simp_rw [pair_expand]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ =>
    integrable_term _ fun j => h.int_pow (by split_ifs <;> norm_num)]
  have hi : ∀ i : Fin n, ∫ x : Fin n → ℝ, ∑ i', ∏ j, (φ (x j) *
      α (x j) ^ ((if j = i then 1 else 0) + (if j = i' then 1 else 0))) =
      ∫ y, φ y * α y ^ 2 := by
    intro i
    rw [integral_finsetSum _ fun i' _ => integrable_term _ fun j => h.int_pow
      (by split_ifs <;> norm_num)]
    simp_rw [integral_term]
    rw [Finset.sum_eq_single i]
    · rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj; simp [hj, h.one]
      · simp
    · intro i' _ hi'
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have : i ≠ i' := fun e => hi' e.symm
      simpa [this] using h.mean
    · simp
  simp_rw [hi]
  simp

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Block

end

end Block

section Pv

/-! # Fixed-point enclosures of nonnegative reals

A `Pv` is a pair of natural numbers `(lo, hi)` standing for the interval
`[lo / 2^80, hi / 2^80]`.  All operations round outwards and use only `Nat` arithmetic, which
the kernel evaluates quickly.
-/


namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Num

/- The fixed-point scale. -/
def Sc : ℕ := 2 ^ 96

theorem Sc_pos : 0 < Sc := by unfold Sc; positivity

/- A fixed-point interval of nonnegative reals. -/
structure Pv where
  lo : ℕ
  hi : ℕ
  deriving DecidableEq

/- Membership of a real in an enclosure. -/
def Pv.Mem (x : ℝ) (a : Pv) : Prop := (a.lo : ℝ) / Sc ≤ x ∧ x ≤ (a.hi : ℝ) / Sc

/- Ceiling division. -/
theorem cdiv_spec {a b : ℕ} (hb : 0 < b) :
    a ≤ (a ⌈/⌉ b : ℕ) * b ∧ (a ⌈/⌉ b : ℕ) * b < a + b := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  have hm : (a + b - 1) + 1 = a + b := by omega
  have h2 := Nat.div_add_mod (a + b - 1) b
  have h3 := Nat.mod_lt (a + b - 1) hb
  generalize (a + b - 1) / b = q at *
  generalize (a + b - 1) % b = r at *
  generalize a + b - 1 = m at *
  have hc := mul_comm q b
  constructor <;> nlinarith

theorem cdiv_ge {a b : ℕ} (hb : 0 < b) : (a : ℝ) / b ≤ ((a ⌈/⌉ b : ℕ) : ℝ) := by
  have h := (cdiv_spec (a := a) hb).1
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast h

theorem cdiv_le {a b : ℕ} (hb : 0 < b) : ((a ⌈/⌉ b : ℕ) : ℝ) ≤ (a : ℝ) / b + 1 := by
  have h := (cdiv_spec (a := a) hb).2
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h' : ((a ⌈/⌉ b : ℕ) : ℝ) * b < a + b := by exact_mod_cast h
  rw [div_add_one hb'.ne', le_div_iff₀ hb']
  linarith

theorem div_ge {a b : ℕ} (hb : 0 < b) : (a / b : ℕ) ≤ (a : ℝ) / b := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b


namespace Pv

def zero : Pv := ⟨0, 0⟩
def one : Pv := ⟨Sc, Sc⟩
def ofNat (n : ℕ) : Pv := ⟨n * Sc, n * Sc⟩

def add (a b : Pv) : Pv := ⟨a.lo + b.lo, a.hi + b.hi⟩
def mul (a b : Pv) : Pv := ⟨a.lo * b.lo / Sc, ((a.hi * b.hi) ⌈/⌉ Sc : ℕ)⟩
def mulNat (a : Pv) (n : ℕ) : Pv := ⟨a.lo * n, a.hi * n⟩
def divNat (a : Pv) (n : ℕ) : Pv := ⟨a.lo / n, (a.hi ⌈/⌉ n : ℕ)⟩
def div (a b : Pv) : Pv := ⟨a.lo * Sc / b.hi, ((a.hi * Sc) ⌈/⌉ b.lo : ℕ)⟩
def sub (a b : Pv) : Pv := ⟨a.lo - b.hi, a.hi - b.lo⟩
/- Division by the square of `c / Sc`, without intermediate rounding. -/
def divSq (a : Pv) (c : ℕ) : Pv := ⟨a.lo * Sc * Sc / (c * c), ((a.hi * Sc * Sc) ⌈/⌉ (c * c) : ℕ)⟩
/- The enclosure of the rational `n / d`. -/
def const (n d : ℕ) : Pv := ⟨n * Sc / d, ((n * Sc) ⌈/⌉ d : ℕ)⟩
/- The convex hull. -/
def hull (a b : Pv) : Pv := ⟨min a.lo b.lo, max a.hi b.hi⟩

variable {x y : ℝ} {a b : Pv}

theorem Mem.nonneg (h : Pv.Mem x a) : 0 ≤ x :=
  le_trans (by positivity) h.1

theorem Mem.lo_le_hi (h : Pv.Mem x a) : (a.lo : ℝ) ≤ a.hi := by
  have := le_trans h.1 h.2
  have hS : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  rwa [div_le_div_iff_of_pos_right hS] at this

theorem mem_add (hx : Pv.Mem x a) (hy : Pv.Mem y b) : Pv.Mem (x + y) (add a b) := by
  unfold Pv.Mem add at *
  push_cast
  constructor
  · rw [add_div]; linarith [hx.1, hy.1]
  · rw [add_div]; linarith [hx.2, hy.2]

theorem mem_mul (hx : Pv.Mem x a) (hy : Pv.Mem y b) : Pv.Mem (x * y) (mul a b) := by
  have hS : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  have hx0 := hx.nonneg
  have hy0 := hy.nonneg
  unfold Pv.Mem mul at *
  constructor
  · calc ((a.lo * b.lo / Sc : ℕ) : ℝ) / Sc ≤ ((a.lo * b.lo : ℕ) : ℝ) / Sc / Sc := by
          gcongr; exact div_ge Sc_pos
      _ = (a.lo / Sc) * (b.lo / Sc) := by push_cast; field_simp
      _ ≤ x * y := mul_le_mul hx.1 hy.1 (by positivity) hx0
  · calc x * y ≤ (a.hi / Sc) * (b.hi / Sc) := mul_le_mul hx.2 hy.2 hy0 (by positivity)
      _ = ((a.hi * b.hi : ℕ) : ℝ) / Sc / Sc := by push_cast; field_simp
      _ ≤ (((a.hi * b.hi) ⌈/⌉ Sc : ℕ) : ℝ) / Sc := by gcongr; exact cdiv_ge Sc_pos

theorem mem_mulNat (hx : Pv.Mem x a) (n : ℕ) : Pv.Mem (x * n) (mulNat a n) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold Pv.Mem mulNat at *
  push_cast
  constructor
  · calc (a.lo : ℝ) * n / Sc = (a.lo / Sc) * n := by ring
      _ ≤ x * n := mul_le_mul_of_nonneg_right hx.1 hn
  · calc x * n ≤ (a.hi / Sc) * n := mul_le_mul_of_nonneg_right hx.2 hn
      _ = a.hi * n / Sc := by ring

theorem mem_divNat (hx : Pv.Mem x a) {n : ℕ} (hn : 0 < n) : Pv.Mem (x / n) (divNat a n) := by
  have hS : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold Pv.Mem divNat at *
  constructor
  · calc ((a.lo / n : ℕ) : ℝ) / Sc ≤ ((a.lo : ℝ) / n) / Sc := by gcongr; exact div_ge hn
      _ = (a.lo / Sc) / n := by field_simp
      _ ≤ x / n := by gcongr; exact hx.1
  · calc x / n ≤ (a.hi / Sc) / n := by gcongr; exact hx.2
      _ = ((a.hi : ℝ) / n) / Sc := by field_simp
      _ ≤ ((a.hi ⌈/⌉ n : ℕ) : ℝ) / Sc := by gcongr; exact cdiv_ge hn

theorem mem_div (hx : Pv.Mem x a) (hy : Pv.Mem y b) (hb : 0 < b.lo) :
    Pv.Mem (x / y) (div a b) := by
  have hS : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  have hbl : (0 : ℝ) < b.lo := by exact_mod_cast hb
  have hbh : 0 < b.hi := lt_of_lt_of_le hb (by
    have := hy.lo_le_hi; exact_mod_cast this)
  have hbh' : (0 : ℝ) < b.hi := by exact_mod_cast hbh
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy.1
  have hx0 := hx.nonneg
  unfold Pv.Mem div at *
  constructor
  · calc ((a.lo * Sc / b.hi : ℕ) : ℝ) / Sc ≤ ((a.lo * Sc : ℕ) : ℝ) / b.hi / Sc := by
          gcongr; exact div_ge hbh
      _ = (a.lo / Sc) / (b.hi / Sc) := by push_cast; field_simp
      _ ≤ x / y := by
          apply div_le_div₀ hx0 hx.1 (by positivity) hy.2
  · calc x / y ≤ (a.hi / Sc) / (b.lo / Sc) := by
          apply div_le_div₀ (by positivity) hx.2 (by positivity) hy.1
      _ = ((a.hi * Sc : ℕ) : ℝ) / b.lo / Sc := by push_cast; field_simp
      _ ≤ (((a.hi * Sc) ⌈/⌉ b.lo : ℕ) : ℝ) / Sc := by gcongr; exact cdiv_ge hb

theorem mem_divSq (hx : Pv.Mem x a) {c : ℕ} (hc : 0 < c) :
    Pv.Mem (x / (((c : ℝ) / Sc) * ((c : ℝ) / Sc))) (divSq a c) := by
  have hS : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  have hcc : 0 < c * c := Nat.mul_pos hc hc
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  have hx0 := hx.nonneg
  have hq : (0 : ℝ) < ((c : ℝ) / Sc) * ((c : ℝ) / Sc) := by positivity
  unfold Pv.Mem divSq at *
  constructor
  · calc ((a.lo * Sc * Sc / (c * c) : ℕ) : ℝ) / Sc
        ≤ ((a.lo * Sc * Sc : ℕ) : ℝ) / ((c * c : ℕ) : ℝ) / Sc := by
          gcongr; exact div_ge hcc
      _ = (a.lo / Sc) / (((c : ℝ) / Sc) * ((c : ℝ) / Sc)) := by push_cast; field_simp
      _ ≤ x / (((c : ℝ) / Sc) * ((c : ℝ) / Sc)) := div_le_div_of_nonneg_right hx.1 hq.le
  · calc x / (((c : ℝ) / Sc) * ((c : ℝ) / Sc)) ≤ (a.hi / Sc) / (((c : ℝ) / Sc) * ((c : ℝ) / Sc)) :=
          div_le_div_of_nonneg_right hx.2 hq.le
      _ = ((a.hi * Sc * Sc : ℕ) : ℝ) / ((c * c : ℕ) : ℝ) / Sc := by push_cast; field_simp
      _ ≤ (((a.hi * Sc * Sc) ⌈/⌉ (c * c) : ℕ) : ℝ) / Sc := by gcongr; exact cdiv_ge hcc

theorem mem_sub (hx : Pv.Mem x a) (hy : Pv.Mem y b) (hxy : y ≤ x) :
    Pv.Mem (x - y) (sub a b) := by
  have hS : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  unfold Pv.Mem sub at *
  constructor
  · by_cases h : b.hi ≤ a.lo
    · rw [Nat.cast_sub h, sub_div]; linarith [hx.1, hy.2]
    · rw [Nat.sub_eq_zero_of_le (le_of_lt (not_le.1 h))]
      have : (a.lo : ℝ) < b.hi := by exact_mod_cast not_le.1 h
      have h2 : (a.lo : ℝ) / Sc ≤ (b.hi : ℝ) / Sc := by gcongr
      simp only [Nat.cast_zero, zero_div]; linarith [hx.1, hy.2]
  · by_cases h : b.lo ≤ a.hi
    · rw [Nat.cast_sub h, sub_div]; linarith [hx.2, hy.1]
    · exfalso
      have : (a.hi : ℝ) < b.lo := by exact_mod_cast not_le.1 h
      have h2 : (a.hi : ℝ) / Sc < (b.lo : ℝ) / Sc := by gcongr
      linarith [hx.2, hy.1]

theorem mem_const (n d : ℕ) (hd : 0 < d) : Pv.Mem ((n : ℝ) / d) (const n d) := by
  have hS : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold Pv.Mem const
  constructor
  · calc ((n * Sc / d : ℕ) : ℝ) / Sc ≤ ((n * Sc : ℕ) : ℝ) / d / Sc := by
          gcongr; exact div_ge hd
      _ = n / d := by push_cast; field_simp
  · calc (n : ℝ) / d = ((n * Sc : ℕ) : ℝ) / d / Sc := by push_cast; field_simp
      _ ≤ (((n * Sc) ⌈/⌉ d : ℕ) : ℝ) / Sc := by gcongr; exact cdiv_ge hd

theorem mem_one : Pv.Mem 1 one := by
  have hS : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  unfold Pv.Mem one; constructor <;> field_simp <;> simp

theorem mem_zero : Pv.Mem 0 zero := by
  unfold Pv.Mem zero; simp

theorem mem_mono (hx : Pv.Mem x a) (hlo : b.lo ≤ a.lo) (hhi : a.hi ≤ b.hi) : Pv.Mem x b := by
  have hS : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  unfold Pv.Mem at *
  constructor
  · have : (b.lo : ℝ) / Sc ≤ a.lo / Sc := by gcongr
    linarith [hx.1]
  · have : (a.hi : ℝ) / Sc ≤ b.hi / Sc := by gcongr
    linarith [hx.2]

end Pv

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Num

end Pv

section PvExp

/-! # Fixed-point enclosures of the exponential -/


namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Num

open Pv

/- Taylor recursion: after `fuel` steps from index `i`, returns the partial sum and the last
term. -/
def taylorGo (z : Pv) : ℕ → ℕ → Pv → Pv → Pv × Pv
  | 0, _, term, acc => (acc, term)
  | fuel + 1, i, term, acc =>
    let term' := (term.mul z).divNat (i + 1)
    taylorGo z fuel (i + 1) term' (acc.add term')

/- Number of Taylor terms. -/
def NT : ℕ := 10

/- Enclosure of `exp z` for `0 ≤ z ≤ 1`. -/
def expSmall (z : Pv) : Pv :=
  let r := taylorGo z NT 0 Pv.one Pv.one
  let rem := (((r.2.mul z).divNat (NT + 1)).mulNat (NT + 2)).divNat (NT + 1)
  ⟨r.1.lo, r.1.hi + rem.hi⟩

theorem taylorGo_sound {z : Pv} {x : ℝ} (hx : Pv.Mem x z) :
    ∀ (fuel i : ℕ) (term acc : Pv),
      Pv.Mem (x ^ i / (i.factorial : ℝ)) term →
      Pv.Mem (∑ m ∈ Finset.range (i + 1), x ^ m / (m.factorial : ℝ)) acc →
      Pv.Mem (∑ m ∈ Finset.range (i + fuel + 1), x ^ m / (m.factorial : ℝ))
        (taylorGo z fuel i term acc).1 ∧
      Pv.Mem (x ^ (i + fuel) / ((i + fuel).factorial : ℝ)) (taylorGo z fuel i term acc).2 := by
  intro fuel
  induction fuel with
  | zero => intro i term acc ht ha; simpa [taylorGo] using And.intro ha ht
  | succ n ih =>
    intro i term acc ht ha
    have hterm : Pv.Mem (x ^ (i + 1) / ((i + 1).factorial : ℝ))
        ((term.mul z).divNat (i + 1)) := by
      have h1 := mem_divNat (mem_mul ht hx) (Nat.succ_pos i)
      convert h1 using 1
      rw [Nat.factorial_succ]; push_cast; field_simp; ring
    have hacc : Pv.Mem (∑ m ∈ Finset.range (i + 1 + 1), x ^ m / (m.factorial : ℝ))
        (acc.add ((term.mul z).divNat (i + 1))) := by
      rw [Finset.sum_range_succ]
      exact mem_add ha hterm
    have := ih (i + 1) _ _ hterm hacc
    simp only [taylorGo]
    have e1 : i + 1 + n + 1 = i + (n + 1) + 1 := by ring
    have e2 : i + 1 + n = i + (n + 1) := by ring
    rw [e1, e2] at this
    exact this

theorem expSmall_sound {z : Pv} {x : ℝ} (hx : Pv.Mem x z) (hz : z.hi ≤ Sc) :
    Pv.Mem (Real.exp x) (expSmall z) := by
  have hS : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  have hx0 := hx.nonneg
  have hx1 : x ≤ 1 := by
    have h1 : (z.hi : ℝ) / Sc ≤ 1 := by
      rw [div_le_one hS]; exact_mod_cast hz
    linarith [hx.2]
  have h0 := taylorGo_sound hx NT 0 Pv.one Pv.one (by simpa using mem_one) (by simpa using mem_one)
  obtain ⟨hA, hT⟩ := h0
  simp only [zero_add] at hA hT
  have hrem := mem_divNat (mem_mulNat (mem_divNat (mem_mul hT hx) (Nat.succ_pos NT)) (NT + 2))
    (Nat.succ_pos NT)
  unfold expSmall
  constructor
  · have := Real.sum_le_exp_of_nonneg hx0 (NT + 1)
    exact le_trans hA.1 this
  · have hb := Real.exp_bound' hx0 hx1 (n := NT + 1) (Nat.succ_pos NT)
    have e : x ^ (NT + 1) * ((NT + 1 : ℕ) + 1) / (((NT + 1).factorial : ℝ) * (NT + 1 : ℕ)) =
        x ^ NT / (NT.factorial : ℝ) * x / (NT + 1 : ℕ) * (NT + 2 : ℕ) / (NT + 1 : ℕ) := by
      rw [Nat.factorial_succ]; push_cast; field_simp; ring
    have hb' := hb
    rw [e] at hb'
    have key := add_le_add hA.2 hrem.2
    refine le_trans hb' (le_trans key (le_of_eq ?_))
    push_cast
    rw [add_div]


/- Squaring. -/
def sqP (a : Pv) : Pv := a.mul a

/- Iterated squaring. -/
def iterSq : ℕ → Pv → Pv
  | 0, a => a
  | n + 1, a => iterSq n (sqP a)

theorem iterSq_sound (n : ℕ) :
    ∀ (a : Pv) (z : ℝ), Pv.Mem (Real.exp z) a →
      Pv.Mem (Real.exp (2 ^ n * z)) (iterSq n a) := by
  induction n with
  | zero => intro a z h; simpa [iterSq] using h
  | succ n ih =>
    intro a z h
    have h2 : Pv.Mem (Real.exp (2 * z)) (sqP a) := by
      have : Pv.Mem (Real.exp z * Real.exp z) (sqP a) := mem_mul h h
      rwa [← Real.exp_add, ← two_mul] at this
    have := ih (sqP a) (2 * z) h2
    simp only [iterSq]
    convert this using 2
    ring

/- The scaling exponent. -/
def kOf (x : ℕ) : ℕ := Nat.log2 (x / Sc + 1) + 15

/- Enclosure of `exp u` for `u ∈ [x.lo, x.hi] / Sc`. -/
def expPosIv (x : Pv) : Pv :=
  iterSq (kOf x.hi) (expSmall (x.divNat (2 ^ kOf x.hi)))

theorem cdiv_le_of_le {a b c : ℕ} (hb : 0 < b) (h : a ≤ c * b) : (a ⌈/⌉ b : ℕ) ≤ c := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  have : (a + b - 1) / b < c + 1 := by
    rw [Nat.div_lt_iff_lt_mul hb, add_mul, one_mul]
    generalize c * b = m at *
    omega
  omega

theorem kOf_spec (x : ℕ) : x < Sc * 2 ^ kOf x := by
  have h := Nat.lt_log2_self (n := x / Sc + 1)
  unfold kOf
  have h3 : 2 ^ (Nat.log2 (x / Sc + 1) + 1) ≤ 2 ^ (Nat.log2 (x / Sc + 1) + 15) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : x / Sc < 2 ^ (Nat.log2 (x / Sc + 1) + 15) := by omega
  rwa [Nat.div_lt_iff_lt_mul Sc_pos, mul_comm] at h2

theorem expPosIv_sound {x : Pv} {u : ℝ} (hu : Pv.Mem u x) : Pv.Mem (Real.exp u) (expPosIv x) := by
  have hk := kOf_spec x.hi
  set k := kOf x.hi with hkdef
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hz : Pv.Mem (u / (2 ^ k : ℕ)) (x.divNat (2 ^ k)) := mem_divNat hu (by positivity)
  have hzhi : (x.divNat (2 ^ k)).hi ≤ Sc := by
    change (x.hi ⌈/⌉ (2 ^ k) : ℕ) ≤ Sc
    exact cdiv_le_of_le (by positivity) hk.le
  have h1 := expSmall_sound hz hzhi
  have h3 := iterSq_sound k _ _ h1
  unfold expPosIv
  convert h3 using 2
  push_cast
  field_simp

theorem expSmall_lo_ge (z : Pv) : Sc ≤ (expSmall z).lo := by
  have key : ∀ (fuel i : ℕ) (term acc : Pv), Sc ≤ acc.lo →
      Sc ≤ (taylorGo z fuel i term acc).1.lo := by
    intro fuel
    induction fuel with
    | zero => intro i term acc h; simpa [taylorGo] using h
    | succ n ih =>
      intro i term acc h
      simp only [taylorGo]
      exact ih _ _ _ (by simp only [Pv.add]; omega)
  exact key NT 0 Pv.one Pv.one (by simp [Pv.one])

theorem iterSq_lo_ge (n : ℕ) : ∀ a : Pv, Sc ≤ a.lo → Sc ≤ (iterSq n a).lo := by
  induction n with
  | zero => intro a h; simpa [iterSq] using h
  | succ n ih =>
    intro a h
    simp only [iterSq]
    apply ih
    simp only [sqP, Pv.mul]
    rw [Nat.le_div_iff_mul_le Sc_pos]
    nlinarith [Sc_pos]

theorem expPosIv_lo_ge (x : Pv) : Sc ≤ (expPosIv x).lo :=
  iterSq_lo_ge _ _ (expSmall_lo_ge _)

/- Enclosure of `exp (-u)`. -/
def expNegIv (x : Pv) : Pv := Pv.div Pv.one (expPosIv x)

theorem expNegIv_sound {x : Pv} {u : ℝ} (hu : Pv.Mem u x) :
    Pv.Mem (Real.exp (-u)) (expNegIv x) := by
  have := mem_div mem_one (expPosIv_sound hu) (lt_of_lt_of_le Sc_pos (expPosIv_lo_ge x))
  rw [Real.exp_neg]
  simpa [one_div, expNegIv] using this

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Num

end PvExp

section Sv

/-! # Signed fixed-point enclosures -/


namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Num

open Pv

/- A signed fixed-point interval `[lo, hi] / 2^80`. -/
structure Sv where
  lo : ℤ
  hi : ℤ

/- Membership. -/
def Sv.Mem (x : ℝ) (a : Sv) : Prop := (a.lo : ℝ) / Sc ≤ x ∧ x ≤ (a.hi : ℝ) / Sc

namespace Sv

def ofPv (a : Pv) : Sv := ⟨a.lo, a.hi⟩
def add (a b : Sv) : Sv := ⟨a.lo + b.lo, a.hi + b.hi⟩
def sub (a b : Sv) : Sv := ⟨a.lo - b.hi, a.hi - b.lo⟩
def neg (a : Sv) : Sv := ⟨-a.hi, -a.lo⟩

variable {x y : ℝ} {a b : Sv}

theorem mem_ofPv {a : Pv} (h : Pv.Mem x a) : Sv.Mem x (ofPv a) := by
  unfold Sv.Mem ofPv; push_cast; exact h

theorem mem_add (hx : Sv.Mem x a) (hy : Sv.Mem y b) : Sv.Mem (x + y) (add a b) := by
  unfold Sv.Mem add at *
  push_cast
  constructor
  · rw [add_div]; linarith [hx.1, hy.1]
  · rw [add_div]; linarith [hx.2, hy.2]

theorem mem_sub (hx : Sv.Mem x a) (hy : Sv.Mem y b) : Sv.Mem (x - y) (sub a b) := by
  unfold Sv.Mem sub at *
  push_cast
  constructor
  · rw [sub_div]; linarith [hx.1, hy.2]
  · rw [sub_div]; linarith [hx.2, hy.1]

theorem mem_neg (hx : Sv.Mem x a) : Sv.Mem (-x) (neg a) := by
  unfold Sv.Mem neg at *
  push_cast
  constructor
  · rw [neg_div]; linarith [hx.2]
  · rw [neg_div]; linarith [hx.1]

end Sv

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Num

end Sv

section Cert

/-! # The certificate computation for `I(1/2)` -/


namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Num

open Pv

/-! ### Constants -/

def cLam : Pv := Pv.const 146797 100000
def cXi : Pv := Pv.const 762581 1000000
def cSg : Pv := Pv.const 492536 10000000
def cMu : Pv := Pv.const 395857 10000000
def cOne : Pv := Pv.one
/- `σ / ξ`. -/
def cK : Pv := Pv.div cSg cXi
/- `λ σ / ξ`. -/
def cC1 : Pv := Pv.mul cLam cK
/- `σ / ξ - μ`. -/
def cEdge : Pv := Pv.sub cK cMu
/- `1 + ξ`. -/
def cXi1 : Pv := Pv.add cOne cXi
/- `λ σ`. -/
def cLS : Pv := Pv.mul cLam cSg

/-! ### Nodes -/

/- Values at a node `ℓ`: `y = e^ℓ`, `t = e^{-ξℓ}`, `eny = e^{-y}`. -/
structure NV where
  y : Pv
  t : Pv
  eny : Pv

def lAbs (l : ℤ) : Pv := Pv.const l.natAbs 100000000

def mkNode (l : ℤ) : NV :=
  let la := lAbs l
  if 0 ≤ l then
    let y := expPosIv la
    ⟨y, expNegIv (Pv.mul cXi la), expNegIv y⟩
  else
    let y := expNegIv la
    ⟨y, expPosIv (Pv.mul cXi la), expNegIv y⟩

/-! ### One panel -/

/- Output of one panel step. -/
structure PO where
  A : Pv
  B : Pv
  dPpos : Pv
  dPneg : Pv
  dSpos : Pv
  dSneg : Pv
  tau : Pv
  glo : Pv
  ghi : Pv
  Alo : ℕ
  Ahi : ℕ
  Blo : ℕ
  Bhi : ℕ
  g1hi : Pv
  ok : Bool

/-! The components of a panel step. `na` is the left end in `W` (larger `y`), `nb` the right end
and `nc` an interior point. -/

def ppDy (na nb : NV) : Pv := Pv.sub na.y nb.y
def ppDt (na nb : NV) : Pv := Pv.sub nb.t na.t
def ppTau (na nb : NV) : Pv := Pv.mul cK (ppDt na nb)
def ppLt (na nb : NV) : Pv := Pv.mul cC1 (ppDt na nb)
def ppQ (na nb : NV) : Pv := expNegIv (ppLt na nb)
def ppOmq (na nb : NV) : Pv := Pv.sub cOne (ppQ na nb)
def ppIhi (na nb : NV) : Pv :=
  Pv.div (Pv.mul (ppDy na nb) (Pv.sub nb.eny (Pv.mul na.eny (ppQ na nb))))
    (Pv.add (ppDy na nb) (ppLt na nb))
def ppDphi (nc : NV) : Pv := Pv.add cOne (Pv.mul cLS (Pv.div nc.t nc.y))
def ppHc (nb nc : NV) : Pv := Pv.mul nc.eny (expNegIv (Pv.mul cC1 (Pv.sub nb.t nc.t)))
def ppE1 (nb nc : NV) : Pv := expPosIv (Pv.mul (ppDphi nc) (Pv.sub nc.y nb.y))
def ppE2 (na nc : NV) : Pv := expNegIv (Pv.mul (ppDphi nc) (Pv.sub na.y nc.y))
def ppIlo (na nb nc : NV) : Pv :=
  Pv.div (Pv.mul (ppHc nb nc) (Pv.sub (ppE1 nb nc) (ppE2 na nc))) (ppDphi nc)
def ppGlo (na nb : NV) : Pv := Pv.div (Pv.mul nb.y na.eny) (Pv.mul cSg nb.t)
def ppGhi (na nb : NV) : Pv := Pv.div (Pv.mul na.y nb.eny) (Pv.mul cSg na.t)
def ppPAy (na nb nc : NV) : Pv :=
  ⟨(Pv.mul cLam (ppIlo na nb nc)).lo, (Pv.mul cLam (ppIhi na nb)).hi⟩
def ppPAg (na nb : NV) : Pv :=
  ⟨(Pv.mul (ppGlo na nb) (ppOmq na nb)).lo, (Pv.mul (ppGhi na nb) (ppOmq na nb)).hi⟩
def ppPA (na nb nc : NV) : Pv :=
  ⟨max (ppPAy na nb nc).lo (ppPAg na nb).lo, min (ppPAy na nb nc).hi (ppPAg na nb).hi⟩
def ppEB (na nb : NV) : Pv :=
  Pv.div (Pv.sub cOne (Pv.mul (ppQ na nb) (Pv.add cOne (ppLt na nb)))) cLam
def ppPB (na nb : NV) : Pv := Pv.mul (Pv.hull (ppGlo na nb) (ppGhi na nb)) (ppEB na nb)
def ppYmax (na : NV) : Pv := ⟨max na.y.lo cXi1.lo, max na.y.hi cXi1.hi⟩

/- One panel. -/
def panelStep (na nb nc : NV) (A B : Pv) : PO :=
  let tau := ppTau na nb
  let q := ppQ na nb
  let omq := ppOmq na nb
  let PA := ppPA na nb nc
  let PB := ppPB na nb
  let NA := Pv.mul omq A
  let NB := Pv.mul omq B
  let qtA := Pv.mul q (Pv.mul tau A)
  let posB := Pv.add qtA PB
  let A' := Pv.add (Pv.mul q A) PA
  let B' := Pv.add (Pv.mul q B) posB
  let dG := Pv.sub nb.eny na.eny
  let dPpos := Pv.add dG (Pv.div NA cLam)
  let dPneg := Pv.div PA cLam
  let Wp := Pv.mul cK nb.t
  let dSpos := Pv.add (Pv.add (Pv.mul Wp PA) (Pv.mul cEdge NA)) (Pv.add (Pv.mul tau A) (Pv.mulNat
      NB 2))
  let dSneg := Pv.add (Pv.add (Pv.mul Wp NA) (Pv.mul cEdge PA)) (Pv.mulNat posB 2)
  let glo := ppGlo na nb
  let ghi := ppGhi na nb
  let Alo := min A.lo (Pv.add (Pv.mul omq glo) (Pv.mul q A)).lo
  let Ahi := max A.hi (Pv.add (Pv.mul omq ghi) (Pv.mul q A)).hi
  let Blo := (Pv.mul q B).lo
  let Bhi := (Pv.add B (Pv.add (Pv.mul tau A) (Pv.mul ghi (Pv.divNat (Pv.mul cLam (Pv.mul tau tau))
      2)))).hi
  let g1hi := Pv.div (Pv.mul ghi (ppYmax na)) (Pv.mul cSg na.t)
  let ok := decide (0 < (Pv.add (ppDy na nb) (ppLt na nb)).lo) && decide (0 < nc.y.lo) &&
    decide (0 < (Pv.mul cSg nb.t).lo) && decide (0 < (Pv.mul cSg na.t).lo)
  ⟨A', B', dPpos, dPneg, dSpos, dSneg, tau, glo, ghi, Alo, Ahi, Blo, Bhi, g1hi, ok⟩

/-! ### Bins -/

/- Accumulated data over the panels of a bin. -/
structure Acc where
  dPpos : Pv
  dPneg : Pv
  dSpos : Pv
  dSneg : Pv
  glo : ℕ
  ghi : ℕ
  Alo : ℕ
  Ahi : ℕ
  Blo : ℕ
  Bhi : ℕ
  g1hi : ℕ
  ok : Bool

def Acc.zero : Acc := ⟨Pv.zero, Pv.zero, Pv.zero, Pv.zero, 2 ^ 400, 0, 2 ^ 400, 0, 2 ^ 400, 0, 0,
    true⟩

def stepAcc (acc : Acc) (po : PO) (ok : Bool) : Acc :=
  ⟨Pv.add acc.dPpos po.dPpos, Pv.add acc.dPneg po.dPneg, Pv.add acc.dSpos po.dSpos,
    Pv.add acc.dSneg po.dSneg, min acc.glo po.glo.lo, max acc.ghi po.ghi.hi,
    min acc.Alo po.Alo, max acc.Ahi po.Ahi, min acc.Blo po.Blo, max acc.Bhi po.Bhi,
    max acc.g1hi po.g1hi.hi, acc.ok && ok⟩

/- `|x - y|` bound for `x ∈ p`, `y ∈ n`. -/
def absSub (p n : Pv) : ℕ := max (p.hi - n.lo) (n.hi - p.lo)

/- Lower bound for `|x - y|`. -/
def absSubLo (p n : Pv) : ℕ := max (p.lo - n.hi) (n.lo - p.hi)

/-! The components of a bin term. `tS`, `tE` are the `t`-values at the two ends of the bin. -/

def btT (tS tE : Pv) : Pv := Pv.mul cK (Pv.sub tE tS)
def btWp (tS tE : Pv) : Pv := ⟨(Pv.mul cK tS).lo, (Pv.mul cK tE).hi⟩
def btWmax (tS tE : Pv) : ℕ := max (btWp tS tE).hi cEdge.hi
def btM (acc : Acc) (tS tE : Pv) : Pv :=
  let M0 := Pv.sub acc.dPpos acc.dPneg
  ⟨max M0.lo (Pv.mul (btT tS tE) ⟨acc.Alo, acc.Alo⟩).lo,
    min M0.hi (Pv.mul (btT tS tE) ⟨acc.Ahi, acc.Ahi⟩).hi⟩
def btD (acc : Acc) : Pv :=
  ⟨absSubLo acc.dSpos acc.dSneg, absSub acc.dSpos acc.dSneg⟩
def btG (acc : Acc) : Pv := ⟨acc.glo, acc.ghi⟩
def btA (acc : Acc) : Pv := ⟨acc.Alo, acc.Ahi⟩
def btB (acc : Acc) : Pv := ⟨acc.Blo, acc.Bhi⟩
def btLam2 : Pv := Pv.mul cLam cLam
def btPos1 (acc : Acc) (tS tE : Pv) : Pv :=
  Pv.add (Pv.add (Pv.mul (Pv.mul cLam (btWp tS tE)) (btG acc))
    (Pv.mul (Pv.mul cLam cEdge) (btA acc))) (Pv.mulNat (Pv.mul cLam (btB acc)) 2)
def btNeg1 (acc : Acc) (tS tE : Pv) : Pv :=
  Pv.add (Pv.add (Pv.mul (Pv.mul cLam cEdge) (btG acc)) (btA acc))
    (Pv.mul (Pv.mul cLam (btWp tS tE)) (btA acc))
def btPos2 (acc : Acc) (tS tE : Pv) : Pv :=
  Pv.add (Pv.add (Pv.mul (Pv.mul btLam2 cEdge) (btG acc))
    (Pv.mulNat (Pv.mul cLam (btA acc)) 2)) (Pv.mul (Pv.mul btLam2 (btWp tS tE)) (btA acc))
def btNeg2 (acc : Acc) (tS tE : Pv) : Pv :=
  Pv.add (Pv.add (Pv.mul (Pv.mul btLam2 (btWp tS tE)) (btG acc))
    (Pv.mul (Pv.mul btLam2 cEdge) (btA acc))) (Pv.mulNat (Pv.mul btLam2 (btB acc)) 2)
def btP1 (acc : Acc) (tS tE : Pv) : Pv :=
  ⟨absSub (btPos1 acc tS tE) (btNeg1 acc tS tE), absSub (btPos1 acc tS tE) (btNeg1 acc tS tE)⟩
def btP2 (acc : Acc) (tS tE : Pv) : Pv :=
  Pv.add (Pv.mul (Pv.mul cLam ⟨btWmax tS tE, btWmax tS tE⟩) ⟨acc.g1hi, acc.g1hi⟩)
    ⟨absSub (btPos2 acc tS tE) (btNeg2 acc tS tE), absSub (btPos2 acc tS tE) (btNeg2 acc tS tE)⟩
def btA1 (acc : Acc) : Pv :=
  Pv.mul cLam ⟨absSub (btG acc) (btA acc), absSub (btG acc) (btA acc)⟩
def btAlo (acc : Acc) : Pv := ⟨acc.Alo, acc.Alo⟩
def btR (acc : Acc) (tS tE : Pv) : Pv :=
  Pv.mulNat (Pv.add (Pv.div (btP2 acc tS tE) (btAlo acc))
    (Pv.divSq (Pv.mul (btP1 acc tS tE) (btA1 acc)) acc.Alo)) 2
def btRho (acc : Acc) (tS tE : Pv) : Pv := Pv.mul (btR acc tS tE) (btT tS tE)
def btLow (acc : Acc) (tS tE : Pv) : Pv :=
  Pv.div (Pv.mulNat (Pv.mul (btD acc) (btD acc)) 4) (btM acc tS tE)
def btUp (acc : Acc) (tS tE : Pv) : Pv :=
  Pv.add (btLow acc tS tE) (Pv.mul (btM acc tS tE)
    (Pv.mul (btRho acc tS tE) (btRho acc tS tE)))

/- Lower and upper contributions of a bin, and a validity flag. -/
def binTerms (acc : Acc) (tS tE : Pv) : ℕ × ℕ × Bool :=
  ((btLow acc tS tE).lo, (btUp acc tS tE).hi,
    acc.ok && decide (0 < (btM acc tS tE).lo) && decide (0 < acc.Alo))

/- State while running panels: remaining nodes, current node `la` with its values `na`,
the enclosures `A`, `B` there, and the bin accumulator. -/
structure PS where
  ls : List ℤ
  la : ℤ
  na : NV
  A : Pv
  B : Pv
  acc : Acc

/- One panel step. -/
def stepP (ps : PS) : PS :=
  match ps.ls with
  | [] => { ps with acc := { ps.acc with ok := false } }
  | lb :: ls =>
    let nb := mkNode lb
    let nc := mkNode ((ps.la + lb) / 2)
    let po := panelStep ps.na nb nc ps.A ps.B
    let ok := decide (lb < ps.la) && decide ((ps.la + lb) % 2 = 0) && po.ok
    ⟨ls, lb, nb, po.A, po.B, stepAcc ps.acc po ok⟩

/- Run `n` panels. -/
def runPanels : ℕ → PS → PS
  | 0, ps => ps
  | n + 1, ps => runPanels n (stepP ps)

/- Checkpoint state between chunks. -/
structure St where
  la : ℤ
  A : Pv
  B : Pv
  lo : ℕ
  up : ℕ
  ok : Bool
  deriving DecidableEq

/- Loop over bins, threading the current node values. -/
def runBinsGo : List ℕ → PS → ℕ → ℕ → Bool → PS × ℕ × ℕ × Bool
  | [], ps, lo, up, ok => (ps, lo, up, ok)
  | n :: bs, ps, lo, up, ok =>
    let r := runPanels n ps
    let tt := binTerms r.acc ps.na.t r.na.t
    runBinsGo bs { r with acc := Acc.zero } (lo + tt.1) (up + tt.2.1)
      (ok && tt.2.2 && decide (0 < n))

/- One chunk of bins. -/
def runChunk (ls : List ℤ) (bs : List ℕ) (st : St) : St :=
  let r := runBinsGo bs ⟨ls, st.la, mkNode st.la, st.A, st.B, Acc.zero⟩ st.lo st.up st.ok
  ⟨r.1.la, r.1.A, r.1.B, r.2.1, r.2.2.1, r.2.2.2 && r.1.ls.isEmpty⟩

/- Burn-in: `n` panels without bins. -/
def runBurn (ls : List ℤ) (n : ℕ) (st : St) : St :=
  let r := runPanels n ⟨ls, st.la, mkNode st.la, st.A, st.B, Acc.zero⟩
  ⟨r.la, r.A, r.B, st.lo, st.up, st.ok && r.acc.ok && r.ls.isEmpty⟩

/- The initial state at node `l0`: `A ∈ [0, g(W₀)]`, `B ∈ [0, g(W₀)/λ]`. -/
def initSt (l0 : ℤ) : St :=
  let n0 := mkNode l0
  let g0 := Pv.div (Pv.mul n0.y n0.eny) (Pv.mul cSg n0.t)
  ⟨l0, ⟨0, g0.hi⟩, ⟨0, (Pv.div g0 cLam).hi⟩, 0, 0,
    decide (0 < (Pv.mul cSg n0.t).lo) && decide (cXi1.hi ≤ n0.y.lo)⟩

/- Decode `cnt` digits in base `2^w` from a natural number. -/
def decodeNat (w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | cnt + 1, n => n % 2 ^ w :: decodeNat w cnt (n / 2 ^ w)

def decodeInts (n cnt : ℕ) : List ℤ :=
  (decodeNat 32 cnt n).map fun x => (x : ℤ) - 2 ^ 31

def decodeBins (n cnt : ℕ) : List ℕ := decodeNat 16 cnt n


/- A checkpoint state from its seven words. -/
def stOfWords (w : List ℕ) : St :=
  ⟨(w.getD 0 0 : ℤ) - 2 ^ 31, ⟨w.getD 1 0, w.getD 2 0⟩, ⟨w.getD 3 0, w.getD 4 0⟩, w.getD 5 0,
    w.getD 6 0, true⟩

/- Verify all chunks: from checkpoint state `st`, with remaining states `sts` (seven words each).
Returns the final state. -/
def verifyChunks : List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → St → Option St
  | l :: ls, lc :: lcs, b :: bs, bc :: bcs, sts, st =>
    let st' := stOfWords (sts.take 7)
    if runChunk (decodeInts l lc) (decodeBins b bc) st = st' then
      verifyChunks ls lcs bs bcs (sts.drop 7) st'
    else none
  | [], [], [], [], sts, st => if sts.isEmpty then some st else none
  | _, _, _, _, _, _ => none

/- The whole certificate run: burn-in from `l0`, then the chunks. -/
def runCert (l0 : ℤ) (burnL burnN : ℕ) (chL chLc chB chBc sts : List ℕ) : Option St :=
  let st1 := stOfWords (sts.take 7)
  if runBurn (decodeInts burnL burnN) burnN (initSt l0) = st1 then
    verifyChunks chL chLc chB chBc (sts.drop 7) st1
  else none

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Num

end Cert

section Conv

/-! # Convolution with the exponential density

For a bounded kernel `k`, `cv0 lam k W = ∫ s, w s * k (W - s)` and
`cv1 lam k W = ∫ s, w s * (s * k (W - s))`, with `w` the exponential density.  They satisfy a
semigroup recursion and, for `C¹` kernels, differential identities.
-/


open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Conv

open Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore

/- Convolution of the exponential density with `k`. -/
def cv0 (lam : ℝ) (k : ℝ → ℝ) (W : ℝ) : ℝ := ∫ s, exponentialPDFReal lam s * k (W - s)

/- First-moment convolution. -/
def cv1 (lam : ℝ) (k : ℝ → ℝ) (W : ℝ) : ℝ := ∫ s, exponentialPDFReal lam s * (s * k (W - s))

variable {lam : ℝ} {k k' : ℝ → ℝ} {C C' : ℝ}

theorem integrable_cv0 (hlam : 0 < lam) (hk : Measurable k) (hC : ∀ x, |k x| ≤ C) (W : ℝ) :
    Integrable (fun s => exponentialPDFReal lam s * k (W - s)) := by
  refine Integrable.mono' ((integrable_exponentialPDFReal hlam).mul_const C)
    ((measurable_exponentialPDFReal lam).mul (hk.comp (measurable_const.sub measurable_id))
      ).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (exponentialPDFReal_nonneg' hlam.le s)]
  exact mul_le_mul_of_nonneg_left (hC _) (exponentialPDFReal_nonneg' hlam.le s)

theorem integrable_cv1 (hlam : 0 < lam) (hk : Measurable k) (hC : ∀ x, |k x| ≤ C) (W : ℝ) :
    Integrable (fun s => exponentialPDFReal lam s * (s * k (W - s))) := by
  refine Integrable.mono' ((integrable_mul_exponentialPDFReal hlam).norm.mul_const C)
    ((measurable_exponentialPDFReal lam).mul (measurable_id.mul
      (hk.comp (measurable_const.sub measurable_id)))).aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  have hw := exponentialPDFReal_nonneg' hlam.le s
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, abs_mul]
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
  nlinarith [abs_nonneg s, abs_nonneg (k (W - s)), hC (W - s), mul_nonneg hw (abs_nonneg s),
    mul_le_mul_of_nonneg_left (hC (W - s)) (mul_nonneg hw (abs_nonneg s))]


theorem measurable_of_hasDerivAt (hk : ∀ x, HasDerivAt k (k' x) x) : Measurable k :=
  (continuous_iff_continuousAt.2 fun x => (hk x).continuousAt).measurable

theorem hasDerivAt_cv0 (hlam : 0 < lam) (hk : ∀ x, HasDerivAt k (k' x) x)
    (hC : ∀ x, |k x| ≤ C) (hC' : ∀ x, |k' x| ≤ C') (W : ℝ) :
    HasDerivAt (cv0 lam k) (cv0 lam k' W) W := by
  have hkm := measurable_of_hasDerivAt hk
  have hk'm : Measurable k' := by
    have e : k' = deriv k := funext fun x => (hk x).deriv.symm
    rw [e]; exact measurable_deriv k
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun W s => exponentialPDFReal lam s * k (W - s))
    (F' := fun W s => exponentialPDFReal lam s * k' (W - s))
    (bound := fun s => exponentialPDFReal lam s * C') (x₀ := W) (s := Set.univ)
    Filter.univ_mem
    (Eventually.of_forall fun W' =>
      ((measurable_exponentialPDFReal lam).mul
        (hkm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
    (integrable_cv0 hlam hkm hC W)
    ((measurable_exponentialPDFReal lam).mul
      (hk'm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    (Eventually.of_forall fun s W' _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (exponentialPDFReal_nonneg' hlam.le s)]
      exact mul_le_mul_of_nonneg_left (hC' _) (exponentialPDFReal_nonneg' hlam.le s))
    ((integrable_exponentialPDFReal hlam).mul_const C')
    (Eventually.of_forall fun s W' _ =>
      ((hk (W' - s)).comp_sub_const W' s).const_mul (exponentialPDFReal lam s))).2
  exact this

theorem hasDerivAt_cv1 (hlam : 0 < lam) (hk : ∀ x, HasDerivAt k (k' x) x)
    (hC : ∀ x, |k x| ≤ C) (hC' : ∀ x, |k' x| ≤ C') (W : ℝ) :
    HasDerivAt (cv1 lam k) (cv1 lam k' W) W := by
  have hkm := measurable_of_hasDerivAt hk
  have hk'm : Measurable k' := by
    have e : k' = deriv k := funext fun x => (hk x).deriv.symm
    rw [e]; exact measurable_deriv k
  have hmul : ∀ s : ℝ, 0 ≤ exponentialPDFReal lam s := exponentialPDFReal_nonneg' hlam.le
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun W s => exponentialPDFReal lam s * (s * k (W - s)))
    (F' := fun W s => exponentialPDFReal lam s * (s * k' (W - s)))
    (bound := fun s => |s| * exponentialPDFReal lam s * C') (x₀ := W) (s := Set.univ)
    Filter.univ_mem
    (Eventually.of_forall fun W' =>
      ((measurable_exponentialPDFReal lam).mul (measurable_id.mul
        (hkm.comp (measurable_const.sub measurable_id)))).aestronglyMeasurable)
    (integrable_cv1 hlam hkm hC W)
    ((measurable_exponentialPDFReal lam).mul (measurable_id.mul
      (hk'm.comp (measurable_const.sub measurable_id)))).aestronglyMeasurable
    (Eventually.of_forall fun s W' _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hmul s), abs_mul]
      have := mul_le_mul_of_nonneg_left (hC' (W' - s)) (mul_nonneg (hmul s) (abs_nonneg s))
      nlinarith)
    ((integrable_mul_exponentialPDFReal hlam).abs.mul_const C' |>.congr
      (Eventually.of_forall fun s => by simp only [abs_mul, abs_of_nonneg (hmul s)]))
    (Eventually.of_forall fun s W' _ =>
      (((hk (W' - s)).comp_sub_const W' s).const_mul s).const_mul (exponentialPDFReal lam s))).2
  exact this


theorem integral_w_mul (lam : ℝ) (h : ℝ → ℝ) :
    ∫ s, exponentialPDFReal lam s * h s =
      ∫ s in Set.Ioi 0, lam * Real.exp (-(lam * s)) * h s := by
  have e : (fun s => exponentialPDFReal lam s * h s) =
      Set.indicator (Set.Ici 0) (fun s => lam * Real.exp (-(lam * s)) * h s) := by
    funext s
    rw [exponentialPDFReal_eq]
    by_cases hs : 0 ≤ s <;> simp [Set.indicator, hs]
  rw [e, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]

theorem integrableOn_w_mul {lam : ℝ} {h : ℝ → ℝ}
    (hh : Integrable (fun s => exponentialPDFReal lam s * h s)) :
    IntegrableOn (fun s => lam * Real.exp (-(lam * s)) * h s) (Set.Ioi 0) := by
  refine hh.integrableOn.congr_fun (fun s hs => ?_) measurableSet_Ioi
  beta_reduce
  rw [exponentialPDFReal_eq, ite_eq_left (le_of_lt hs)]

theorem cv0_deriv_eq (hlam : 0 < lam) (hk : ∀ x, HasDerivAt k (k' x) x)
    (hC : ∀ x, |k x| ≤ C) (hC' : ∀ x, |k' x| ≤ C') (W : ℝ) :
    cv0 lam k' W = lam * k W - lam * cv0 lam k W := by
  have hkm := measurable_of_hasDerivAt hk
  have hk'm : Measurable k' := by
    have e : k' = deriv k := funext fun x => (hk x).deriv.symm
    rw [e]; exact measurable_deriv k
  unfold cv0
  rw [integral_w_mul, integral_w_mul]
  have hI0 := integrableOn_w_mul (integrable_cv0 hlam hkm hC W)
  have hI1 := integrableOn_w_mul (integrable_cv0 hlam hk'm hC' W)
  set u : ℝ → ℝ := fun s => lam * Real.exp (-(lam * s)) with hu
  set u' : ℝ → ℝ := fun s => -(lam * lam * Real.exp (-(lam * s))) with hu'
  set v : ℝ → ℝ := fun s => -k (W - s) with hv
  set v' : ℝ → ℝ := fun s => k' (W - s) with hv'
  have hud : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt u (u' s) s := fun s _ => by
    have := ((hasDerivAt_id s).const_mul lam).neg.exp.const_mul lam
    simp only [hu, hu']
    convert this using 1 <;> simp; ring
  have hvd : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt v (v' s) s := fun s _ => by
    have h3 := ((hk (W - s)).comp_const_sub W s).neg
    exact h3.congr_deriv (by simp [hv'])
  have hcont : Continuous (fun s => u s * v s) := by
    have hkc : Continuous k := continuous_iff_continuousAt.2 fun x => (hk x).continuousAt
    simp only [hu, hv]
    fun_prop
  have hzero : Tendsto (fun s => u s * v s) (𝓝[>] 0) (𝓝 (lam * (-k W))) := by
    have := hcont.tendsto 0
    simp only [hu, hv] at this ⊢
    simpa using tendsto_nhdsWithin_of_tendsto_nhds this
  have hinf : Tendsto (fun s => u s * v s) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun s => lam * Real.exp (-(lam * s)) * C) (fun s => ?_) ?_
    · simp only [hu, hv, Real.norm_eq_abs, abs_mul, abs_neg]
      rw [abs_of_pos hlam, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hC _) (by positivity)
    · have : Tendsto (fun s : ℝ => Real.exp (-(lam * s))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_id.const_mul_atTop hlam))
      simpa using (this.const_mul lam).mul_const C
  have key := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (u := u) (v := v) (u' := u') (v' := v')
    hud hvd (by exact hI1)
    (by
      simp only [Pi.mul_def, hu', hv]
      refine IntegrableOn.congr_fun (hI0.const_mul lam) (fun s _ => ?_) measurableSet_Ioi
      ring)
    hzero hinf
  simp only [hu, hv'] at key
  have e2 : ∫ s in Set.Ioi (0:ℝ), u' s * v s =
      lam * ∫ s in Set.Ioi (0:ℝ), lam * Real.exp (-(lam * s)) * k (W - s) := by
    rw [← integral_const_mul]; congr 1; funext s; simp only [hu', hv]; ring
  rw [e2] at key
  have e3 : ∫ s in Set.Ioi (0:ℝ), lam * Real.exp (-(lam * s)) * k' (W - s) = lam * k W - lam * ∫ s
      in Set.Ioi (0:ℝ), lam * Real.exp (-(lam * s)) * k (W - s) := by
    linarith
  exact e3


theorem cv1_deriv_eq (hlam : 0 < lam) (hk : ∀ x, HasDerivAt k (k' x) x)
    (hC : ∀ x, |k x| ≤ C) (hC' : ∀ x, |k' x| ≤ C') (W : ℝ) :
    cv1 lam k' W = cv0 lam k W - lam * cv1 lam k W := by
  have hkm := measurable_of_hasDerivAt hk
  have hk'm : Measurable k' := by
    have e : k' = deriv k := funext fun x => (hk x).deriv.symm
    rw [e]; exact measurable_deriv k
  unfold cv1 cv0
  rw [integral_w_mul, integral_w_mul, integral_w_mul]
  have hI0 := integrableOn_w_mul (integrable_cv0 hlam hkm hC W)
  have hI1 := integrableOn_w_mul (integrable_cv1 hlam hkm hC W)
  have hI1' := integrableOn_w_mul (integrable_cv1 hlam hk'm hC' W)
  set u : ℝ → ℝ := fun s => lam * s * Real.exp (-(lam * s)) with hu
  set u' : ℝ → ℝ := fun s => lam * Real.exp (-(lam * s)) * (1 - lam * s) with hu'
  set v : ℝ → ℝ := fun s => -k (W - s) with hv
  set v' : ℝ → ℝ := fun s => k' (W - s) with hv'
  have hud : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt u (u' s) s := fun s _ => by
    have h1 := ((hasDerivAt_id s).const_mul lam)
    have h2 := ((hasDerivAt_id s).const_mul lam).neg.exp
    have := (h1.mul h2)
    simp only [hu, hu']
    convert this using 1
    · funext x; simp
    · simp; ring
  have hvd : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt v (v' s) s := fun s _ => by
    have h3 := ((hk (W - s)).comp_const_sub W s).neg
    exact h3.congr_deriv (by simp [hv'])
  have hcont : Continuous (fun s => u s * v s) := by
    have hkc : Continuous k := continuous_iff_continuousAt.2 fun x => (hk x).continuousAt
    simp only [hu, hv]
    fun_prop
  have hzero : Tendsto (fun s => u s * v s) (𝓝[>] 0) (𝓝 0) := by
    have := hcont.tendsto 0
    simp only [hu, hv] at this ⊢
    simpa using tendsto_nhdsWithin_of_tendsto_nhds this
  have hinf : Tendsto (fun s => u s * v s) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-lam * x)) atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 lam hlam
    refine squeeze_zero_norm' (a := fun s => lam * C * (s ^ (1 : ℝ) * Real.exp (-lam * s)))
      ?_ (by simpa using h0.const_mul (lam * C))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    simp only [hu, hv, Real.norm_eq_abs, abs_mul, abs_neg, Real.rpow_one]
    rw [abs_of_pos hlam, abs_of_nonneg hs, abs_of_pos (Real.exp_pos _), neg_mul]
    have := mul_le_mul_of_nonneg_left (hC (W - s)) (by positivity : 0 ≤ lam * s * Real.exp (-(lam *
        s)))
    nlinarith [this]
  have key := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (u := u) (v := v) (u' := u') (v' := v')
    hud hvd
    (by
      refine IntegrableOn.congr_fun hI1' (fun s _ => ?_) measurableSet_Ioi
      simp only [Pi.mul_apply, hu, hv']; ring)
    (by
      refine IntegrableOn.congr_fun ((hI0.const_mul (-1)).add (hI1.const_mul lam))
        (fun s _ => ?_) measurableSet_Ioi
      simp only [Pi.mul_apply, Pi.add_apply, hu', hv]; ring)
    hzero hinf
  have e1 : ∫ s in Set.Ioi (0:ℝ), u s * v' s =
      ∫ s in Set.Ioi (0:ℝ), lam * Real.exp (-(lam * s)) * (s * k' (W - s)) := by
    congr 1; funext s; simp only [hu, hv']; ring
  have e2 : ∫ s in Set.Ioi (0:ℝ), u' s * v s =
      -(∫ s in Set.Ioi (0:ℝ), lam * Real.exp (-(lam * s)) * k (W - s)) +
        lam * ∫ s in Set.Ioi (0:ℝ), lam * Real.exp (-(lam * s)) * (s * k (W - s)) := by
    have h2 : IntegrableOn (fun s => lam * Real.exp (-(lam * s)) * (s * k (W - s))) (Set.Ioi 0) :=
        hI1
    have h0n : IntegrableOn (fun s => -(lam * Real.exp (-(lam * s)) * k (W - s))) (Set.Ioi 0) :=
      hI0.neg
    have h3 : IntegrableOn (fun s => lam * (lam * Real.exp (-(lam * s)) * (s * k (W - s))))
        (Set.Ioi 0) := h2.const_mul lam
    rw [← integral_const_mul, ← integral_neg, ← integral_add h0n h3]
    congr 1; funext s; simp only [hu', hv]; ring
  rw [e1, e2] at key
  linarith

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Conv

end

end Conv

section Conv2

/-! # Semigroup recursion for the exponential convolutions -/


open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Conv

open Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore

variable {lam : ℝ} {k : ℝ → ℝ} {C : ℝ}

theorem integral_Ioi_comp_add (F : ℝ → ℝ) (τ : ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), F (x + τ) = ∫ x in Set.Ioi τ, F x := by
  have h := (measurePreserving_add_right volume τ).setIntegral_preimage_emb
    (MeasurableEquiv.addRight τ).measurableEmbedding F (Set.Ioi τ)
  simpa using h

theorem cv0_split (hlam : 0 < lam) (hk : Measurable k) (hC : ∀ x, |k x| ≤ C) {a τ : ℝ}
    (hτ0 : 0 ≤ τ) :
    cv0 lam k (a + τ) = (∫ s in (0 : ℝ)..τ, lam * Real.exp (-(lam * s)) * k (a + τ - s)) +
      Real.exp (-(lam * τ)) * cv0 lam k a := by
  have i1 := integrableOn_w_mul (integrable_cv0 hlam hk hC (a + τ))
  unfold cv0
  rw [integral_w_mul, integral_w_mul]
  set F : ℝ → ℝ := fun s => lam * Real.exp (-(lam * s)) * k (a + τ - s) with hF
  have hu : Set.Ioc 0 τ ∪ Set.Ioi τ = Set.Ioi (0 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi hτ0
  have hI1 : IntegrableOn F (Set.Ioc 0 τ) := i1.mono_set (fun x hx => hx.1)
  have hI2 : IntegrableOn F (Set.Ioi τ) := i1.mono_set (fun x hx => lt_of_le_of_lt hτ0 hx)
  have e1 : ∫ s in Set.Ioi (0 : ℝ), F s = (∫ s in Set.Ioc 0 τ, F s) + ∫ s in Set.Ioi τ, F s := by
    have := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hI1 hI2
    rw [hu] at this
    exact this
  have e2 : ∫ s in Set.Ioi τ, F s =
      Real.exp (-(lam * τ)) * ∫ s in Set.Ioi (0 : ℝ), lam * Real.exp (-(lam * s)) * k (a - s) := by
    rw [← integral_Ioi_comp_add F τ, ← integral_const_mul]
    congr 1; funext x
    simp only [hF]
    have : a + τ - (x + τ) = a - x := by ring
    rw [this, show -(lam * (x + τ)) = -(lam * x) + -(lam * τ) by ring, Real.exp_add]
    ring
  rw [e1, e2, intervalIntegral.integral_of_le hτ0]


theorem cv1_split (hlam : 0 < lam) (hk : Measurable k) (hC : ∀ x, |k x| ≤ C) {a τ : ℝ}
    (hτ0 : 0 ≤ τ) :
    cv1 lam k (a + τ) =
      (∫ s in (0 : ℝ)..τ, lam * Real.exp (-(lam * s)) * (s * k (a + τ - s))) +
      Real.exp (-(lam * τ)) * (cv1 lam k a + τ * cv0 lam k a) := by
  have i1 := integrableOn_w_mul (integrable_cv1 hlam hk hC (a + τ))
  have ia1 := integrableOn_w_mul (integrable_cv1 hlam hk hC a)
  have ia0 := integrableOn_w_mul (integrable_cv0 hlam hk hC a)
  have hcv1 : cv1 lam k a = ∫ s in Set.Ioi (0 : ℝ), lam * Real.exp (-(lam * s)) * (s * k (a - s))
      := by
    unfold cv1; rw [integral_w_mul]
  have hcv0 : cv0 lam k a = ∫ s in Set.Ioi (0 : ℝ), lam * Real.exp (-(lam * s)) * k (a - s) := by
    unfold cv0; rw [integral_w_mul]
  have hb : cv1 lam k (a + τ) = ∫ s in Set.Ioi (0 : ℝ),
      lam * Real.exp (-(lam * s)) * (s * k (a + τ - s)) := by
    unfold cv1; rw [integral_w_mul]
  rw [hb]
  set F : ℝ → ℝ := fun s => lam * Real.exp (-(lam * s)) * (s * k (a + τ - s)) with hF
  have hu : Set.Ioc 0 τ ∪ Set.Ioi τ = Set.Ioi (0 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi hτ0
  have hI1 : IntegrableOn F (Set.Ioc 0 τ) := i1.mono_set (fun x hx => hx.1)
  have hI2 : IntegrableOn F (Set.Ioi τ) := i1.mono_set (fun x hx => lt_of_le_of_lt hτ0 hx)
  have e1 : ∫ s in Set.Ioi (0 : ℝ), F s = (∫ s in Set.Ioc 0 τ, F s) + ∫ s in Set.Ioi τ, F s := by
    have := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hI1 hI2
    rw [hu] at this
    exact this
  have e2 : ∫ s in Set.Ioi τ, F s = Real.exp (-(lam * τ)) *
      ((∫ s in Set.Ioi (0 : ℝ), lam * Real.exp (-(lam * s)) * (s * k (a - s))) +
        τ * ∫ s in Set.Ioi (0 : ℝ), lam * Real.exp (-(lam * s)) * k (a - s)) := by
    have hsum : (∫ s in Set.Ioi (0 : ℝ), lam * Real.exp (-(lam * s)) * (s * k (a - s))) +
        τ * ∫ s in Set.Ioi (0 : ℝ), lam * Real.exp (-(lam * s)) * k (a - s) =
        ∫ s in Set.Ioi (0 : ℝ), (lam * Real.exp (-(lam * s)) * (s * k (a - s)) +
          τ * (lam * Real.exp (-(lam * s)) * k (a - s))) := by
      rw [integral_add ia1 (ia0.const_mul τ), integral_const_mul]
    rw [hsum, ← integral_Ioi_comp_add F τ, ← integral_const_mul]
    congr 1; funext x
    simp only [hF]
    have : a + τ - (x + τ) = a - x := by ring
    rw [this, show -(lam * (x + τ)) = -(lam * x) + -(lam * τ) by ring, Real.exp_add]
    ring
  rw [e1, e2, intervalIntegral.integral_of_le hτ0, hcv1, hcv0]


theorem integral_exp_panel (_hlam : 0 < lam) (τ : ℝ) :
    ∫ s in (0 : ℝ)..τ, lam * Real.exp (-(lam * s)) = 1 - Real.exp (-(lam * τ)) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := τ)
    (f := fun s => -Real.exp (-(lam * s))) (f' := fun s => lam * Real.exp (-(lam * s)))
    (fun s _ => by
      have := ((hasDerivAt_id' s).const_mul lam).neg.exp.neg
      exact this.congr_deriv (by simp; ring))
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [h]; simp; ring

theorem integral_exp_mul_panel (hlam : 0 < lam) (τ : ℝ) :
    ∫ s in (0 : ℝ)..τ, lam * Real.exp (-(lam * s)) * s =
      (1 - Real.exp (-(lam * τ)) * (1 + lam * τ)) / lam := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := τ)
    (f := fun s => -(s * Real.exp (-(lam * s))) - Real.exp (-(lam * s)) / lam)
    (f' := fun s => lam * Real.exp (-(lam * s)) * s)
    (fun s _ => by
      have h1 := ((hasDerivAt_id' s).mul ((hasDerivAt_id' s).const_mul lam).neg.exp).neg
      have h2 := (((hasDerivAt_id' s).const_mul lam).neg.exp.div_const lam).neg
      have := h1.add h2
      exact this.congr_deriv (by simp; field_simp; ring))
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [h]; simp; field_simp; ring

theorem panel0_bounds (hlam : 0 < lam) (hk : Continuous k) {a τ klo khi : ℝ} (hτ0 : 0 ≤ τ)
    (hb : ∀ v, a ≤ v → v ≤ a + τ → klo ≤ k v ∧ k v ≤ khi) :
    klo * (1 - Real.exp (-(lam * τ))) ≤
        ∫ s in (0 : ℝ)..τ, lam * Real.exp (-(lam * s)) * k (a + τ - s) ∧
      ∫ s in (0 : ℝ)..τ, lam * Real.exp (-(lam * s)) * k (a + τ - s) ≤
        khi * (1 - Real.exp (-(lam * τ))) := by
  have hI : ∀ c : ℝ, ∫ s in (0 : ℝ)..τ, lam * Real.exp (-(lam * s)) * c =
      c * (1 - Real.exp (-(lam * τ))) := fun c => by
    rw [show (fun s => lam * Real.exp (-(lam * s)) * c) =
      fun s => (lam * Real.exp (-(lam * s))) * c from rfl, intervalIntegral.integral_mul_const,
      integral_exp_panel hlam]; ring
  have hcont : Continuous (fun s => lam * Real.exp (-(lam * s)) * k (a + τ - s)) := by fun_prop
  have hpos : ∀ s, 0 ≤ lam * Real.exp (-(lam * s)) := fun s => by positivity
  constructor
  · rw [← hI]
    refine intervalIntegral.integral_mono_on hτ0 (by apply Continuous.intervalIntegrable; fun_prop)
      (hcont.intervalIntegrable _ _) fun s hs => ?_
    exact mul_le_mul_of_nonneg_left (hb (a + τ - s) (by linarith [hs.2]) (by linarith [hs.1])).1
        (hpos s)
  · rw [← hI]
    refine intervalIntegral.integral_mono_on hτ0 (hcont.intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable; fun_prop) fun s hs => ?_
    exact mul_le_mul_of_nonneg_left (hb (a + τ - s) (by linarith [hs.2]) (by linarith [hs.1])).2
        (hpos s)

theorem panel1_bounds (hlam : 0 < lam) (hk : Continuous k) {a τ klo khi : ℝ} (hτ0 : 0 ≤ τ)
    (hb : ∀ v, a ≤ v → v ≤ a + τ → klo ≤ k v ∧ k v ≤ khi) :
    klo * ((1 - Real.exp (-(lam * τ)) * (1 + lam * τ)) / lam) ≤
        ∫ s in (0 : ℝ)..τ, lam * Real.exp (-(lam * s)) * (s * k (a + τ - s)) ∧
      ∫ s in (0 : ℝ)..τ, lam * Real.exp (-(lam * s)) * (s * k (a + τ - s)) ≤
        khi * ((1 - Real.exp (-(lam * τ)) * (1 + lam * τ)) / lam) := by
  have hI : ∀ c : ℝ, ∫ s in (0 : ℝ)..τ, lam * Real.exp (-(lam * s)) * (s * c) =
      c * ((1 - Real.exp (-(lam * τ)) * (1 + lam * τ)) / lam) := fun c => by
    have : (fun s : ℝ => lam * Real.exp (-(lam * s)) * (s * c)) =
        fun s => (lam * Real.exp (-(lam * s)) * s) * c := by funext s; ring
    rw [this, intervalIntegral.integral_mul_const, integral_exp_mul_panel hlam]; ring
  have hcont : Continuous (fun s => lam * Real.exp (-(lam * s)) * (s * k (a + τ - s))) := by
    fun_prop
  have hpos : ∀ s ∈ Set.Icc (0 : ℝ) τ, 0 ≤ lam * Real.exp (-(lam * s)) * s := fun s hs => by
    have := hs.1; positivity
  constructor
  · rw [← hI]
    refine intervalIntegral.integral_mono_on hτ0 (by apply Continuous.intervalIntegrable; fun_prop)
      (hcont.intervalIntegrable _ _) fun s hs => ?_
    have := mul_le_mul_of_nonneg_left (hb (a + τ - s) (by linarith [hs.2]) (by linarith [hs.1])).1
        (hpos s hs)
    calc _ = lam * Real.exp (-(lam * s)) * s * klo := by ring
      _ ≤ lam * Real.exp (-(lam * s)) * s * k (a + τ - s) := by linarith
      _ = _ := by ring
  · rw [← hI]
    refine intervalIntegral.integral_mono_on hτ0 (hcont.intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable; fun_prop) fun s hs => ?_
    have := mul_le_mul_of_nonneg_left (hb (a + τ - s) (by linarith [hs.2]) (by linarith [hs.1])).2
        (hpos s hs)
    calc lam * Real.exp (-(lam * s)) * (s * k (a + τ - s)) =
        lam * Real.exp (-(lam * s)) * s * k (a + τ - s) := by ring
      _ ≤ lam * Real.exp (-(lam * s)) * s * khi := by linarith
      _ = _ := by ring

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Conv

end

end Conv2

section Convolution

/-! # Laws with density: scaling and sums of independent variables -/


open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore

/- Scaling a law with density: `c X` has density `φ (y / c) / c`. -/
theorem map_mul_left_withDensity {φ : ℝ → ℝ} (hφ : Measurable φ) {c : ℝ} (hc : 0 < c) :
    (volume.withDensity fun x => ENNReal.ofReal (φ x)).map (c * ·) =
      volume.withDensity fun y => ENNReal.ofReal (φ (y / c) / c) := by
  refine Measure.ext_of_lintegral _ fun ψ hψ => ?_
  have hm : Measurable (c * · : ℝ → ℝ) := measurable_const_mul c
  rw [lintegral_map hψ hm, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hψ]
  have h := Real.map_volume_mul_left (a := c) hc.ne'
  have key : ∫⁻ y, (ψ y * ENNReal.ofReal (φ (y / c) / c)) =
      ENNReal.ofReal c⁻¹ * ∫⁻ y, ψ y * ENNReal.ofReal (φ (y / c)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; funext y
    rw [div_eq_mul_inv (φ _), ENNReal.ofReal_mul' (by positivity)]
    ring
  have key2 : ∫⁻ x, (ψ (c * x) * ENNReal.ofReal (φ x)) =
      ∫⁻ y, ψ y * ENNReal.ofReal (φ (y / c)) ∂(volume.map (c * ·)) := by
    rw [lintegral_map (by fun_prop) hm]
    congr 1; funext x
    rw [mul_div_cancel_left₀ _ hc.ne']
  simp only [Pi.mul_apply]
  simp_rw [mul_comm (ENNReal.ofReal _) (ψ _)]
  rw [key, key2, h, lintegral_smul_measure, abs_of_pos (inv_pos.2 hc), smul_eq_mul]


/- `HasLaw` of a scaled variable with density. -/
theorem hasLaw_mul_left_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {φ : ℝ → ℝ} (hφ : Measurable φ) {c : ℝ} (hc : 0 < c)
    (hX : HasLaw X (volume.withDensity fun x => ENNReal.ofReal (φ x)) P) :
    HasLaw (fun ω => c * X ω) (volume.withDensity fun y => ENNReal.ofReal (φ (y / c) / c)) P := by
  have h := (⟨(measurable_const_mul c).aemeasurable,
    map_mul_left_withDensity hφ hc⟩ : HasLaw (c * ·) _ (volume.withDensity fun x => ENNReal.ofReal
        (φ x))).comp hX
  exact h

/- The law of a sum of independent variables with densities. -/
theorem hasLaw_add_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {φ ψ : ℝ → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hX : HasLaw X (volume.withDensity fun x => ENNReal.ofReal (φ x)) P)
    (hY : HasLaw Y (volume.withDensity fun x => ENNReal.ofReal (ψ x)) P)
    (hXY : IndepFun X Y P) [IsFiniteMeasure P] :
    HasLaw (fun ω => X ω + Y ω)
      (volume.withDensity fun x => ∫⁻ y, ENNReal.ofReal (φ y) * ENNReal.ofReal (ψ (x - y))) P := by
  have h := IndepFun.hasLaw_fun_add hX hY hXY
  rw [conv_withDensity_eq_lconvolution (by fun_prop) (by fun_prop)] at h
  have e : ((fun x => ENNReal.ofReal (φ x)) ⋆ₗ[volume] fun x => ENNReal.ofReal (ψ x)) =
      fun x => ∫⁻ y, ENNReal.ofReal (φ y) * ENNReal.ofReal (ψ (x - y)) := by
    funext x; rw [lconvolution_def]
    simp only [neg_add_eq_sub]
  rwa [e] at h



/- A probability density has an integrable real density. -/
theorem integrable_of_hasLaw_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hX : HasLaw X (volume.withDensity fun x => ENNReal.ofReal (φ x)) P) : Integrable φ := by
  have : IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (φ x)) :=
    hX.isProbabilityMeasure_iff.1 inferInstance
  refine ⟨hφ.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hφ0)]
  have h := measure_univ (μ := volume.withDensity fun x => ENNReal.ofReal (φ x))
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [h]; exact ENNReal.one_lt_top


end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore

end

end Convolution

section Shape

/-! # SHAPE reactivity densities -/


@[expose] public section

namespace WantedExt.Biology.ShapeConformationalRatioWanted

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Probability.Statistics.FisherInformation

noncomputable def unpairedDensity (x : ℝ) : ℝ := exponentialPDFReal 1.46797 x

/-- The empirical center-paired GEV law, with its support restriction. -/
noncomputable def pairedDensity (x : ℝ) : ℝ :=
  let t := 1 + (0.762581 : ℝ) * ((x - 0.0395857) / 0.0492536)
  if 0 < t then
    (1 / (0.0492536 : ℝ)) * t ^ (-1 - 1 / (0.762581 : ℝ)) *
      Real.exp (-(t ^ (-(1 / (0.762581 : ℝ)))))
  else 0

/-- For `0 < p < 1`, the weighted convolution
`x ↦ ∫ y, unpairedDensity (y / p) * pairedDensity ((x - y) / (1 - p)) / (p * (1 - p))`
of the rescaled unpaired and center-paired densities; zero for `p` outside `(0, 1)`. -/
noncomputable def shapeDensity (p x : ℝ) : ℝ :=
  if p ∈ Set.Ioo (0 : ℝ) 1 then
    ∫ y : ℝ, unpairedDensity (y / p) * pairedDensity ((x - y) / (1 - p)) /
      (p * (1 - p))
  else 0

end WantedExt.Biology.ShapeConformationalRatioWanted

end

namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio

open MeasureTheory ProbabilityTheory Filter Topology
open WantedExt.Biology.ShapeConformationalRatioWanted
open Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore
open MathlibExt.Probability.Statistics.FisherInformation

theorem unpairedDensity_eq : unpairedDensity = exponentialPDFReal (1.46797 : ℝ) := rfl

theorem gev_pow_eq' {ξ t : ℝ} (hξ : 0 < ξ) (ht : 0 < t) :
    t ^ (-1 - 1 / ξ) = (t ^ (-(1 / ξ))) ^ (1 + ξ) := by
  rw [← gev_pow_eq hξ ht]; congr 1; ring

theorem pairedDensity_eq : pairedDensity = gev (0.762581 : ℝ) 0.0492536 0.0395857 := by
  funext x
  unfold pairedDensity gev gc
  dsimp only
  have e : (0.762581 : ℝ) / 0.0492536 * x + (1 - 0.762581 * 0.0395857 / 0.0492536) =
      1 + 0.762581 * ((x - 0.0395857) / 0.0492536) := by ring
  rw [e]
  split_ifs with h
  · rw [gev_pow_eq' (by norm_num) h]; ring
  · simp

theorem shapeDensity_eq_fam {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    shapeDensity q x = fam (1.46797 : ℝ) 0.762581 0.0492536 0.0395857 q x := by
  unfold shapeDensity fam Hq
  rw [ite_eq_left hq]
  have hq0 := hq.1
  have hq1 : 0 < 1 - q := by linarith [hq.2]
  have h := Measure.integral_comp_mul_left
    (fun y : ℝ => unpairedDensity (y / q) * pairedDensity ((x - y) / (1 - q)) / (q * (1 - q))) q
  have h2 : ∫ y : ℝ, unpairedDensity (y / q) * pairedDensity ((x - y) / (1 - q)) / (q * (1 - q)) =
      q * ∫ s : ℝ, unpairedDensity (q * s / q) * pairedDensity ((x - q * s) / (1 - q)) /
        (q * (1 - q)) := by
    rw [h, abs_of_pos (inv_pos.2 hq0), smul_eq_mul]; field_simp
  rw [h2, ← integral_const_mul]
  congr 1; funext s
  rw [pairedDensity_eq, unpairedDensity_eq, mul_div_cancel_left₀ _ hq0.ne']
  field_simp


theorem measurable_unpairedDensity : Measurable unpairedDensity :=
  measurable_exponentialPDFReal _

theorem unpairedDensity_nonneg (x : ℝ) : 0 ≤ unpairedDensity x :=
  exponentialPDFReal_nonneg (by norm_num) x

theorem measurable_pairedDensity : Measurable pairedDensity := by
  rw [pairedDensity_eq]; exact measurable_gev (by norm_num)

theorem pairedDensity_nonneg (x : ℝ) : 0 ≤ pairedDensity x := by
  rw [pairedDensity_eq]; exact gev_nonneg (by norm_num) x

theorem pairedDensity_le (x : ℝ) : pairedDensity x ≤ 25 / 0.0492536 := by
  rw [pairedDensity_eq]
  exact (le_abs_self _).trans (abs_gev_le (by norm_num) (by norm_num) (by norm_num) x)

theorem shape_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ X₂ : Ω → ℝ} {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (h₁ : HasLaw X₁ (lawOf volume (fun _ : ℝ => unpairedDensity) 0) P)
    (h₂ : HasLaw X₂ (lawOf volume (fun _ : ℝ => pairedDensity) 0) P)
    (hi : IndepFun X₁ X₂ P) :
    HasLaw (fun ω => p * X₁ ω + (1 - p) * X₂ ω) (lawOf volume shapeDensity p) P := by
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have h₁' := hasLaw_mul_left_withDensity measurable_unpairedDensity hp.1 h₁
  have h₂' := hasLaw_mul_left_withDensity measurable_pairedDensity hp1 h₂
  set a : ℝ → ℝ := fun y => unpairedDensity (y / p) / p with ha
  set b : ℝ → ℝ := fun y => pairedDensity (y / (1 - p)) / (1 - p) with hb
  have ham : Measurable a := (measurable_unpairedDensity.comp (measurable_id.div_const
      p)).div_const p
  have hbm : Measurable b := (measurable_pairedDensity.comp (measurable_id.div_const _)).div_const _
  have ha0 : ∀ y, 0 ≤ a y := fun y => div_nonneg (unpairedDensity_nonneg _) hp.1.le
  have hb0 : ∀ y, 0 ≤ b y := fun y => div_nonneg (pairedDensity_nonneg _) hp1.le
  have hai : Integrable a := integrable_of_hasLaw_withDensity (P := P) ham ha0 h₁'
  have hindep : IndepFun (fun ω => p * X₁ ω) (fun ω => (1 - p) * X₂ ω) P :=
    hi.comp (measurable_const_mul p) (measurable_const_mul (1 - p))
  have h := hasLaw_add_withDensity ham hbm h₁' h₂' hindep
  have hfun : (fun x => ∫⁻ y, ENNReal.ofReal (a y) * ENNReal.ofReal (b (x - y))) =
      fun x => ENNReal.ofReal (shapeDensity p x) := by
    funext x
    have hint : Integrable (fun y => a y * b (x - y)) := by
      refine Integrable.mono' (hai.mul_const (25 / 0.0492536 / (1 - p)))
        (by fun_prop) (Eventually.of_forall fun y => ?_)
      have hbb : b (x - y) ≤ 25 / 0.0492536 / (1 - p) := by
        simp only [hb]
        exact div_le_div_of_nonneg_right (pairedDensity_le _) hp1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ha0 y) (hb0 _))]
      exact mul_le_mul_of_nonneg_left hbb (ha0 y)
    have hnn : 0 ≤ᵐ[volume] fun y => a y * b (x - y) :=
      Eventually.of_forall fun y => mul_nonneg (ha0 y) (hb0 _)
    simp_rw [← ENNReal.ofReal_mul (ha0 _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, shapeDensity, ite_eq_left hp]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [ha, hb]
    field_simp
  unfold lawOf
  rw [hfun] at h
  exact h


theorem shapeDensity_nonneg (p x : ℝ) : 0 ≤ shapeDensity p x := by
  unfold shapeDensity
  split_ifs with hp
  · apply integral_nonneg
    intro y
    exact div_nonneg
      (mul_nonneg (unpairedDensity_nonneg _) (pairedDensity_nonneg _))
      (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))
  · exact le_rfl

theorem measurable_shapeDensity {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Measurable (shapeDensity p) := by
  have : shapeDensity p = fam (1.46797 : ℝ) 0.762581 0.0492536 0.0395857 p := by
    funext x; exact shapeDensity_eq_fam hp x
  rw [this]; exact measurable_fam (by norm_num) p

theorem isProbabilityMeasure_unpaired :
    IsProbabilityMeasure (lawOf volume (fun _ : ℝ => unpairedDensity) 0) := by
  refine ⟨?_⟩
  unfold lawOf
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_exponentialPDF_eq_one (r := (1.46797 : ℝ)) (by norm_num)

theorem isProbabilityMeasure_paired :
    IsProbabilityMeasure (lawOf volume (fun _ : ℝ => pairedDensity) 0) := by
  refine ⟨?_⟩
  unfold lawOf
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [pairedDensity_eq]
  have hi := integrable_gev (ξ := (0.762581 : ℝ)) (σ := 0.0492536) (μ := 0.0395857)
    (by norm_num) (by norm_num) (by norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (gev_nonneg (by norm_num))),
    integral_gev (by norm_num) (by norm_num) (by norm_num)]
  simp

theorem shapeLaw_isProbabilityMeasure {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (lawOf volume shapeDensity p) := by
  have := isProbabilityMeasure_unpaired
  have := isProbabilityMeasure_paired
  let P : Measure (ℝ × ℝ) :=
    (lawOf volume (fun _ : ℝ => unpairedDensity) 0).prod
      (lawOf volume (fun _ : ℝ => pairedDensity) 0)
  have hP : IsProbabilityMeasure P := inferInstance
  have h₁ : HasLaw (fun ω : ℝ × ℝ => ω.1) (lawOf volume (fun _ : ℝ => unpairedDensity) 0) P :=
    measurePreserving_fst.hasLaw
  have h₂ : HasLaw (fun ω : ℝ × ℝ => ω.2) (lawOf volume (fun _ : ℝ => pairedDensity) 0) P :=
    measurePreserving_snd.hasLaw
  have hi : IndepFun (fun ω : ℝ × ℝ => ω.1) (fun ω : ℝ × ℝ => ω.2) P :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have h := shape_hasLaw hp h₁ h₂ hi
  exact h.isProbabilityMeasure_iff.1 hP

theorem integrable_shapeDensity {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (shapeDensity p) := by
  have := shapeLaw_isProbabilityMeasure hp
  refine ⟨(measurable_shapeDensity hp).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (shapeDensity_nonneg p))]
  have h := measure_univ (μ := lawOf volume shapeDensity p)
  unfold lawOf at h
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [h]; exact ENNReal.one_lt_top

theorem integral_shapeDensity {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ x, shapeDensity p x = 1 := by
  have := shapeLaw_isProbabilityMeasure hp
  have h := measure_univ (μ := lawOf volume shapeDensity p)
  unfold lawOf at h
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_shapeDensity hp)
      (Eventually.of_forall (shapeDensity_nonneg p))] at h
  have := (ENNReal.ofReal_eq_one).1 h
  exact this

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio

end Shape

section Sample

/-! # Fisher information of independent samples -/


@[expose] public section

namespace WantedExt.Biology.ShapeConformationalRatioWanted

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Probability.Statistics.FisherInformation

noncomputable def information (p : ℝ) : ℝ := fisherInformation volume shapeDensity p

abbrev Sample (k ℓ : ℕ) := (Fin k → ℝ) × (Fin ℓ → ℝ)

noncomputable def sampleReference (k ℓ : ℕ) : Measure (Sample k ℓ) :=
  (Measure.pi fun _ : Fin k => (volume : Measure ℝ)).prod
    (Measure.pi fun _ : Fin ℓ => (volume : Measure ℝ))

/-- The product `(∏ i, shapeDensity p (x.1 i)) * ∏ j, shapeDensity (1 - p) (x.2 j)` over
`k + ℓ` reactivities: the first group (`k` positions) is unpaired in structure A, the
second (`ℓ` positions) is unpaired in structure B. -/
noncomputable def sampleDensity (k ℓ : ℕ) (p : ℝ) (x : Sample k ℓ) : ℝ :=
  (∏ i : Fin k, shapeDensity p (x.1 i)) *
    ∏ j : Fin ℓ, shapeDensity (1 - p) (x.2 j)

end WantedExt.Biology.ShapeConformationalRatioWanted

end

namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio

open MeasureTheory ProbabilityTheory Filter Topology
open WantedExt.Biology.ShapeConformationalRatioWanted
open Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore
open MathlibExt.Probability.Statistics.FisherInformation

/- The derivative in `q` of the single-coordinate density, at `q ∈ (0, 1)`. -/
theorem hasDerivAt_shapeDensity {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    HasDerivAt (fun q => shapeDensity q x)
      (fam' (1.46797 : ℝ) 0.762581 0.0492536 0.0395857 p x) p := by
  have h := (hasDerivAt_family (lam := (1.46797 : ℝ)) (ξ := 0.762581) (σ := 0.0492536)
    (μ := 0.0395857) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp.2 x).2
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hp.1 hp.2] with q hq
  exact shapeDensity_eq_fam hq x

theorem deriv_shapeDensity {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    deriv (fun q => shapeDensity q x) p =
      fam' (1.46797 : ℝ) 0.762581 0.0492536 0.0395857 p x :=
  (hasDerivAt_shapeDensity hp x).deriv

/- Where the density vanishes, so does its derivative. -/
theorem deriv_shapeDensity_eq_zero {p x : ℝ} (h : shapeDensity p x = 0) :
    deriv (fun q => shapeDensity q x) p = 0 := by
  have : IsLocalMin (fun q => shapeDensity q x) p :=
    Eventually.of_forall fun q => by simp only; rw [h]; exact shapeDensity_nonneg q x
  exact this.deriv_eq_zero

/- The score of the single-coordinate density. -/
noncomputable def score (p x : ℝ) : ℝ := deriv (fun q => shapeDensity q x) p / shapeDensity p x

theorem shapeDensity_mul_score (p x : ℝ) :
    shapeDensity p x * score p x = deriv (fun q => shapeDensity q x) p := by
  unfold score
  by_cases h : shapeDensity p x = 0
  · simp [h, deriv_shapeDensity_eq_zero h]
  · field_simp

theorem shapeDensity_mul_score_sq (p x : ℝ) :
    shapeDensity p x * score p x ^ 2 =
      deriv (fun q => shapeDensity q x) p ^ 2 / shapeDensity p x := by
  unfold score
  by_cases h : shapeDensity p x = 0
  · simp [h]
  · field_simp

theorem integrable_deriv_shapeDensity {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun x => deriv (fun q => shapeDensity q x) p) := by
  have h := (integrable_family_prod (lam := (1.46797 : ℝ)) (ξ := 0.762581) (σ := 0.0492536)
    (μ := 0.0395857) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hp.2).integral_prod_left
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [deriv_shapeDensity hp x]; rfl

theorem integral_deriv_shapeDensity {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ x, deriv (fun q => shapeDensity q x) p = 0 := by
  have h := integral_family_deriv (lam := (1.46797 : ℝ)) (ξ := 0.762581) (σ := 0.0492536)
    (μ := 0.0395857) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp.2
  simp_rw [deriv_shapeDensity hp]
  exact h

theorem integrable_fisher_shape {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun x => deriv (fun q => shapeDensity q x) p ^ 2 / shapeDensity p x) := by
  have h := integrable_fisher (lam := (1.46797 : ℝ)) (ξ := 0.762581) (σ := 0.0492536)
    (μ := 0.0395857) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp.2
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [deriv_shapeDensity hp x, shapeDensity_eq_fam hp x]

theorem block_data {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Block.Data (shapeDensity p) (score p) where
  int0 := integrable_shapeDensity hp
  one := integral_shapeDensity hp
  int1 := by
    simp_rw [shapeDensity_mul_score]; exact integrable_deriv_shapeDensity hp
  mean := by
    simp_rw [shapeDensity_mul_score]; exact integral_deriv_shapeDensity hp
  int2 := by
    simp_rw [shapeDensity_mul_score_sq]; exact integrable_fisher_shape hp

theorem integral_score_sq {p : ℝ} :
    ∫ y, shapeDensity p y * score p y ^ 2 = information p := by
  unfold information fisherInformation
  simp_rw [shapeDensity_mul_score_sq]


theorem prod_deriv_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (φ φ' : ι → ℝ)
    (h : ∏ i, φ i ≠ 0) :
    ∑ i, (∏ j ∈ Finset.univ.erase i, φ j) * φ' i = (∏ i, φ i) * ∑ i, φ' i / φ i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : φ i ≠ 0 := (Finset.prod_ne_zero_iff.1 h) i (Finset.mem_univ i)
  have e : (∏ j ∈ Finset.univ.erase i, φ j) * φ i = ∏ j, φ j := Finset.prod_erase_mul _ _
      (Finset.mem_univ i)
  rw [← e]; field_simp

theorem hasDerivAt_sampleDensity {k ℓ : ℕ} {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (x : Sample k ℓ) :
    HasDerivAt (fun q => sampleDensity k ℓ q x)
      ((∑ i : Fin k, (∏ j ∈ Finset.univ.erase i, shapeDensity p (x.1 j)) *
          deriv (fun q => shapeDensity q (x.1 i)) p) * ∏ j : Fin ℓ, shapeDensity (1 - p) (x.2 j) +
        (∏ i : Fin k, shapeDensity p (x.1 i)) *
          ∑ j : Fin ℓ, (∏ m ∈ Finset.univ.erase j, shapeDensity (1 - p) (x.2 m)) *
            (-deriv (fun q => shapeDensity q (x.2 j)) (1 - p))) p := by
  have hp' : (1 - p) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have h1 : HasDerivAt (fun q => ∏ i : Fin k, shapeDensity q (x.1 i))
      (∑ i : Fin k, (∏ j ∈ Finset.univ.erase i, shapeDensity p (x.1 j)) •
        deriv (fun q => shapeDensity q (x.1 i)) p) p :=
    HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun i q => shapeDensity q (x.1 i))
      (f' := fun i => deriv (fun q => shapeDensity q (x.1 i)) p)
      fun i _ => (hasDerivAt_shapeDensity hp (x.1 i)).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun q => ∏ j : Fin ℓ, shapeDensity (1 - q) (x.2 j))
      (∑ j : Fin ℓ, (∏ m ∈ Finset.univ.erase j, shapeDensity (1 - p) (x.2 m)) •
        (-deriv (fun q => shapeDensity q (x.2 j)) (1 - p))) p := by
    refine HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun j q => shapeDensity (1 - q) (x.2 j))
      (f' := fun j => -deriv (fun q => shapeDensity q (x.2 j)) (1 - p)) fun j _ => ?_
    have hd := (hasDerivAt_shapeDensity hp' (x.2 j)).differentiableAt.hasDerivAt
    have h3 : HasDerivAt (fun q => shapeDensity (1 - q) (x.2 j))
        (deriv (fun q => shapeDensity q (x.2 j)) (1 - p) * (-1)) p :=
      hd.comp p ((hasDerivAt_id p).const_sub 1)
    convert h3 using 1
    ring
  exact h1.mul h2


theorem sample_integrand {k ℓ : ℕ} {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (x : Sample k ℓ) :
    deriv (fun q => sampleDensity k ℓ q x) p ^ 2 / sampleDensity k ℓ p x =
      (∏ i : Fin k, shapeDensity p (x.1 i)) * (∏ j : Fin ℓ, shapeDensity (1 - p) (x.2 j)) *
        ((∑ i : Fin k, score p (x.1 i)) + ∑ j : Fin ℓ, -score (1 - p) (x.2 j)) ^ 2 := by
  rw [(hasDerivAt_sampleDensity hp x).deriv]
  unfold sampleDensity
  by_cases h1 : ∏ i : Fin k, shapeDensity p (x.1 i) = 0
  · simp [h1]
  by_cases h2 : ∏ j : Fin ℓ, shapeDensity (1 - p) (x.2 j) = 0
  · simp [h2]
  have e1 := prod_deriv_sum (fun i : Fin k => shapeDensity p (x.1 i))
    (fun i => deriv (fun q => shapeDensity q (x.1 i)) p) h1
  have e2 := prod_deriv_sum (fun j : Fin ℓ => shapeDensity (1 - p) (x.2 j))
    (fun j => -deriv (fun q => shapeDensity q (x.2 j)) (1 - p)) h2
  rw [e1, e2]
  have s1 : (∑ i : Fin k, deriv (fun q => shapeDensity q (x.1 i)) p / shapeDensity p (x.1 i)) =
      ∑ i : Fin k, score p (x.1 i) := rfl
  have s2 : (∑ j : Fin ℓ, -deriv (fun q => shapeDensity q (x.2 j)) (1 - p) /
      shapeDensity (1 - p) (x.2 j)) = ∑ j : Fin ℓ, -score (1 - p) (x.2 j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold score; rw [neg_div]
  rw [s1, s2, div_eq_iff (mul_ne_zero h1 h2)]
  ring


theorem fisherInformation_sample {k ℓ : ℕ} {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    fisherInformation (sampleReference k ℓ) (sampleDensity k ℓ) p =
      k * information p + ℓ * information (1 - p) := by
  have hp' : (1 - p) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have d1 := block_data hp
  have d2 : Block.Data (shapeDensity (1 - p)) (fun y => -score (1 - p) y) := (block_data hp').neg
  have c2 : ∫ y, shapeDensity (1 - p) y * (-score (1 - p) y) ^ 2 = information (1 - p) := by
    simp_rw [neg_sq]; exact integral_score_sq
  have c1 := integral_score_sq (p := p)
  unfold fisherInformation
  simp_rw [sample_integrand hp]
  obtain ⟨P1, hP1⟩ : ∃ P1 : (Fin k → ℝ) → ℝ, P1 = fun u => ∏ i, shapeDensity p (u i) := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ P2 : (Fin ℓ → ℝ) → ℝ, P2 = fun u => ∏ j, shapeDensity (1 - p) (u j) :=
    ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : (Fin k → ℝ) → ℝ, A = fun u => ∑ i, score p (u i) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : (Fin ℓ → ℝ) → ℝ, B = fun u => ∑ j, -score (1 - p) (u j) := ⟨_, rfl⟩
  have iP1 : Integrable P1 := by rw [hP1]; exact Block.integrable_P d1
  have iP2 : Integrable P2 := by rw [hP2]; exact Block.integrable_P d2
  have iPA : Integrable (fun u => P1 u * A u) := by
    rw [hP1, hA]; exact Block.integrable_PA d1
  have iPB : Integrable (fun u => P2 u * B u) := by
    rw [hP2, hB]; exact Block.integrable_PA d2
  have iPA2 : Integrable (fun u => P1 u * A u ^ 2) := by
    rw [hP1, hA]; exact Block.integrable_PA2 (n := k) d1
  have iPB2 : Integrable (fun u => P2 u * B u ^ 2) := by
    have h := Block.integrable_PA2 (n := ℓ) d2
    rw [hP2, hB]; exact h
  have e : (fun x : Sample k ℓ => (∏ i : Fin k, shapeDensity p (x.1 i)) *
        (∏ j : Fin ℓ, shapeDensity (1 - p) (x.2 j)) *
        ((∑ i : Fin k, score p (x.1 i)) + ∑ j : Fin ℓ, -score (1 - p) (x.2 j)) ^ 2) =
      fun x => (P1 x.1 * A x.1 ^ 2) * P2 x.2 + 2 * ((P1 x.1 * A x.1) * (P2 x.2 * B x.2)) +
        P1 x.1 * (P2 x.2 * B x.2 ^ 2) := by
    funext x; rw [hP1, hP2, hA, hB]; ring
  rw [e]
  have hv : sampleReference k ℓ =
      (volume : Measure (Fin k → ℝ)).prod (volume : Measure (Fin ℓ → ℝ)) := rfl
  rw [hv]
  have i1 := iPA2.mul_prod iP2
  have i2 := (iPA.mul_prod iPB).const_mul 2
  have i3 := iP1.mul_prod iPB2
  have i12 : Integrable (fun x : Sample k ℓ => (P1 x.1 * A x.1 ^ 2) * P2 x.2 +
      2 * ((P1 x.1 * A x.1) * (P2 x.2 * B x.2)))
      ((volume : Measure (Fin k → ℝ)).prod (volume : Measure (Fin ℓ → ℝ))) := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul]
  have q1 := integral_prod_mul (μ := (volume : Measure (Fin k → ℝ)))
    (ν := (volume : Measure (Fin ℓ → ℝ))) (fun u => P1 u * A u ^ 2) P2
  have q2 := integral_prod_mul (μ := (volume : Measure (Fin k → ℝ)))
    (ν := (volume : Measure (Fin ℓ → ℝ))) (fun u => P1 u * A u) (fun u => P2 u * B u)
  have q3 := integral_prod_mul (μ := (volume : Measure (Fin k → ℝ)))
    (ν := (volume : Measure (Fin ℓ → ℝ))) P1 (fun u => P2 u * B u ^ 2)
  rw [q1, q2, q3]
  have m1 : ∫ u, P1 u * A u ^ 2 = k * information p := by
    have := Block.integral_PA2 (n := k) d1
    rw [hP1, hA]
    simpa [c1] using this
  have m2 : ∫ u, P2 u * B u ^ 2 = ℓ * information (1 - p) := by
    have := Block.integral_PA2 (n := ℓ) d2
    rw [hP2, hB]
    simpa [integral_score_sq] using this
  have m3 : ∫ u, P1 u * A u = 0 := by rw [hP1, hA]; exact Block.integral_PA (n := k) d1
  have m4 : ∫ u, P2 u * B u = 0 := by rw [hP2, hB]; exact Block.integral_PA (n := ℓ) d2
  have n1 : ∫ u, P1 u = 1 := by rw [hP1]; exact Block.integral_P (n := k) d1
  have n2 : ∫ u, P2 u = 1 := by rw [hP2]; exact Block.integral_P (n := ℓ) d2
  rw [m1, m2, m3, m4, n1, n2]
  ring

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio

end Sample

section Estimator

/-! # Estimator bounds -/


@[expose] public section

namespace WantedExt.Biology.ShapeConformationalRatioWanted

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Probability.Statistics.FisherInformation

/-- Local unbiasedness and the regularity conditions of `cramerRao_general`. -/
def RegularEstimator (k ℓ : ℕ) (p : ℝ) (T : Sample k ℓ → ℝ) : Prop :=
  Measurable (sampleDensity k ℓ p) ∧
  (∀ᶠ q in 𝓝 p, ∫ x, sampleDensity k ℓ q x ∂sampleReference k ℓ = 1) ∧
  AEStronglyMeasurable (fun x => deriv (fun q => sampleDensity k ℓ q x) p)
    (sampleReference k ℓ) ∧
  Integrable (fun x => deriv (fun q => sampleDensity k ℓ q x) p ^ 2 /
    sampleDensity k ℓ p x) (sampleReference k ℓ) ∧
  AEStronglyMeasurable T (sampleReference k ℓ) ∧
  Integrable (fun x => T x ^ 2 * sampleDensity k ℓ p x) (sampleReference k ℓ) ∧
  (∀ᶠ q in 𝓝 p, ∫ x, T x * sampleDensity k ℓ q x ∂sampleReference k ℓ = q) ∧
  HasDerivAt (fun q => ∫ x, sampleDensity k ℓ q x ∂sampleReference k ℓ)
    (∫ x, deriv (fun q => sampleDensity k ℓ q x) p ∂sampleReference k ℓ) p ∧
  HasDerivAt (fun q => ∫ x, T x * sampleDensity k ℓ q x ∂sampleReference k ℓ)
    (∫ x, T x * deriv (fun q => sampleDensity k ℓ q x) p ∂sampleReference k ℓ) p

theorem sampleDensity_nonneg (k ℓ : ℕ) (p : ℝ) (x : Sample k ℓ) :
    0 ≤ sampleDensity k ℓ p x := by
  exact mul_nonneg (Finset.prod_nonneg fun i _ =>
      Domains.Biology.ComputationalBiology.ShapeConformationalRatio.shapeDensity_nonneg _ _)
    (Finset.prod_nonneg fun j _ =>
      Domains.Biology.ComputationalBiology.ShapeConformationalRatio.shapeDensity_nonneg _ _)

theorem cramerRao_sample (k ℓ : ℕ) (p : ℝ) (T : Sample k ℓ → ℝ)
    (h : RegularEstimator k ℓ p T) :
    1 / fisherInformation (sampleReference k ℓ) (sampleDensity k ℓ) p ≤
      ∫ x, (T x - p) ^ 2 * sampleDensity k ℓ p x ∂sampleReference k ℓ := by
  rcases h with ⟨_, hnorm, hs, hI, hT, hT2, hunbiased, hnorm', hT'⟩
  simpa using cramerRao_general (g := fun q : ℝ => q)
    (sampleDensity_nonneg k ℓ) hnorm hs hI hT hT2 hunbiased hnorm' hT'

end WantedExt.Biology.ShapeConformationalRatioWanted

end

namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio

open MeasureTheory ProbabilityTheory Filter Topology
open WantedExt.Biology.ShapeConformationalRatioWanted
open MathlibExt.Probability.Statistics.FisherInformation

theorem one_div_le_of_le {S C V : ℝ} (hV : 0 ≤ V) (hSC : S ≤ C) (h : 1 ≤ S * V) :
    1 / C ≤ V := by
  have hC : 0 < C := by
    by_contra hC
    push Not at hC
    nlinarith [mul_nonneg (sub_nonneg.2 hSC) hV]
  rw [div_le_iff₀ hC]
  nlinarith [mul_nonneg (sub_nonneg.2 hSC) hV]

theorem information_nonneg (p : ℝ) : 0 ≤ information p :=
  integral_nonneg fun x => div_nonneg (sq_nonneg _) (shapeDensity_nonneg p x)

theorem integral_lawOf' {k ℓ : ℕ} {p : ℝ} (hm : Measurable (sampleDensity k ℓ p)) (f : Sample k ℓ →
    ℝ) :
    ∫ x, f x ∂lawOf (sampleReference k ℓ) (sampleDensity k ℓ) p =
      ∫ x, sampleDensity k ℓ p x * f x ∂sampleReference k ℓ := by
  rw [lawOf, integral_withDensity_eq_integral_toReal_smul
    (f := fun x => ENNReal.ofReal (sampleDensity k ℓ p x)) hm.ennreal_ofReal
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  congr 1; funext x
  rw [ENNReal.toReal_ofReal (sampleDensity_nonneg k ℓ p x), smul_eq_mul]

theorem variance_eq {k ℓ : ℕ} {p : ℝ} {T : Sample k ℓ → ℝ} (hreg : RegularEstimator k ℓ p T) :
    variance T (lawOf (sampleReference k ℓ) (sampleDensity k ℓ) p) =
      ∫ x, (T x - p) ^ 2 * sampleDensity k ℓ p x ∂sampleReference k ℓ := by
  rcases hreg with ⟨hm, _, _, _, hT, _, hunb, _, _⟩
  have hac : lawOf (sampleReference k ℓ) (sampleDensity k ℓ) p ≪ sampleReference k ℓ :=
    withDensity_absolutelyContinuous _ _
  have hTm : AEMeasurable T (lawOf (sampleReference k ℓ) (sampleDensity k ℓ) p) :=
    hT.aemeasurable.mono_ac hac
  rw [variance_eq_integral hTm, integral_lawOf' hm]
  have hmean : (lawOf (sampleReference k ℓ) (sampleDensity k ℓ) p)[T] = p := by
    rw [integral_lawOf' hm]
    have := hunb.self_of_nhds
    simpa [mul_comm] using this
  rw [hmean]
  congr 1; funext x; ring


theorem estimator_bounds {k ℓ : ℕ} {p : ℝ} {T : Sample k ℓ → ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hreg : RegularEstimator k ℓ p T) (hI : information (1 / 2) ≤ 2.155) :
    let V := variance T (lawOf (sampleReference k ℓ) (sampleDensity k ℓ) p)
    V = (∫ x, (T x - p) ^ 2 * sampleDensity k ℓ p x ∂sampleReference k ℓ) ∧
    1 / ((k : ℝ) * information p + (ℓ : ℝ) * information (1 - p)) ≤ V ∧
    1 / ((k + ℓ : ℕ) * max (information p) (information (1 - p))) ≤ V ∧
    (p = 1 / 2 →
      1 / ((k + ℓ : ℕ) * information (1 / 2)) ≤ V ∧
      1 / (2.155 * (k + ℓ : ℕ)) ≤ V ∧
      (information (1 / 2) ≤ 2.15 → 1 / (2.15 * (k + ℓ : ℕ)) ≤ V)) := by
  intro V
  have hV : V = ∫ x, (T x - p) ^ 2 * sampleDensity k ℓ p x ∂sampleReference k ℓ :=
    variance_eq hreg
  have hV0 : 0 ≤ V := by
    rw [hV]; exact integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sampleDensity_nonneg k ℓ p x)
  have key : 1 ≤ fisherInformation (sampleReference k ℓ) (sampleDensity k ℓ) p * V := by
    obtain ⟨_, hnorm, hs, hI', hT, hT2, hunb, hnorm', hT'⟩ := hreg
    have := sq_deriv_le_fisherInformation_mul (g := fun q : ℝ => q) (sampleDensity_nonneg k ℓ)
      hnorm hs hI' hT hT2 hunb hnorm' hT'
    rw [hV]
    simpa using this
  have hS := fisherInformation_sample (k := k) (ℓ := ℓ) hp
  rw [hS] at key
  have hIp := information_nonneg p
  have hIp' := information_nonneg (1 - p)
  refine ⟨hV, one_div_le_of_le hV0 le_rfl key, ?_, ?_⟩
  · refine one_div_le_of_le hV0 ?_ key
    push_cast
    have h1 : (k : ℝ) * information p ≤ k * max (information p) (information (1 - p)) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg k)
    have h2 : (ℓ : ℝ) * information (1 - p) ≤ ℓ * max (information p) (information (1 - p)) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg ℓ)
    linarith
  · intro hp2
    subst hp2
    have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [e] at key
    have key' : 1 ≤ ((k + ℓ : ℕ) : ℝ) * information (1 / 2) * V := by
      push_cast; linarith
    have hn : (0 : ℝ) ≤ ((k + ℓ : ℕ) : ℝ) := Nat.cast_nonneg _
    refine ⟨one_div_le_of_le hV0 le_rfl key', ?_, ?_⟩
    · refine one_div_le_of_le hV0 ?_ key'
      rw [mul_comm (2.155 : ℝ)]
      exact mul_le_mul_of_nonneg_left hI hn
    · intro h215
      refine one_div_le_of_le hV0 ?_ key'
      rw [mul_comm (2.15 : ℝ)]
      exact mul_le_mul_of_nonneg_left h215 hn


theorem deriv_sq_div_eq_deriv_log_sq_mul (F : ℝ → ℝ) (hF0 : ∀ q, 0 ≤ F q) (p : ℝ) :
    deriv F p ^ 2 / F p = deriv (fun q => Real.log (F q)) p ^ 2 * F p := by
  rcases (hF0 p).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  by_cases hd : DifferentiableAt ℝ F p
  · have hlog : HasDerivAt (fun q => Real.log (F q)) (deriv F p / F p) p :=
      hd.hasDerivAt.log hpos.ne'
    rw [hlog.deriv]
    field_simp
  · rw [deriv_zero_of_not_differentiableAt hd]
    by_cases hder : deriv (fun q => Real.log (F q)) p = 0
    · rw [hder]; simp
    · exfalso
      apply hd
      have hd2 : DifferentiableAt ℝ (fun q => Real.log (F q)) p :=
        differentiableAt_of_deriv_ne_zero hder
      have hderiv := hd2.hasDerivAt
      have hne : ∀ᶠ q in 𝓝[≠] p, Real.log (F q) ≠ 0 := by
        by_cases hlp : Real.log (F p) = 0
        · have := hderiv.eventually_ne (c := 0) hder
          exact this
        · have hcont := hd2.continuousAt
          have : ∀ᶠ q in 𝓝 p, Real.log (F q) ≠ 0 :=
            hcont.eventually_ne hlp
          exact eventually_nhdsWithin_of_eventually_nhds this
      have hev : ∀ᶠ q in 𝓝 p, 0 < F q := by
        have hpos' : ∀ᶠ q in 𝓝[≠] p, 0 < F q := by
          filter_upwards [hne] with q hq
          rcases (hF0 q).eq_or_lt with h | h
          · exfalso; apply hq; rw [← h]; simp
          · exact h
        filter_upwards [eventually_nhdsWithin_iff.1 hpos'] with q hq
        by_cases hqp : q = p
        · rw [hqp]; exact hpos
        · exact hq hqp
      have heq : (fun q => Real.exp (Real.log (F q))) =ᶠ[𝓝 p] F := by
        filter_upwards [hev] with q hq
        exact Real.exp_log hq
      exact (hd2.exp).congr_of_eventuallyEq heq.symm



/- Second conjunct of the Fisher-information bound: the information is the expected squared
log-score. -/
theorem information_eq (p : ℝ) :
    information p = ∫ x : ℝ,
      deriv (fun q => Real.log (shapeDensity q x)) p ^ 2 * shapeDensity p x := by
  unfold information fisherInformation
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact deriv_sq_div_eq_deriv_log_sq_mul (fun q => shapeDensity q x)
    (fun q => shapeDensity_nonneg q x) p

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio

end Estimator

section Half

/-! # The mixture density at `p = 1/2`

With `W = 2x`, the density is `2 A(W)` where `A = w ∗ g` is the convolution of the exponential
density with the GEV density, and the `p`-derivative is `4 Ψ'(W)` for `Ψ = W A - 2 B`,
`B = (s w) ∗ g`.
-/


open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Half

open Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore
open Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Conv
open WantedExt.Biology.ShapeConformationalRatioWanted

/- The exponential rate. -/
abbrev lam0 : ℝ := 1.46797
/- The GEV shape. -/
abbrev xi0 : ℝ := 0.762581
/- The GEV scale. -/
abbrev sg0 : ℝ := 0.0492536
/- The GEV location. -/
abbrev mu0 : ℝ := 0.0395857

/- The GEV density. -/
def gg (x : ℝ) : ℝ := gev xi0 sg0 mu0 x
/- Its derivative. -/
def gg' (x : ℝ) : ℝ := gev' xi0 sg0 mu0 x

/- `A = w ∗ g`. -/
def Aw (W : ℝ) : ℝ := cv0 lam0 gg W
/- `B = (s w) ∗ g`. -/
def Bw (W : ℝ) : ℝ := cv1 lam0 gg W
/- The GEV distribution function. -/
def Gc (W : ℝ) : ℝ := gcdf xi0 (xi0 / sg0 * W + (1 - xi0 * mu0 / sg0))
/- The distribution function of the half-sum (in the variable `W = 2x`). -/
def Pw (W : ℝ) : ℝ := Gc W - Aw W / lam0
/- `Ψ = W A - 2 B`. -/
def Psi (W : ℝ) : ℝ := W * Aw W - 2 * Bw W
/- The derivative of `Ψ`. -/
def Psi' (W : ℝ) : ℝ := lam0 * W * gg W - (1 + lam0 * W) * Aw W + 2 * lam0 * Bw W

theorem hasDerivAt_gcdf {ξ : ℝ} (hξ : 0 < ξ) (t : ℝ) :
    HasDerivAt (gcdf ξ) ((1 / ξ) * gc ξ t) t := by
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := 0) (f := gcdf ξ) (g := fun t => (1 / ξ) * gc ξ t)
    ?_ ?_ ?_ t
  · intro y hy
    rcases lt_or_gt_of_ne hy with h | h
    · have : gcdf ξ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds h] with u hu
        simp [gcdf, not_lt.2 (le_of_lt hu)]
      rw [gc_of_nonpos ξ h.le, mul_zero]
      exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq this
    · exact hasDerivAt_gcdf_pos hξ h
  · exact continuousAt_zero_of_tendsto (by simp [gcdf]) (fun t ht => by simp [gcdf, not_lt.2 ht])
      (tendsto_gcdf_nhdsGT hξ)
  · exact continuousAt_const.mul (hasDerivAt_gc hξ 0).continuousAt

theorem hasDerivAt_gg (x : ℝ) : HasDerivAt gg (gg' x) x := hasDerivAt_gev (by norm_num) x

theorem abs_gg_le (x : ℝ) : |gg x| ≤ 25 / sg0 :=
  abs_gev_le (by norm_num) (by norm_num) (by norm_num) x

theorem abs_gg'_le (x : ℝ) :
    |gg' x| ≤ 1 / sg0 * (xi0 / sg0) * (25 * ((1 / xi0) + (1 + 1 / xi0))) :=
  abs_gev'_le (by norm_num) (by norm_num) (by norm_num) x


theorem hasDerivAt_Gc (W : ℝ) : HasDerivAt Gc (gg W) W := by
  have h := hasDerivAt_gcdf (ξ := xi0) (by norm_num) (xi0 / sg0 * W + (1 - xi0 * mu0 / sg0))
  have hin : HasDerivAt (fun W : ℝ => xi0 / sg0 * W + (1 - xi0 * mu0 / sg0)) (xi0 / sg0) W :=
    (((hasDerivAt_id' W).const_mul (xi0 / sg0)).add_const _).congr_deriv (by ring)
  have := h.comp W hin
  have e : 1 / xi0 * gc xi0 (xi0 / sg0 * W + (1 - xi0 * mu0 / sg0)) * (xi0 / sg0) =
      1 / sg0 * gc xi0 (xi0 / sg0 * W + (1 - xi0 * mu0 / sg0)) := by field_simp
  exact this.congr_deriv e

theorem hasDerivAt_Aw (W : ℝ) : HasDerivAt Aw (lam0 * (gg W - Aw W)) W := by
  have h := hasDerivAt_cv0 (lam := lam0) (k := gg) (k' := gg') (C := 25 / sg0)
    (C' := 1 / sg0 * (xi0 / sg0) * (25 * ((1 / xi0) + (1 + 1 / xi0)))) (by norm_num)
    hasDerivAt_gg abs_gg_le abs_gg'_le W
  rw [cv0_deriv_eq (by norm_num) hasDerivAt_gg abs_gg_le abs_gg'_le W] at h
  unfold Aw
  convert h using 1; ring

theorem hasDerivAt_Bw (W : ℝ) : HasDerivAt Bw (Aw W - lam0 * Bw W) W := by
  have h := hasDerivAt_cv1 (lam := lam0) (k := gg) (k' := gg') (C := 25 / sg0)
    (C' := 1 / sg0 * (xi0 / sg0) * (25 * ((1 / xi0) + (1 + 1 / xi0)))) (by norm_num)
    hasDerivAt_gg abs_gg_le abs_gg'_le W
  rw [cv1_deriv_eq (by norm_num) hasDerivAt_gg abs_gg_le abs_gg'_le W] at h
  exact h

theorem hasDerivAt_Pw (W : ℝ) : HasDerivAt Pw (Aw W) W := by
  have h := (hasDerivAt_Gc W).sub ((hasDerivAt_Aw W).div_const lam0)
  unfold Pw
  convert h using 1
  field_simp; ring

theorem hasDerivAt_Psi (W : ℝ) : HasDerivAt Psi (Psi' W) W := by
  have h := ((hasDerivAt_id' W).mul (hasDerivAt_Aw W)).sub ((hasDerivAt_Bw W).const_mul 2)
  unfold Psi Psi'
  convert h using 1
  ring


theorem half_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem shapeDensity_half (x : ℝ) : shapeDensity (1 / 2) x = 2 * Aw (2 * x) := by
  rw [shapeDensity_eq_fam half_mem x]
  unfold fam Hq Aw cv0 gg
  rw [← integral_const_mul]
  congr 1; funext s
  have e : (x - 1 / 2 * s) / (1 - 1 / 2) = 2 * x - s := by ring
  rw [e]; ring

theorem deriv_shapeDensity_half (x : ℝ) :
    deriv (fun q => shapeDensity q x) (1 / 2) = 4 * Psi' (2 * x) := by
  rw [deriv_shapeDensity half_mem x]
  set W := 2 * x with hW
  have hgg'm : Measurable gg' := by
    have e : gg' = deriv gg := funext fun x => (hasDerivAt_gg x).deriv.symm
    rw [e]; exact measurable_deriv gg
  have i0 := integrable_cv0 (lam := lam0) (k := gg) (C := 25 / sg0) (by norm_num)
    (measurable_of_hasDerivAt hasDerivAt_gg) abs_gg_le W
  have i1 := integrable_cv0 (lam := lam0) (k := gg') (C := 1 / sg0 * (xi0 / sg0) *
    (25 * ((1 / xi0) + (1 + 1 / xi0)))) (by norm_num)
    hgg'm abs_gg'_le W
  have i2 := integrable_cv1 (lam := lam0) (k := gg') (C := 1 / sg0 * (xi0 / sg0) *
    (25 * ((1 / xi0) + (1 + 1 / xi0)))) (by norm_num)
    hgg'm abs_gg'_le W
  have key : fam' lam0 xi0 sg0 mu0 (1 / 2) x =
      4 * (W * cv0 lam0 gg' W - 2 * cv1 lam0 gg' W + cv0 lam0 gg W) := by
    unfold fam' Hq' cv0 cv1 gg gg'
    have e : ∀ s : ℝ, exponentialPDFReal lam0 s *
        ((gev' xi0 sg0 mu0 ((x - 1 / 2 * s) / (1 - 1 / 2)) *
          ((x - 1 / 2 * s) / (1 - 1 / 2) - s) + gev xi0 sg0 mu0 ((x - 1 / 2 * s) / (1 - 1 / 2))) /
          (1 - 1 / 2) ^ 2) =
        4 * (W * (exponentialPDFReal lam0 s * gev' xi0 sg0 mu0 (W - s)) -
          2 * (exponentialPDFReal lam0 s * (s * gev' xi0 sg0 mu0 (W - s))) +
          exponentialPDFReal lam0 s * gev xi0 sg0 mu0 (W - s)) := fun s => by
      have e1 : (x - 1 / 2 * s) / (1 - 1 / 2) = W - s := by rw [hW]; ring
      rw [e1]; ring
    simp_rw [e]
    rw [integral_const_mul]
    congr 1
    have h0 : Integrable (fun s => exponentialPDFReal lam0 s * gev xi0 sg0 mu0 (W - s)) := i0
    have h1 : Integrable (fun s => exponentialPDFReal lam0 s * gev' xi0 sg0 mu0 (W - s)) := i1
    have h2 : Integrable (fun s => exponentialPDFReal lam0 s * (s * gev' xi0 sg0 mu0 (W - s))) := i2
    have h1' : Integrable (fun s => W * (exponentialPDFReal lam0 s * gev' xi0 sg0 mu0 (W - s))) :=
      h1.const_mul W
    have h2' : Integrable (fun s => 2 * (exponentialPDFReal lam0 s *
        (s * gev' xi0 sg0 mu0 (W - s)))) := h2.const_mul 2
    have h12 : Integrable (fun s => W * (exponentialPDFReal lam0 s * gev' xi0 sg0 mu0 (W - s)) -
        2 * (exponentialPDFReal lam0 s * (s * gev' xi0 sg0 mu0 (W - s)))) := h1'.sub h2'
    rw [integral_add h12 h0, integral_sub h1' h2', integral_const_mul, integral_const_mul]
  rw [key, cv0_deriv_eq (by norm_num) hasDerivAt_gg abs_gg_le abs_gg'_le W,
    cv1_deriv_eq (by norm_num) hasDerivAt_gg abs_gg_le abs_gg'_le W]
  unfold Psi' Aw Bw
  ring

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Half

end

end Half

section YMap

/-! # The `y`-coordinate of the GEV core

If `y = t ^ (-1/ξ)` (the exponential variable behind the GEV), then `t = y ^ (-ξ)` and
`g (u y) * u' y = - exp (-y)`.  Panel integrals of `e^{λ W} g` become integrals of a convex
function of `y`.
-/


open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Half

open Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore
open Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Conv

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

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Half

end

end YMap

section Panel

/-! # Panel recursion for `A` and `B` -/


open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Half

open Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore
open Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Conv

/- `t = y ^ (-ξ)`. -/
def tf (y : ℝ) : ℝ := y ^ (-xi0)

theorem tf_pos {y : ℝ} (hy : 0 < y) : 0 < tf y := Real.rpow_pos_of_pos hy _

theorem tf_anti {y z : ℝ} (hy : 0 < y) (hyz : y ≤ z) : tf z ≤ tf y := by
  unfold tf
  exact Real.rpow_le_rpow_of_nonpos hy hyz (by norm_num)

theorem uf_eq (y : ℝ) : uf y = mu0 + sg0 / xi0 * (tf y - 1) := rfl

theorem uf_anti {y z : ℝ} (hy : 0 < y) (hyz : y ≤ z) : uf z ≤ uf y := by
  rw [uf_eq, uf_eq]
  have := tf_anti hy hyz
  have h : 0 ≤ sg0 / xi0 := by norm_num
  nlinarith

theorem uf_strictAnti {y z : ℝ} (hy : 0 < y) (hyz : y < z) : uf z < uf y := by
  rw [uf_eq, uf_eq]
  have : tf z < tf y := by
    unfold tf
    exact Real.rpow_lt_rpow_of_neg hy hyz (by norm_num)
  have h : 0 < sg0 / xi0 := by norm_num
  nlinarith

theorem continuousOn_uf : ContinuousOn uf (Set.Ioi 0) := fun _y hy =>
  (hasDerivAt_uf hy).continuousAt.continuousWithinAt

/- Every value strictly inside a panel comes from a `y` in the panel. -/
theorem exists_y_of_mem {yb ya v : ℝ} (hyb : 0 < yb) (hba : yb ≤ ya) (hv1 : uf ya ≤ v)
    (hv2 : v ≤ uf yb) : ∃ y ∈ Set.Icc yb ya, uf y = v := by
  have hc : ContinuousOn uf (Set.Icc yb ya) :=
    continuousOn_uf.mono (fun y hy => lt_of_lt_of_le hyb hy.1)
  have := intermediate_value_Icc' hba hc
  exact this ⟨hv1, hv2⟩

theorem gg_uf_eq_t {y : ℝ} (hy : 0 < y) : gg (uf y) = y * Real.exp (-y) / (sg0 * tf y) := by
  rw [gg_uf hy]
  have : y ^ (1 + xi0) = y / tf y := by
    unfold tf
    rw [Real.rpow_neg hy.le, Real.rpow_add hy, Real.rpow_one]
    field_simp
  rw [this]
  have := tf_pos hy
  field_simp

theorem gg_uf_bounds {yb ya y : ℝ} (hyb : 0 < yb) (hy1 : yb ≤ y) (hy2 : y ≤ ya) :
    yb * Real.exp (-ya) / (sg0 * tf yb) ≤ gg (uf y) ∧
      gg (uf y) ≤ ya * Real.exp (-yb) / (sg0 * tf ya) := by
  have hy : 0 < y := lt_of_lt_of_le hyb hy1
  have hya : 0 < ya := lt_of_lt_of_le hy hy2
  rw [gg_uf_eq_t hy]
  have e1 : Real.exp (-ya) ≤ Real.exp (-y) := Real.exp_le_exp.2 (by linarith)
  have e2 : Real.exp (-y) ≤ Real.exp (-yb) := Real.exp_le_exp.2 (by linarith)
  have t1 : tf ya ≤ tf y := tf_anti hy hy2
  have t2 : tf y ≤ tf yb := tf_anti hyb hy1
  have p1 := tf_pos hyb
  have p2 := tf_pos hy
  have p3 := tf_pos hya
  have hσ : (0 : ℝ) < sg0 := by norm_num
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : yb * Real.exp (-ya) ≤ y * Real.exp (-y) :=
      mul_le_mul hy1 e1 (Real.exp_pos _).le hy.le
    have h2 : 0 ≤ yb * Real.exp (-ya) := by positivity
    calc yb * Real.exp (-ya) * (sg0 * tf y) ≤ yb * Real.exp (-ya) * (sg0 * tf yb) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t2 hσ.le) h2
      _ ≤ y * Real.exp (-y) * (sg0 * tf yb) := by
          exact mul_le_mul_of_nonneg_right this (by positivity)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : y * Real.exp (-y) ≤ ya * Real.exp (-yb) :=
      mul_le_mul hy2 e2 (Real.exp_pos _).le hya.le
    calc y * Real.exp (-y) * (sg0 * tf ya) ≤ ya * Real.exp (-yb) * (sg0 * tf ya) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ ya * Real.exp (-yb) * (sg0 * tf y) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t1 hσ.le) (by positivity)


theorem gg'_uf {y : ℝ} (hy : 0 < y) :
    gg' (uf y) = gg (uf y) * (y - 1 - xi0) / (sg0 * tf y) := by
  have h1 := (hasDerivAt_gg (uf y)).comp y (hasDerivAt_uf hy)
  have h2 : HasDerivAt (fun z : ℝ => z ^ (1 + xi0) * Real.exp (-z) / sg0)
      (((1 + xi0) * y ^ (1 + xi0 - 1) * Real.exp (-y) + y ^ (1 + xi0) * (-Real.exp (-y))) / sg0)
      y := by
    have a := (Real.hasDerivAt_rpow_const (x := y) (p := 1 + xi0) (Or.inl hy.ne'))
    have b := (hasDerivAt_id y).neg.exp
    exact ((a.mul b).div_const sg0).congr_deriv (by simp)
  have h3 : HasDerivAt (gg ∘ uf) (((1 + xi0) * y ^ (1 + xi0 - 1) * Real.exp (-y) +
      y ^ (1 + xi0) * (-Real.exp (-y))) / sg0) y := by
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hy] with z hz
    exact gg_uf hz
  have h4 := h1.unique h3
  have p1 : y ^ (1 + xi0 - 1) = 1 / tf y := by
    unfold tf
    rw [add_sub_cancel_left, Real.rpow_neg hy.le]; simp
  have p2 : y ^ (-xi0 - 1) = tf y / y := by
    unfold tf
    rw [Real.rpow_sub hy, Real.rpow_one]
  have p3 : y ^ (1 + xi0) = y / tf y := by
    unfold tf
    rw [Real.rpow_neg hy.le, Real.rpow_add hy, Real.rpow_one]
    field_simp
  have hT := tf_pos hy
  rw [p2] at h4
  rw [p1, p3] at h4
  have hσ : (sg0 : ℝ) ≠ 0 := by norm_num
  rw [gg_uf_eq_t hy]
  field_simp at h4 ⊢
  nlinarith [h4]


theorem continuous_gg : Continuous gg := continuous_iff_continuousAt.2 fun x =>
  (hasDerivAt_gg x).continuousAt

theorem gg_nonneg (x : ℝ) : 0 ≤ gg x := gev_nonneg (by norm_num) x

theorem Aw_nonneg (W : ℝ) : 0 ≤ Aw W := by
  unfold Aw cv0
  exact integral_nonneg fun s => mul_nonneg (exponentialPDFReal_nonneg' (by norm_num) s)
    (gg_nonneg _)

theorem Bw_nonneg (W : ℝ) : 0 ≤ Bw W := by
  unfold Bw cv1
  refine integral_nonneg fun s => ?_
  by_cases hs : 0 ≤ s
  · exact mul_nonneg (exponentialPDFReal_nonneg' (by norm_num) s) (mul_nonneg hs (gg_nonneg _))
  · have : exponentialPDFReal lam0 s = 0 := by
      rw [exponentialPDFReal_eq, ite_eq_right hs]
    simp only [this, zero_mul]
    exact le_rfl

theorem continuous_Aw : Continuous Aw :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_Aw x).continuousAt

theorem continuous_Bw : Continuous Bw :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_Bw x).continuousAt

theorem Aw_split {a τ : ℝ} (hτ : 0 ≤ τ) :
    Aw (a + τ) = (∫ s in (0 : ℝ)..τ, lam0 * Real.exp (-(lam0 * s)) * gg (a + τ - s)) +
      Real.exp (-(lam0 * τ)) * Aw a :=
  cv0_split (by norm_num) (measurable_of_hasDerivAt hasDerivAt_gg) abs_gg_le hτ

theorem Bw_split {a τ : ℝ} (hτ : 0 ≤ τ) :
    Bw (a + τ) = (∫ s in (0 : ℝ)..τ, lam0 * Real.exp (-(lam0 * s)) * (s * gg (a + τ - s))) +
      Real.exp (-(lam0 * τ)) * (Bw a + τ * Aw a) :=
  cv1_split (by norm_num) (measurable_of_hasDerivAt hasDerivAt_gg) abs_gg_le hτ

/- Bounds for `A` over a panel from bounds on `g`. -/
theorem Aw_split_bounds {a τ glo ghi : ℝ} (hτ : 0 ≤ τ)
    (hb : ∀ v, a ≤ v → v ≤ a + τ → glo ≤ gg v ∧ gg v ≤ ghi) :
    glo * (1 - Real.exp (-(lam0 * τ))) ≤ Aw (a + τ) - Real.exp (-(lam0 * τ)) * Aw a ∧
      Aw (a + τ) - Real.exp (-(lam0 * τ)) * Aw a ≤ ghi * (1 - Real.exp (-(lam0 * τ))) := by
  have h := panel0_bounds (lam := lam0) (by norm_num) continuous_gg hτ hb
  rw [Aw_split hτ]
  constructor <;> linarith [h.1, h.2]

theorem E1_le {τ : ℝ} (hτ : 0 ≤ τ) :
    (1 - Real.exp (-(lam0 * τ)) * (1 + lam0 * τ)) / lam0 ≤ lam0 * τ ^ 2 / 2 := by
  rw [← integral_exp_mul_panel (by norm_num : (0 : ℝ) < lam0)]
  have h : ∫ s in (0 : ℝ)..τ, lam0 * s = lam0 * τ ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul]; simp [integral_id]; ring
  rw [← h]
  refine intervalIntegral.integral_mono_on hτ (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop) fun s hs => ?_
  have : Real.exp (-(lam0 * s)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by have : (0 : ℝ) ≤ lam0 * s := mul_nonneg (by norm_num) hs.1; linarith)
  have hs0 := hs.1
  nlinarith [mul_nonneg hs0 (by norm_num : (0 : ℝ) ≤ lam0)]

theorem Bw_split_bounds {a τ glo ghi : ℝ} (hτ : 0 ≤ τ)
    (hb : ∀ v, a ≤ v → v ≤ a + τ → glo ≤ gg v ∧ gg v ≤ ghi) :
    glo * ((1 - Real.exp (-(lam0 * τ)) * (1 + lam0 * τ)) / lam0) ≤
        Bw (a + τ) - Real.exp (-(lam0 * τ)) * (Bw a + τ * Aw a) ∧
      Bw (a + τ) - Real.exp (-(lam0 * τ)) * (Bw a + τ * Aw a) ≤
        ghi * ((1 - Real.exp (-(lam0 * τ)) * (1 + lam0 * τ)) / lam0) := by
  have h := panel1_bounds (lam := lam0) (by norm_num) continuous_gg hτ hb
  rw [Bw_split hτ]
  constructor <;> linarith [h.1, h.2]


theorem panel_A {yb ya : ℝ} (hyb : 0 < yb) (hba : yb ≤ ya) :
    Aw (uf yb) = Real.exp (-(lam0 * (uf yb - uf ya))) * Aw (uf ya) +
      lam0 * Real.exp (-(lam0 * uf yb)) * ∫ y in yb..ya, Hf y := by
  have h := panel_identity hyb hba
  unfold Phi at h
  have e1 : Real.exp (-(lam0 * uf yb)) * Real.exp (lam0 * uf yb) = 1 := by
    rw [← Real.exp_add]; simp
  have e2 : Real.exp (-(lam0 * (uf yb - uf ya))) =
      Real.exp (-(lam0 * uf yb)) * Real.exp (lam0 * uf ya) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e2]
  have h' : Real.exp (lam0 * uf yb) * Aw (uf yb) =
      Real.exp (lam0 * uf ya) * Aw (uf ya) + lam0 * ∫ y in yb..ya, Hf y := by linarith
  calc Aw (uf yb) = Real.exp (-(lam0 * uf yb)) * (Real.exp (lam0 * uf yb) * Aw (uf yb)) := by
        rw [← mul_assoc, e1, one_mul]
    _ = Real.exp (-(lam0 * uf yb)) * (Real.exp (lam0 * uf ya) * Aw (uf ya) +
          lam0 * ∫ y in yb..ya, Hf y) := by rw [h']
    _ = _ := by ring

theorem Apart_bounds {a b W glo ghi : ℝ} (haW : a ≤ W) (hWb : W ≤ b)
    (hb : ∀ v, a ≤ v → v ≤ b → glo ≤ gg v ∧ gg v ≤ ghi) :
    min (Aw a) glo ≤ Aw W ∧ Aw W ≤ max (Aw a) ghi := by
  have hτ : 0 ≤ W - a := by linarith
  have h := Aw_split_bounds (a := a) (τ := W - a) (glo := glo) (ghi := ghi) hτ
    (fun v h1 h2 => hb v h1 (by linarith))
  rw [show a + (W - a) = W by ring] at h
  set q := Real.exp (-(lam0 * (W - a))) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.2 (by
    have : (0 : ℝ) ≤ lam0 * (W - a) := mul_nonneg (by norm_num) hτ
    linarith)
  constructor
  · have hm1 : min (Aw a) glo ≤ Aw a := min_le_left _ _
    have hm2 : min (Aw a) glo ≤ glo := min_le_right _ _
    nlinarith [h.1, mul_le_mul_of_nonneg_left hm1 hq0.le,
      mul_le_mul_of_nonneg_left hm2 (sub_nonneg.2 hq1)]
  · have hm1 : Aw a ≤ max (Aw a) ghi := le_max_left _ _
    have hm2 : ghi ≤ max (Aw a) ghi := le_max_right _ _
    nlinarith [h.2, mul_le_mul_of_nonneg_left hm1 hq0.le,
      mul_le_mul_of_nonneg_left hm2 (sub_nonneg.2 hq1)]

theorem Bpart_bound {a b W ghi : ℝ} (haW : a ≤ W) (hWb : W ≤ b) (hg : 0 ≤ ghi)
    (hb : ∀ v, a ≤ v → v ≤ b → gg v ≤ ghi) :
    Bw W ≤ Bw a + (b - a) * Aw a + ghi * (lam0 * (b - a) ^ 2 / 2) := by
  have hτ : 0 ≤ W - a := by linarith
  have h := Bw_split_bounds (a := a) (τ := W - a) (glo := 0) (ghi := ghi) hτ
    (fun v h1 h2 => ⟨gg_nonneg v, hb v h1 (by linarith)⟩)
  rw [show a + (W - a) = W by ring] at h
  have hE := E1_le hτ
  have hq0 : 0 < Real.exp (-(lam0 * (W - a))) := Real.exp_pos _
  have hq1 : Real.exp (-(lam0 * (W - a))) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : (0 : ℝ) ≤ lam0 * (W - a) := mul_nonneg (by norm_num) hτ
    linarith)
  have hA := Aw_nonneg a
  have hB := Bw_nonneg a
  have hab : W - a ≤ b - a := by linarith
  have h1 : Real.exp (-(lam0 * (W - a))) * (Bw a + (W - a) * Aw a) ≤ Bw a + (b - a) * Aw a := by
    calc _ ≤ 1 * (Bw a + (W - a) * Aw a) :=
          mul_le_mul_of_nonneg_right hq1 (by positivity)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hab hA]
  have h2 : ghi * ((1 - Real.exp (-(lam0 * (W - a))) * (1 + lam0 * (W - a))) / lam0) ≤
      ghi * (lam0 * (b - a) ^ 2 / 2) := by
    refine mul_le_mul_of_nonneg_left (hE.trans ?_) hg
    have : (W - a) ^ 2 ≤ (b - a) ^ 2 := by nlinarith
    nlinarith [this]
  generalize ((1 - Real.exp (-(lam0 * (W - a))) * (1 + lam0 * (W - a))) / lam0) = E at *
  generalize Real.exp (-(lam0 * (W - a))) * (Bw a + (W - a) * Aw a) = X at *
  linarith [h.2]

theorem abs_gg'_uf_le {yb ya y : ℝ} (hyb : 0 < yb) (hy1 : yb ≤ y) (hy2 : y ≤ ya) :
    |gg' (uf y)| ≤ (ya * Real.exp (-yb) / (sg0 * tf ya)) * max ya (1 + xi0) / (sg0 * tf ya) := by
  have hy : 0 < y := lt_of_lt_of_le hyb hy1
  have hya : 0 < ya := lt_of_lt_of_le hy hy2
  rw [gg'_uf hy]
  have hg := (gg_uf_bounds hyb hy1 hy2)
  have hg0 := gg_nonneg (uf y)
  have hT1 := tf_pos hya
  have hT2 := tf_pos hy
  have hT3 : tf ya ≤ tf y := tf_anti hy hy2
  have hσ : (0 : ℝ) < sg0 := by norm_num
  rw [abs_div, abs_mul, abs_of_nonneg hg0, abs_of_pos (by positivity : 0 < sg0 * tf y)]
  have hn : |y - 1 - xi0| ≤ max ya (1 + xi0) := by
    rw [abs_le]
    constructor
    · have := le_max_right ya (1 + xi0)
      have hξ : (0 : ℝ) < xi0 := by norm_num
      linarith [hy.le]
    · have := le_max_left ya (1 + xi0)
      have hξ : (0 : ℝ) < xi0 := by norm_num
      linarith
  have hnn : 0 ≤ |y - 1 - xi0| := abs_nonneg _
  calc gg (uf y) * |y - 1 - xi0| / (sg0 * tf y)
      ≤ (ya * Real.exp (-yb) / (sg0 * tf ya)) * max ya (1 + xi0) / (sg0 * tf y) := by
        gcongr
        · exact hg.2
    _ ≤ _ := by
        have : 0 ≤ (ya * Real.exp (-yb) / (sg0 * tf ya)) * max ya (1 + xi0) := by positivity
        exact div_le_div_of_nonneg_left this (by positivity) (by nlinarith)


theorem Apart_lower {a b W glo ghi : ℝ} (haW : a ≤ W) (hWb : W ≤ b)
    (hb : ∀ v, a ≤ v → v ≤ b → glo ≤ gg v ∧ gg v ≤ ghi) :
    min (Aw a) (glo + Real.exp (-(lam0 * (b - a))) * (Aw a - glo)) ≤ Aw W ∧
      Aw W ≤ max (Aw a) (ghi + Real.exp (-(lam0 * (b - a))) * (Aw a - ghi)) := by
  have hτ : 0 ≤ W - a := by linarith
  have h := Aw_split_bounds (a := a) (τ := W - a) (glo := glo) (ghi := ghi) hτ
    (fun v h1 h2 => hb v h1 (by linarith))
  rw [show a + (W - a) = W by ring] at h
  set q' := Real.exp (-(lam0 * (W - a))) with hq'
  set q := Real.exp (-(lam0 * (b - a))) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq'1 : q' ≤ 1 := Real.exp_le_one_iff.2 (by
    have : (0 : ℝ) ≤ lam0 * (W - a) := mul_nonneg (by norm_num) hτ
    linarith)
  have hqq : q ≤ q' := Real.exp_le_exp.2 (by
    have : lam0 * (W - a) ≤ lam0 * (b - a) := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    linarith)
  constructor
  · -- A W ≥ glo + q' (A a - glo)
    have h1 : glo + q' * (Aw a - glo) ≤ Aw W := by nlinarith [h.1]
    rcases le_total (Aw a) glo with hag | hag
    · -- coefficient negative: min is attained at q' = 1
      have : min (Aw a) (glo + q * (Aw a - glo)) ≤ Aw a := min_le_left _ _
      nlinarith [mul_le_mul_of_nonneg_right hq'1 (sub_nonneg.2 hag)]
    · have : min (Aw a) (glo + q * (Aw a - glo)) ≤ glo + q * (Aw a - glo) := min_le_right _ _
      nlinarith [mul_le_mul_of_nonneg_right hqq (sub_nonneg.2 hag)]
  · have h1 : Aw W ≤ ghi + q' * (Aw a - ghi) := by nlinarith [h.2]
    rcases le_total (Aw a) ghi with hag | hag
    · have : ghi + q * (Aw a - ghi) ≤ max (Aw a) (ghi + q * (Aw a - ghi)) := le_max_right _ _
      nlinarith [mul_le_mul_of_nonneg_right hqq (sub_nonneg.2 hag)]
    · have : Aw a ≤ max (Aw a) (ghi + q * (Aw a - ghi)) := le_max_left _ _
      nlinarith [mul_le_mul_of_nonneg_right hq'1 (sub_nonneg.2 hag)]

theorem Bpart_lower {a b W : ℝ} (haW : a ≤ W) (hWb : W ≤ b) :
    Real.exp (-(lam0 * (b - a))) * Bw a ≤ Bw W := by
  have hτ : 0 ≤ W - a := by linarith
  have h := Bw_split_bounds (a := a) (τ := W - a) (glo := 0) (ghi := 25 / sg0) hτ
    (fun v _ _ => ⟨gg_nonneg v, (le_abs_self _).trans (abs_gg_le v)⟩)
  rw [show a + (W - a) = W by ring] at h
  have hE : 0 ≤ (1 - Real.exp (-(lam0 * (W - a))) * (1 + lam0 * (W - a))) / lam0 := by
    rw [← integral_exp_mul_panel (by norm_num : (0 : ℝ) < lam0)]
    refine intervalIntegral.integral_nonneg hτ fun s hs => ?_
    have := hs.1; positivity
  have hA := Aw_nonneg a
  have hB := Bw_nonneg a
  have hqq : Real.exp (-(lam0 * (b - a))) ≤ Real.exp (-(lam0 * (W - a))) := Real.exp_le_exp.2 (by
    have : lam0 * (W - a) ≤ lam0 * (b - a) := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    linarith)
  have hq0 := Real.exp_pos (-(lam0 * (W - a)))
  have h1 : 0 ≤ Bw W - Real.exp (-(lam0 * (W - a))) * (Bw a + (W - a) * Aw a) := by
    have := h.1; simpa using this
  have h2 := mul_le_mul_of_nonneg_right hqq hB
  have h3 := mul_nonneg hq0.le (mul_nonneg hτ hA)
  nlinarith [h1, h2, h3]

theorem Pw_diff_ge {a b Alo : ℝ} (hab : a ≤ b) (hA : ∀ W ∈ Set.Icc a b, Alo ≤ Aw W) :
    (b - a) * Alo ≤ Pw b - Pw a := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (f := Pw) (f' := Aw)
    (fun W _ => hasDerivAt_Pw W) (continuous_Aw.intervalIntegrable _ _)
  rw [← this]
  have h2 : ∫ W in a..b, Alo ≤ ∫ W in a..b, Aw W :=
    intervalIntegral.integral_mono_on hab (by simp) (continuous_Aw.intervalIntegrable _ _) hA
  simpa using h2

theorem Pw_diff_le {a b Ahi : ℝ} (hab : a ≤ b) (hA : ∀ W ∈ Set.Icc a b, Aw W ≤ Ahi) :
    Pw b - Pw a ≤ (b - a) * Ahi := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (f := Pw) (f' := Aw)
    (fun W _ => hasDerivAt_Pw W) (continuous_Aw.intervalIntegrable _ _)
  rw [← this]
  have h2 : ∫ W in a..b, Aw W ≤ ∫ W in a..b, Ahi :=
    intervalIntegral.integral_mono_on hab (continuous_Aw.intervalIntegrable _ _) (by simp) hA
  simpa using h2

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Half

end

end Panel

section Info

/-! # Binned bounds on the Fisher information at `p = 1/2` -/


open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Half

open Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore
open Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Conv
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

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Half

end

end Info

section Quad

/-! # Exponential-linear quadrature bounds for the panel integral

`Hf = exp ∘ ph` with `ph` convex, so on a panel `∫ Hf` lies between the integral of the
exponential of the tangent line at an interior point and the exponential of the chord.
-/


open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Half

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

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Half

end

end Quad

section PanelReal

/-! # Real-analytic facts about one panel -/


open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Half

open Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore

theorem uf_eq_tf (y : ℝ) : uf y = sg0 / xi0 * tf y - (sg0 / xi0 - mu0) := by
  rw [uf_eq]; ring

theorem rpow_neg_sub_one {c : ℝ} (hc : 0 < c) : c ^ (-xi0 - 1) = tf c / c := by
  unfold tf
  rw [Real.rpow_sub hc, Real.rpow_one]

theorem Gc_uf {y : ℝ} (hy : 0 < y) : Gc (uf y) = Real.exp (-y) := by
  unfold Gc gcdf
  have h1 : xi0 / sg0 * uf y + (1 - xi0 * mu0 / sg0) = tf y := by
    rw [uf_eq_tf]; field_simp; ring
  rw [h1, ite_eq_left (tf_pos hy)]
  congr 2
  unfold tf
  rw [← Real.rpow_mul hy.le]
  have : -xi0 * -(1 / xi0) = 1 := by field_simp
  rw [this, Real.rpow_one]

/- Range of `gg` on the `W`-interval of a panel. -/
theorem gg_range {yb ya v : ℝ} (hyb : 0 < yb) (hba : yb ≤ ya) (hv1 : uf ya ≤ v)
    (hv2 : v ≤ uf yb) :
    yb * Real.exp (-ya) / (sg0 * tf yb) ≤ gg v ∧ gg v ≤ ya * Real.exp (-yb) / (sg0 * tf ya) := by
  obtain ⟨y, hy, rfl⟩ := exists_y_of_mem hyb hba hv1 hv2
  exact gg_uf_bounds hyb hy.1 hy.2

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Half

end

end PanelReal

section CertSound

/-! # Soundness of the certificate computation -/


open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Num

open Pv Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Half

theorem memLam : Pv.Mem lam0 cLam := by
  have h : (lam0 : ℝ) = ((146797 : ℕ) : ℝ) / ((100000 : ℕ) : ℝ) := by norm_num [lam0]
  rw [h]; exact mem_const 146797 100000 (by norm_num)

theorem memXi : Pv.Mem xi0 cXi := by
  have h : (xi0 : ℝ) = ((762581 : ℕ) : ℝ) / ((1000000 : ℕ) : ℝ) := by norm_num [xi0]
  rw [h]; exact mem_const 762581 1000000 (by norm_num)

theorem memSg : Pv.Mem sg0 cSg := by
  have h : (sg0 : ℝ) = ((492536 : ℕ) : ℝ) / ((10000000 : ℕ) : ℝ) := by norm_num [sg0]
  rw [h]; exact mem_const 492536 10000000 (by norm_num)

theorem memMu : Pv.Mem mu0 cMu := by
  have h : (mu0 : ℝ) = ((395857 : ℕ) : ℝ) / ((10000000 : ℕ) : ℝ) := by norm_num [mu0]
  rw [h]; exact mem_const 395857 10000000 (by norm_num)

theorem memOne : Pv.Mem 1 cOne := mem_one

theorem cXi_lo_pos : 0 < cXi.lo := by
  unfold cXi Pv.const Sc; norm_num

theorem cSg_lo_pos : 0 < cSg.lo := by
  unfold cSg Pv.const Sc; norm_num

theorem memK : Pv.Mem (sg0 / xi0) cK := mem_div memSg memXi cXi_lo_pos

theorem cK_lo_pos : 0 < cK.lo := by
  unfold cK Pv.div cSg cXi Pv.const Sc; norm_num [Nat.ceilDiv_eq_add_pred_div]


/-! ### Nodes -/

/- The real coordinate of an integer node. -/
def ellR (l : ℤ) : ℝ := (l : ℝ) / 100000000

/- The node values enclose `y = e^ℓ`, `t = e^{-ξℓ}`, `e^{-y}`. -/
def NodeSound (l : ℤ) (nd : NV) : Prop :=
  Pv.Mem (Real.exp (ellR l)) nd.y ∧ Pv.Mem (tf (Real.exp (ellR l))) nd.t ∧
    Pv.Mem (Real.exp (-Real.exp (ellR l))) nd.eny

theorem tf_exp (u : ℝ) : tf (Real.exp u) = Real.exp (-(xi0 * u)) := by
  unfold tf
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1; ring

theorem mem_lAbs (l : ℤ) : Pv.Mem |ellR l| (lAbs l) := by
  have := mem_const l.natAbs 100000000 (by norm_num)
  have e : |ellR l| = ((l.natAbs : ℕ) : ℝ) / ((100000000 : ℕ) : ℝ) := by
    unfold ellR
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 100000000)]
    congr 1
    have h1 : (((l.natAbs : ℕ) : ℤ) : ℝ) = ((|l| : ℤ) : ℝ) := by rw [Int.natCast_natAbs]
    push_cast at h1
    simp
  rw [e]; exact this

theorem mkNode_sound (l : ℤ) : NodeSound l (mkNode l) := by
  unfold mkNode
  have hl := mem_lAbs l
  have hxi := mem_mul memXi hl
  split_ifs with h
  · have hab : |ellR l| = ellR l := abs_of_nonneg (by unfold ellR; positivity)
    rw [hab] at hl hxi
    have hy := expPosIv_sound hl
    refine ⟨hy, ?_, ?_⟩
    · rw [tf_exp]; exact expNegIv_sound hxi
    · exact expNegIv_sound hy
  · have hab : |ellR l| = -ellR l := abs_of_neg (by
      unfold ellR; have : (l : ℝ) < 0 := by exact_mod_cast not_le.1 h
      linarith)
    rw [hab] at hl hxi
    have hy : Pv.Mem (Real.exp (ellR l)) (expNegIv (lAbs l)) := by
      have := expNegIv_sound hl; simpa using this
    refine ⟨hy, ?_, expNegIv_sound hy⟩
    rw [tf_exp]
    have := expPosIv_sound hxi
    convert this using 2; ring


/-! ### Generic enclosure lemmas -/

theorem mem_inter {x : ℝ} {a b : Pv} (ha : Pv.Mem x a) (hb : Pv.Mem x b) :
    Pv.Mem x ⟨max a.lo b.lo, min a.hi b.hi⟩ := by
  refine ⟨?_, ?_⟩
  · rw [Nat.cast_max, ← max_div_div_right (Nat.cast_nonneg _)]; exact max_le ha.1 hb.1
  · rw [Nat.cast_min, ← min_div_div_right (Nat.cast_nonneg _)]; exact le_min ha.2 hb.2

theorem mem_between {u v z : ℝ} {a b : Pv} (hu : Pv.Mem u a) (hv : Pv.Mem v b) (huz : u ≤ z)
    (hzv : z ≤ v) : Pv.Mem z ⟨a.lo, b.hi⟩ := ⟨hu.1.trans huz, hzv.trans hv.2⟩

theorem mem_hull_left {x : ℝ} {a b : Pv} (h : Pv.Mem x a) : Pv.Mem x (Pv.hull a b) := by
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ h.1
    exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_left _ _) (by exact_mod_cast
        Sc_pos.le)
  · refine le_trans h.2 ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) (by exact_mod_cast
        Sc_pos.le)

theorem mem_hull_right {x : ℝ} {a b : Pv} (h : Pv.Mem x b) : Pv.Mem x (Pv.hull a b) := by
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ h.1
    exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_right _ _) (by exact_mod_cast
        Sc_pos.le)
  · refine le_trans h.2 ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) (by exact_mod_cast
        Sc_pos.le)

theorem mem_max {x y : ℝ} {a b : Pv} (hx : Pv.Mem x a) (hy : Pv.Mem y b) :
    Pv.Mem (max x y) ⟨max a.lo b.lo, max a.hi b.hi⟩ := by
  refine ⟨?_, ?_⟩
  · rw [Nat.cast_max, ← max_div_div_right (Nat.cast_nonneg _)]; exact max_le_max hx.1 hy.1
  · rw [Nat.cast_max, ← max_div_div_right (Nat.cast_nonneg _)]; exact max_le_max hx.2 hy.2


/-! ### Constants -/

theorem memC1 : Pv.Mem (lam0 * (sg0 / xi0)) cC1 := mem_mul memLam memK
theorem memEdge : Pv.Mem (sg0 / xi0 - mu0) cEdge :=
  mem_sub memK memMu (by norm_num [sg0, xi0, mu0])
theorem memXi1 : Pv.Mem (1 + xi0) cXi1 := mem_add memOne memXi
theorem memLS : Pv.Mem (lam0 * sg0) cLS := mem_mul memLam memSg

theorem cLam_lo_pos : 0 < cLam.lo := by unfold cLam Pv.const Sc; norm_num

/-! ### One panel: time quantities -/

/- Real-variable form of node soundness. -/
def NSR (y : ℝ) (nd : NV) : Prop :=
  Pv.Mem y nd.y ∧ Pv.Mem (tf y) nd.t ∧ Pv.Mem (Real.exp (-y)) nd.eny

theorem uf_sub_eq (ya yb : ℝ) : uf yb - uf ya = sg0 / xi0 * (tf yb - tf ya) := by
  rw [uf_eq_tf, uf_eq_tf]; ring

section PanelSound

variable {ya yb c : ℝ} {na nb nc : NV} {A B : Pv}

theorem mem_dt (hyb : 0 < yb) (hba : yb ≤ ya) (hna : NSR ya na) (hnb : NSR yb nb) :
    Pv.Mem (tf yb - tf ya) (ppDt na nb) := mem_sub hnb.2.1 hna.2.1 (tf_anti hyb hba)

theorem mem_dy (hba : yb ≤ ya) (hna : NSR ya na) (hnb : NSR yb nb) :
    Pv.Mem (ya - yb) (ppDy na nb) := mem_sub hna.1 hnb.1 hba

theorem mem_tau (hyb : 0 < yb) (hba : yb ≤ ya) (hna : NSR ya na) (hnb : NSR yb nb) :
    Pv.Mem (uf yb - uf ya) (ppTau na nb) := by
  rw [uf_sub_eq]; exact mem_mul memK (mem_dt hyb hba hna hnb)

theorem mem_lt (hyb : 0 < yb) (hba : yb ≤ ya) (hna : NSR ya na) (hnb : NSR yb nb) :
    Pv.Mem (lam0 * (uf yb - uf ya)) (ppLt na nb) := by
  rw [uf_sub_eq]
  have := mem_mul memC1 (mem_dt hyb hba hna hnb)
  have e : lam0 * (sg0 / xi0 * (tf yb - tf ya)) = lam0 * (sg0 / xi0) * (tf yb - tf ya) := by ring
  rw [e]; exact this

theorem mem_q (hyb : 0 < yb) (hba : yb ≤ ya) (hna : NSR ya na) (hnb : NSR yb nb) :
    Pv.Mem (Real.exp (-(lam0 * (uf yb - uf ya)))) (ppQ na nb) :=
  expNegIv_sound (mem_lt hyb hba hna hnb)

theorem q_le_one (hyb : 0 < yb) (hba : yb ≤ ya) :
    Real.exp (-(lam0 * (uf yb - uf ya))) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  have := uf_anti hyb hba
  have h0 : (0 : ℝ) ≤ lam0 := by norm_num
  nlinarith [mul_nonneg h0 (sub_nonneg.2 this)]

theorem mem_omq (hyb : 0 < yb) (hba : yb ≤ ya) (hna : NSR ya na) (hnb : NSR yb nb) :
    Pv.Mem (1 - Real.exp (-(lam0 * (uf yb - uf ya)))) (ppOmq na nb) :=
  mem_sub memOne (mem_q hyb hba hna hnb) (q_le_one hyb hba)



/- The true increment of `A` across the panel. -/
def PAr (ya yb : ℝ) : ℝ := Aw (uf yb) - Real.exp (-(lam0 * (uf yb - uf ya))) * Aw (uf ya)

theorem PAr_eq (hyb : 0 < yb) (hba : yb ≤ ya) :
    PAr ya yb = lam0 * Real.exp (-(lam0 * uf yb)) * ∫ y in yb..ya, Hf y := by
  unfold PAr
  have := panel_A hyb hba
  linarith

theorem mem_Ihi (hyb : 0 < yb) (hba : yb < ya) (hna : NSR ya na) (hnb : NSR yb nb)
    (hok : 0 < (Pv.add (ppDy na nb) (ppLt na nb)).lo) :
    Pv.Mem ((ya - yb) * (Real.exp (-yb) - Real.exp (-ya) * Real.exp (-(lam0 * (uf yb - uf ya)))) /
      ((ya - yb) + lam0 * (uf yb - uf ya))) (ppIhi na nb) := by
  have hq := mem_q hyb hba.le hna hnb
  have hle : Real.exp (-ya) * Real.exp (-(lam0 * (uf yb - uf ya))) ≤ Real.exp (-yb) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := uf_anti hyb hba.le
    have h0 : (0 : ℝ) ≤ lam0 := by norm_num
    nlinarith [mul_nonneg h0 (sub_nonneg.2 this)]
  exact mem_div (mem_mul (mem_dy hba.le hna hnb) (mem_sub hnb.2.2 (mem_mul hna.2.2 hq) hle))
    (mem_add (mem_dy hba.le hna hnb) (mem_lt hyb hba.le hna hnb)) hok

theorem ppDphi_lo_pos (nc : NV) : 0 < (ppDphi nc).lo := by
  change 0 < Sc + (Pv.mul cLS (Pv.div nc.t nc.y)).lo
  exact Nat.add_pos_left Sc_pos _

theorem mem_dphi (hc : 0 < c) (hnc : NSR c nc) (hcy : 0 < nc.y.lo) :
    Pv.Mem (1 + lam0 * sg0 * c ^ (-xi0 - 1)) (ppDphi nc) := by
  rw [rpow_neg_sub_one hc]
  exact mem_add memOne (mem_mul memLS (mem_div hnc.2.1 hnc.1 hcy))

theorem mem_Ilo (hyb : 0 < yb) (hbc : yb ≤ c) (hca : c ≤ ya) (hna : NSR ya na)
    (hnb : NSR yb nb) (hnc : NSR c nc) (hcy : 0 < nc.y.lo) :
    Pv.Mem (Real.exp (-c) * Real.exp (-(lam0 * (uf yb - uf c))) *
      (Real.exp ((1 + lam0 * sg0 * c ^ (-xi0 - 1)) * (c - yb)) -
        Real.exp (-((1 + lam0 * sg0 * c ^ (-xi0 - 1)) * (ya - c)))) /
      (1 + lam0 * sg0 * c ^ (-xi0 - 1))) (ppIlo na nb nc) := by
  have hc : 0 < c := lt_of_lt_of_le hyb hbc
  have hm := mem_dphi hc hnc hcy
  have hm0 : 0 < 1 + lam0 * sg0 * c ^ (-xi0 - 1) := by
    have : 0 < c ^ (-xi0 - 1) := Real.rpow_pos_of_pos hc _
    positivity
  have hH : Pv.Mem (Real.exp (-c) * Real.exp (-(lam0 * (uf yb - uf c)))) (ppHc nb nc) := by
    refine mem_mul hnc.2.2 (expNegIv_sound ?_)
    rw [uf_sub_eq]
    have := mem_mul memC1 (mem_sub hnb.2.1 hnc.2.1 (tf_anti hyb hbc))
    have e : lam0 * (sg0 / xi0 * (tf yb - tf c)) = lam0 * (sg0 / xi0) * (tf yb - tf c) := by ring
    rw [e]; exact this
  have hE1 := expPosIv_sound (mem_mul hm (mem_sub hnc.1 hnb.1 hbc))
  have hE2 := expNegIv_sound (mem_mul hm (mem_sub hna.1 hnc.1 hca))
  have hle : Real.exp (-((1 + lam0 * sg0 * c ^ (-xi0 - 1)) * (ya - c))) ≤
      Real.exp ((1 + lam0 * sg0 * c ^ (-xi0 - 1)) * (c - yb)) := by
    refine Real.exp_le_exp.2 ?_
    have h1 : 0 ≤ (1 + lam0 * sg0 * c ^ (-xi0 - 1)) * (ya - c) :=
      mul_nonneg hm0.le (by linarith)
    have h2 : 0 ≤ (1 + lam0 * sg0 * c ^ (-xi0 - 1)) * (c - yb) :=
      mul_nonneg hm0.le (by linarith)
    linarith
  exact mem_div (mem_mul hH (mem_sub hE1 hE2 hle)) hm (ppDphi_lo_pos nc)



theorem mem_Glo (_hyb : 0 < yb) (_hba : yb ≤ ya) (hna : NSR ya na) (hnb : NSR yb nb)
    (hok : 0 < (Pv.mul cSg nb.t).lo) :
    Pv.Mem (yb * Real.exp (-ya) / (sg0 * tf yb)) (ppGlo na nb) :=
  mem_div (mem_mul hnb.1 hna.2.2) (mem_mul memSg hnb.2.1) hok

theorem mem_Ghi (_hya : 0 < ya) (hna : NSR ya na) (hnb : NSR yb nb)
    (hok : 0 < (Pv.mul cSg na.t).lo) :
    Pv.Mem (ya * Real.exp (-yb) / (sg0 * tf ya)) (ppGhi na nb) :=
  mem_div (mem_mul hna.1 hnb.2.2) (mem_mul memSg hna.2.1) hok

/- `a ≤ b` bounds of `gg` on a panel, in the form used by the split lemmas. -/
theorem gg_panel (hyb : 0 < yb) (hba : yb ≤ ya) :
    ∀ v, uf ya ≤ v → v ≤ uf ya + (uf yb - uf ya) →
      yb * Real.exp (-ya) / (sg0 * tf yb) ≤ gg v ∧ gg v ≤ ya * Real.exp (-yb) / (sg0 * tf ya) :=
  fun v h1 h2 => gg_range hyb hba h1 (by linarith)

theorem mem_PA (hyb : 0 < yb) (hbc : yb ≤ c) (hca : c ≤ ya) (hba : yb < ya)
    (hna : NSR ya na) (hnb : NSR yb nb) (hnc : NSR c nc)
    (hok : (panelStep na nb nc A B).ok = true) :
    Pv.Mem (PAr ya yb) (ppPA na nb nc) := by
  simp only [panelStep, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
  have hya : 0 < ya := hyb.trans hba
  have hlam : 0 < lam0 := by norm_num
  -- the y-quadrature enclosure
  have hy : Pv.Mem (PAr ya yb) (ppPAy na nb nc) := by
    refine mem_between (mem_mul memLam (mem_Ilo hyb hbc hca hna hnb hnc h2))
      (mem_mul memLam (mem_Ihi hyb hba hna hnb h1)) ?_ ?_
    · rw [PAr_eq hyb hba.le]
      refine le_trans (le_of_eq ?_) (quad_lower hyb hba.le hbc hca)
      ring
    · rw [PAr_eq hyb hba.le]
      refine le_trans (quad_upper hyb hba) (le_of_eq ?_)
      ring
  have hg : Pv.Mem (PAr ya yb) (ppPAg na nb) := by
    have hb := Aw_split_bounds (a := uf ya) (τ := uf yb - uf ya)
      (glo := yb * Real.exp (-ya) / (sg0 * tf yb)) (ghi := ya * Real.exp (-yb) / (sg0 * tf ya))
      (sub_nonneg.2 (uf_anti hyb hba.le)) (gg_panel hyb hba.le)
    rw [show uf ya + (uf yb - uf ya) = uf yb by ring] at hb
    exact mem_between (mem_mul (mem_Glo hyb hba.le hna hnb h3) (mem_omq hyb hba.le hna hnb))
      (mem_mul (mem_Ghi hya hna hnb h4) (mem_omq hyb hba.le hna hnb)) hb.1 hb.2
  exact mem_inter hy hg

/- The true increment of `B` across the panel. -/
def PBr (ya yb : ℝ) : ℝ :=
  Bw (uf yb) - Real.exp (-(lam0 * (uf yb - uf ya))) * (Bw (uf ya) + (uf yb - uf ya) * Aw (uf ya))

theorem mem_EB (hyb : 0 < yb) (hba : yb ≤ ya) (hna : NSR ya na) (hnb : NSR yb nb) :
    Pv.Mem ((1 - Real.exp (-(lam0 * (uf yb - uf ya))) * (1 + lam0 * (uf yb - uf ya))) / lam0)
      (ppEB na nb) := by
  have hq := mem_q hyb hba hna hnb
  have hle : Real.exp (-(lam0 * (uf yb - uf ya))) * (1 + lam0 * (uf yb - uf ya)) ≤ 1 := by
    set x := lam0 * (uf yb - uf ya) with hx
    have h := Real.add_one_le_exp x
    have hpos := Real.exp_pos (-x)
    have : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_left (show 1 + x ≤ Real.exp x by linarith) hpos.le]
  exact mem_div (mem_sub memOne (mem_mul hq (mem_add memOne (mem_lt hyb hba hna hnb))) hle)
    memLam cLam_lo_pos

theorem mem_PB (hyb : 0 < yb) (hba : yb ≤ ya) (hna : NSR ya na) (hnb : NSR yb nb)
    (h3 : 0 < (Pv.mul cSg nb.t).lo) (h4 : 0 < (Pv.mul cSg na.t).lo) :
    Pv.Mem (PBr ya yb) (ppPB na nb) := by
  have hya : 0 < ya := lt_of_lt_of_le hyb hba
  have hb := Bw_split_bounds (a := uf ya) (τ := uf yb - uf ya)
    (glo := yb * Real.exp (-ya) / (sg0 * tf yb)) (ghi := ya * Real.exp (-yb) / (sg0 * tf ya))
    (sub_nonneg.2 (uf_anti hyb hba)) (gg_panel hyb hba)
  rw [show uf ya + (uf yb - uf ya) = uf yb by ring] at hb
  have hEB := mem_EB hyb hba hna hnb
  exact mem_between (mem_mul (mem_hull_left (mem_Glo hyb hba hna hnb h3)) hEB)
    (mem_mul (mem_hull_right (mem_Ghi hya hna hnb h4)) hEB) hb.1 hb.2



/- What a panel step certifies. -/
def PSound (ya yb : ℝ) (po : PO) : Prop :=
  Pv.Mem (Aw (uf yb)) po.A ∧ Pv.Mem (Bw (uf yb)) po.B ∧
  Sv.Mem (Pw (uf yb) - Pw (uf ya)) (Sv.sub (Sv.ofPv po.dPpos) (Sv.ofPv po.dPneg)) ∧
  Sv.Mem (Psi (uf yb) - Psi (uf ya)) (Sv.sub (Sv.ofPv po.dSpos) (Sv.ofPv po.dSneg)) ∧
  Pv.Mem (uf yb - uf ya) po.tau ∧
  ∀ W ∈ Set.Icc (uf ya) (uf yb),
    (po.glo.lo : ℝ) / Sc ≤ gg W ∧ gg W ≤ (po.ghi.hi : ℝ) / Sc ∧
    (po.Alo : ℝ) / Sc ≤ Aw W ∧ Aw W ≤ (po.Ahi : ℝ) / Sc ∧
    (po.Blo : ℝ) / Sc ≤ Bw W ∧ Bw W ≤ (po.Bhi : ℝ) / Sc ∧
    |gg' W| ≤ (po.g1hi.hi : ℝ) / Sc

theorem panelStep_sound (hyb : 0 < yb) (hbc : yb ≤ c) (hca : c ≤ ya) (hba : yb < ya)
    (hna : NSR ya na) (hnb : NSR yb nb) (hnc : NSR c nc)
    (hok : (panelStep na nb nc A B).ok = true)
    (hA : Pv.Mem (Aw (uf ya)) A) (hB : Pv.Mem (Bw (uf ya)) B) :
    PSound ya yb (panelStep na nb nc A B) := by
  have hok' := hok
  simp only [panelStep, Bool.and_eq_true, decide_eq_true_eq] at hok'
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok'
  have hya : 0 < ya := hyb.trans hba
  have hq := mem_q hyb hba.le hna hnb
  have hτ := mem_tau hyb hba.le hna hnb
  have hPA := mem_PA hyb hbc hca hba hna hnb hnc hok
  have hPB := mem_PB hyb hba.le hna hnb h3 h4
  have hω := mem_omq hyb hba.le hna hnb
  have hNA := mem_mul hω hA
  have hNB := mem_mul hω hB
  set q := Real.exp (-(lam0 * (uf yb - uf ya))) with hqdef
  have hAeq : Aw (uf yb) = q * Aw (uf ya) + PAr ya yb := by unfold PAr; ring
  have hBeq : Bw (uf yb) = q * Bw (uf ya) +
      (q * ((uf yb - uf ya) * Aw (uf ya)) + PBr ya yb) := by
    unfold PBr; ring
  have hglo := mem_Glo hyb hba.le hna hnb h3
  have hghi := mem_Ghi hya hna hnb h4
  refine ⟨?_, ?_, ?_, ?_, hτ, ?_⟩
  · rw [hAeq]; exact mem_add (mem_mul hq hA) hPA
  · rw [hBeq]; exact mem_add (mem_mul hq hB) (mem_add (mem_mul hq (mem_mul hτ hA)) hPB)
  · -- the increment of `P`
    have hdG : Pv.Mem (Real.exp (-yb) - Real.exp (-ya)) (Pv.sub nb.eny na.eny) :=
      mem_sub hnb.2.2 hna.2.2 (Real.exp_le_exp.2 (by linarith))
    have e : Pw (uf yb) - Pw (uf ya) =
        (Real.exp (-yb) - Real.exp (-ya)) + (1 - q) * Aw (uf ya) / lam0 - PAr ya yb / lam0 := by
      unfold Pw
      rw [Gc_uf hyb, Gc_uf hya]
      have : Aw (uf yb) = q * Aw (uf ya) + PAr ya yb := hAeq
      rw [this]; ring
    rw [e]
    exact Sv.mem_sub (Sv.mem_ofPv (mem_add hdG (mem_div hNA memLam cLam_lo_pos)))
      (Sv.mem_ofPv (mem_div hPA memLam cLam_lo_pos))
  · -- the increment of `Ψ`
    have hWp := mem_mul memK hnb.2.1
    have hWp' : sg0 / xi0 * tf yb = uf yb + (sg0 / xi0 - mu0) := by rw [uf_eq_tf]; ring
    have e : Psi (uf yb) - Psi (uf ya) =
        ((sg0 / xi0 * tf yb) * PAr ya yb + (sg0 / xi0 - mu0) * ((1 - q) * Aw (uf ya)) +
          ((uf yb - uf ya) * Aw (uf ya) + ((1 - q) * Bw (uf ya)) * 2)) -
        (((sg0 / xi0 * tf yb) * ((1 - q) * Aw (uf ya)) + (sg0 / xi0 - mu0) * PAr ya yb) +
          (q * ((uf yb - uf ya) * Aw (uf ya)) + PBr ya yb) * 2) := by
      rw [hWp']
      unfold Psi PAr PBr
      ring
    rw [e]
    exact Sv.mem_sub
      (Sv.mem_ofPv (mem_add (mem_add (mem_mul hWp hPA) (mem_mul memEdge hNA))
        (mem_add (mem_mul hτ hA) (mem_mulNat hNB 2))))
      (Sv.mem_ofPv (mem_add (mem_add (mem_mul hWp hNA) (mem_mul memEdge hPA))
        (mem_mulNat (mem_add (mem_mul hq (mem_mul hτ hA)) hPB) 2)))
  · intro W hW
    have hb : ∀ v, uf ya ≤ v → v ≤ uf yb →
        yb * Real.exp (-ya) / (sg0 * tf yb) ≤ gg v ∧
          gg v ≤ ya * Real.exp (-yb) / (sg0 * tf ya) :=
      fun v h1 h2 => gg_panel hyb hba.le v h1 (by linarith)
    have hgW := hb W hW.1 hW.2
    obtain ⟨hAl, hAu⟩ := Apart_lower hW.1 hW.2 hb
    have hBl := Bpart_lower hW.1 hW.2
    have hgh0 : 0 ≤ ya * Real.exp (-yb) / (sg0 * tf ya) := by
      have := tf_pos hya
      positivity
    have hBu := Bpart_bound hW.1 hW.2 hgh0 (fun v h1 h2 => (hb v h1 h2).2)
    rw [← hqdef] at hAl hAu hBl
    have hS : (0 : ℝ) ≤ Sc := by exact_mod_cast Sc_pos.le
    refine ⟨hglo.1.trans hgW.1, hgW.2.trans hghi.2, ?_, ?_, ?_, ?_, ?_⟩
    · refine le_trans ?_ hAl
      change ((min A.lo (Pv.add (Pv.mul (ppOmq na nb) (ppGlo na nb)) (Pv.mul (ppQ na nb) A)).lo : ℕ)
          : ℝ) / Sc ≤ _
      rw [Nat.cast_min, ← min_div_div_right (Nat.cast_nonneg _)]
      refine min_le_min hA.1 ?_
      have := (mem_add (mem_mul hω hglo) (mem_mul hq hA)).1
      refine this.trans (le_of_eq ?_)
      ring
    · refine hAu.trans ?_
      change _ ≤ ((max A.hi (Pv.add (Pv.mul (ppOmq na nb) (ppGhi na nb))
          (Pv.mul (ppQ na nb) A)).hi : ℕ) : ℝ) / Sc
      rw [Nat.cast_max, ← max_div_div_right (Nat.cast_nonneg _)]
      refine max_le_max hA.2 ?_
      have := (mem_add (mem_mul hω hghi) (mem_mul hq hA)).2
      refine le_trans (le_of_eq ?_) this
      ring
    · refine le_trans ?_ hBl
      exact (mem_mul hq hB).1
    · refine hBu.trans ?_
      have hm := mem_add hB (mem_add (mem_mul hτ hA)
        (mem_mul hghi (mem_divNat (mem_mul memLam (mem_mul hτ hτ)) (by norm_num : 0 < 2))))
      refine le_trans (le_of_eq ?_) hm.2
      push_cast
      ring
    · obtain ⟨y, hy, rfl⟩ := exists_y_of_mem hyb hba.le hW.1 hW.2
      refine (abs_gg'_uf_le hyb hy.1 hy.2).trans ?_
      exact (mem_div (mem_mul hghi (mem_max hna.1 memXi1)) (mem_mul memSg hna.2.1) h4).2

end PanelSound


/-! ### Accumulators over several panels -/

theorem nat_div_le {a b : ℕ} (h : a ≤ b) : (a : ℝ) / Sc ≤ (b : ℝ) / Sc :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by exact_mod_cast Sc_pos.le)

/- The crude bounds recorded in an accumulator hold at `W`. -/
def CrudeAt (acc : Acc) (W : ℝ) : Prop :=
  (acc.glo : ℝ) / Sc ≤ gg W ∧ gg W ≤ (acc.ghi : ℝ) / Sc ∧
  (acc.Alo : ℝ) / Sc ≤ Aw W ∧ Aw W ≤ (acc.Ahi : ℝ) / Sc ∧
  (acc.Blo : ℝ) / Sc ≤ Bw W ∧ Bw W ≤ (acc.Bhi : ℝ) / Sc ∧
  |gg' W| ≤ (acc.g1hi : ℝ) / Sc

/- Invariant of an accumulator after panels from `Ws` to `Wc`, crude bounds valid on `S`. -/
def AccInv (Ws Wc : ℝ) (S : Set ℝ) (acc : Acc) : Prop :=
  Sv.Mem (Pw Wc - Pw Ws) (Sv.sub (Sv.ofPv acc.dPpos) (Sv.ofPv acc.dPneg)) ∧
  Sv.Mem (Psi Wc - Psi Ws) (Sv.sub (Sv.ofPv acc.dSpos) (Sv.ofPv acc.dSneg)) ∧
  ∀ W ∈ S, CrudeAt acc W

theorem sv_acc {x y : ℝ} {p1 n1 p2 n2 : Pv} (hx : Sv.Mem x (Sv.sub (Sv.ofPv p1) (Sv.ofPv n1)))
    (hy : Sv.Mem y (Sv.sub (Sv.ofPv p2) (Sv.ofPv n2))) :
    Sv.Mem (x + y) (Sv.sub (Sv.ofPv (Pv.add p1 p2)) (Sv.ofPv (Pv.add n1 n2))) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  dsimp only [Sv.sub, Sv.ofPv, Pv.add] at *
  push_cast at *
  have e1 : ((p1.lo : ℝ) + p2.lo - ((n1.hi : ℝ) + n2.hi)) / Sc =
      ((p1.lo : ℝ) - n1.hi) / Sc + ((p2.lo : ℝ) - n2.hi) / Sc := by ring
  have e2 : ((p1.hi : ℝ) + p2.hi - ((n1.lo : ℝ) + n2.lo)) / Sc =
      ((p1.hi : ℝ) - n1.lo) / Sc + ((p2.hi : ℝ) - n2.lo) / Sc := by ring
  refine ⟨?_, ?_⟩ <;> dsimp only <;> push_cast
  · rw [e1]; linarith
  · rw [e2]; linarith

set_option exponentiation.threshold 500 in
theorem accInv_zero (Ws : ℝ) : AccInv Ws Ws ∅ Acc.zero := by
  refine ⟨?_, ?_, fun W hW => absurd hW (Set.notMem_empty W)⟩ <;>
  · simp [Sv.Mem, Sv.sub, Sv.ofPv, Acc.zero, Pv.zero]

theorem accInv_step {Ws Wc Wn : ℝ} {S : Set ℝ} {acc : Acc} {po : PO} {ya yb : ℝ} {ok : Bool}
    (hWc : Wc = uf ya) (hWn : Wn = uf yb) (hacc : AccInv Ws Wc S acc) (hpo : PSound ya yb po) :
    AccInv Ws Wn (S ∪ Set.Icc Wc Wn) (stepAcc acc po ok) := by
  subst hWc hWn
  obtain ⟨hP, hS, hC⟩ := hacc
  obtain ⟨-, -, hPo, hSo, -, hCo⟩ := hpo
  refine ⟨?_, ?_, ?_⟩
  · have := sv_acc hP hPo
    rw [show Pw (uf ya) - Pw Ws + (Pw (uf yb) - Pw (uf ya)) = Pw (uf yb) - Pw Ws by ring] at this
    exact this
  · have := sv_acc hS hSo
    have e : Psi (uf ya) - Psi Ws + (Psi (uf yb) - Psi (uf ya)) = Psi (uf yb) - Psi Ws := by ring
    rw [e] at this
    exact this
  · intro W hW
    rcases hW with hW | hW
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hC W hW
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (nat_div_le (min_le_left _ _)).trans h1
      · exact h2.trans (nat_div_le (le_max_left _ _))
      · exact (nat_div_le (min_le_left _ _)).trans h3
      · exact h4.trans (nat_div_le (le_max_left _ _))
      · exact (nat_div_le (min_le_left _ _)).trans h5
      · exact h6.trans (nat_div_le (le_max_left _ _))
      · exact h7.trans (nat_div_le (le_max_left _ _))
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hCo W hW
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (nat_div_le (min_le_right _ _)).trans h1
      · exact h2.trans (nat_div_le (le_max_right _ _))
      · exact (nat_div_le (min_le_right _ _)).trans h3
      · exact h4.trans (nat_div_le (le_max_right _ _))
      · exact (nat_div_le (min_le_right _ _)).trans h5
      · exact h6.trans (nat_div_le (le_max_right _ _))
      · exact h7.trans (nat_div_le (le_max_right _ _))


/-! ### Chains of panels -/

/- The real `y`-coordinate of an integer node. -/
def Yl (l : ℤ) : ℝ := Real.exp (ellR l)

/- The `W`-coordinate of an integer node. -/
def Wl (l : ℤ) : ℝ := uf (Yl l)

theorem Yl_pos (l : ℤ) : 0 < Yl l := Real.exp_pos _

theorem Yl_lt {la lb : ℤ} (h : lb < la) : Yl lb < Yl la := by
  unfold Yl ellR
  refine Real.exp_lt_exp.2 ?_
  have : (lb : ℝ) < la := by exact_mod_cast h
  linarith

theorem Wl_lt {la lb : ℤ} (h : lb < la) : Wl la < Wl lb :=
  uf_strictAnti (Yl_pos lb) (Yl_lt h)

/- Coverage: `S` contains `[Ws, Wc]`, or the interval is trivial. -/
def Cov (Ws Wc : ℝ) (S : Set ℝ) : Prop := Set.Icc Ws Wc ⊆ S ∨ Wc = Ws

/- Invariant of the panel runner. -/
def PSInv (Ws : ℝ) (S : Set ℝ) (ps : PS) : Prop :=
  NodeSound ps.la ps.na ∧ Pv.Mem (Aw (Wl ps.la)) ps.A ∧ Pv.Mem (Bw (Wl ps.la)) ps.B ∧
    AccInv Ws (Wl ps.la) S ps.acc ∧ Cov Ws (Wl ps.la) S ∧ Ws ≤ Wl ps.la

theorem stepP_ok_mono (ps : PS) : (stepP ps).acc.ok = true → ps.acc.ok = true := by
  obtain ⟨ls, la, na, A, B, acc⟩ := ps
  cases ls with
  | nil => simp [stepP]
  | cons lb ls =>
    simp only [stepP, stepAcc, Bool.and_eq_true]
    exact fun h => h.1

theorem runPanels_ok_mono (n : ℕ) :
    ∀ ps : PS, (runPanels n ps).acc.ok = true → ps.acc.ok = true := by
  induction n with
  | zero => intro ps h; exact h
  | succ n ih => intro ps h; exact stepP_ok_mono ps (ih _ h)

theorem stepP_sound {Ws : ℝ} {S : Set ℝ} (ps : PS) (h : PSInv Ws S ps)
    (hok : (stepP ps).acc.ok = true) :
    ∃ lb ls', ps.ls = lb :: ls' ∧ (stepP ps).ls = ls' ∧ lb < ps.la ∧ (stepP ps).la = lb ∧
      PSInv Ws (S ∪ Set.Icc (Wl ps.la) (Wl (stepP ps).la)) (stepP ps) := by
  obtain ⟨ls, la, na, A, B, acc⟩ := ps
  obtain ⟨hna, hA, hB, hacc, hcov, hWs⟩ := h
  cases ls with
  | nil => simp [stepP] at hok
  | cons lb ls =>
    simp only [stepP, stepAcc, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨-, ⟨⟨hlt, hev⟩, hpo⟩⟩ := hok
    refine ⟨lb, ls, rfl, rfl, hlt, rfl, ?_⟩
    have hsum : la + lb = 2 * ((la + lb) / 2) := by omega
    have hlcr : ellR ((la + lb) / 2) = (ellR la + ellR lb) / 2 := by
      unfold ellR
      have : ((la + lb : ℤ) : ℝ) = 2 * (((la + lb) / 2 : ℤ) : ℝ) := by exact_mod_cast hsum
      push_cast at this
      linarith
    have hlbr : ellR lb < ellR la := by
      unfold ellR
      have : (lb : ℝ) < la := by exact_mod_cast hlt
      linarith
    have h1 : Yl lb ≤ Yl ((la + lb) / 2) := by
      unfold Yl; exact Real.exp_le_exp.2 (by rw [hlcr]; linarith)
    have h2 : Yl ((la + lb) / 2) ≤ Yl la := by
      unfold Yl; exact Real.exp_le_exp.2 (by rw [hlcr]; linarith)
    have hs := panelStep_sound (c := Yl ((la + lb) / 2)) (Yl_pos lb) h1 h2 (Yl_lt hlt) hna
      (mkNode_sound lb) (mkNode_sound ((la + lb) / 2)) hpo hA hB
    have hlt' := Wl_lt hlt
    refine ⟨mkNode_sound lb, hs.1, hs.2.1, accInv_step rfl rfl hacc hs, ?_, ?_⟩
    · rcases hcov with hc | hc
      · left
        intro x hx
        by_cases hxl : x ≤ Wl la
        · exact Or.inl (hc ⟨hx.1, hxl⟩)
        · exact Or.inr ⟨le_of_not_ge hxl, hx.2⟩
      · left
        intro x hx
        exact Or.inr ⟨hc.trans_le hx.1, hx.2⟩
    · exact hWs.trans hlt'.le


theorem runPanels_sound {Ws : ℝ} (n : ℕ) : ∀ (ps : PS) (S : Set ℝ), PSInv Ws S ps →
    (runPanels n ps).acc.ok = true →
    ∃ S', PSInv Ws S' (runPanels n ps) ∧ (runPanels n ps).ls = ps.ls.drop n ∧
      n ≤ ps.ls.length ∧ Wl ps.la ≤ Wl (runPanels n ps).la ∧
      (0 < n → Wl ps.la < Wl (runPanels n ps).la) := by
  induction n with
  | zero =>
    intro ps S h _
    exact ⟨S, h, rfl, Nat.zero_le _, le_rfl, fun h => absurd h (lt_irrefl _)⟩
  | succ n ih =>
    intro ps S h hok
    have hok1 : (stepP ps).acc.ok = true := runPanels_ok_mono n _ hok
    obtain ⟨lb, ls', hls, hls2, hlt, hla, hinv⟩ := stepP_sound ps h hok1
    obtain ⟨S', hS', hdrop, hlen, hW, hWlt⟩ := ih (stepP ps) _ hinv hok
    have hstrict : Wl ps.la < Wl (stepP ps).la := by
      rw [hla]; exact Wl_lt hlt
    refine ⟨S', hS', ?_, ?_, ?_, fun _ => lt_of_lt_of_le hstrict hW⟩
    · change (runPanels n (stepP ps)).ls = _
      rw [hdrop, hls2, hls]; rfl
    · rw [hls2] at hlen; rw [hls]; simpa using hlen
    · exact hstrict.le.trans hW

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Num

end

end CertSound

section CertBin

/-! # Soundness of the bin terms -/


open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Num

open Pv Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Half

theorem nat_sub_ge (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]
    simp only [Nat.cast_zero, sub_nonpos]
    exact_mod_cast h

theorem abs_sub_le_absSub {x y : ℝ} {p n : Pv} (hx : Pv.Mem x p) (hy : Pv.Mem y n) :
    |x - y| ≤ (absSub p n : ℝ) / Sc := by
  have hS : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  unfold absSub
  rw [Nat.cast_max, ← max_div_div_right hS.le]
  have h1 : ((p.hi : ℝ) - n.lo) / Sc ≤ ((p.hi - n.lo : ℕ) : ℝ) / Sc :=
    div_le_div_of_nonneg_right (nat_sub_ge _ _) hS.le
  have h2 : ((n.hi : ℝ) - p.lo) / Sc ≤ ((n.hi - p.lo : ℕ) : ℝ) / Sc :=
    div_le_div_of_nonneg_right (nat_sub_ge _ _) hS.le
  have e1 : ((p.hi : ℝ) - n.lo) / Sc = (p.hi : ℝ) / Sc - (n.lo : ℝ) / Sc := sub_div _ _ _
  have e2 : ((n.hi : ℝ) - p.lo) / Sc = (n.hi : ℝ) / Sc - (p.lo : ℝ) / Sc := sub_div _ _ _
  have m1' := le_max_left (((p.hi - n.lo : ℕ) : ℝ) / Sc) (((n.hi - p.lo : ℕ) : ℝ) / Sc)
  have m2' := le_max_right (((p.hi - n.lo : ℕ) : ℝ) / Sc) (((n.hi - p.lo : ℕ) : ℝ) / Sc)
  rw [abs_le]
  constructor
  · linarith [hx.1, hy.2]
  · linarith [hx.2, hy.1]


theorem nat_sub_le (a b : ℕ) : ((a - b : ℕ) : ℝ) ≤ max 0 ((a : ℝ) - b) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]; exact le_max_right _ _
  · rw [Nat.sub_eq_zero_of_le h]; simp

theorem mem_abs_sv {y : ℝ} {sp sn : Pv}
    (h : Sv.Mem y (Sv.sub (Sv.ofPv sp) (Sv.ofPv sn))) :
    Pv.Mem |y| ⟨absSubLo sp sn, absSub sp sn⟩ := by
  have hS : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  obtain ⟨h1, h2⟩ := h
  dsimp only [Sv.sub, Sv.ofPv] at h1 h2
  push_cast at h1 h2
  have e1 : ((sp.lo : ℝ) - sn.hi) / Sc = (sp.lo : ℝ) / Sc - (sn.hi : ℝ) / Sc := sub_div _ _ _
  have e2 : ((sp.hi : ℝ) - sn.lo) / Sc = (sp.hi : ℝ) / Sc - (sn.lo : ℝ) / Sc := sub_div _ _ _
  refine ⟨?_, ?_⟩
  · dsimp only
    unfold absSubLo
    rw [Nat.cast_max, ← max_div_div_right hS.le]
    refine max_le ?_ ?_
    · have := div_le_div_of_nonneg_right (nat_sub_le sp.lo sn.hi) hS.le
      rw [← max_div_div_right hS.le, zero_div] at this
      refine this.trans (max_le (abs_nonneg y) (le_trans ?_ (le_abs_self y)))
      exact h1
    · have := div_le_div_of_nonneg_right (nat_sub_le sn.lo sp.hi) hS.le
      rw [← max_div_div_right hS.le, zero_div] at this
      refine this.trans (max_le (abs_nonneg y) (le_trans ?_ (neg_le_abs y)))
      have e3 : ((sn.lo : ℝ) - sp.hi) / Sc = -(((sp.hi : ℝ) - sn.lo) / Sc) := by ring
      rw [e3]
      linarith
  · dsimp only
    unfold absSub
    rw [Nat.cast_max, ← max_div_div_right hS.le]
    have f1 : ((sp.hi : ℝ) - sn.lo) / Sc ≤ ((sp.hi - sn.lo : ℕ) : ℝ) / Sc :=
      div_le_div_of_nonneg_right (nat_sub_ge _ _) hS.le
    have f2 : ((sn.hi : ℝ) - sp.lo) / Sc ≤ ((sn.hi - sp.lo : ℕ) : ℝ) / Sc :=
      div_le_div_of_nonneg_right (nat_sub_ge _ _) hS.le
    have f2' : ((sn.hi : ℝ) - sp.lo) / Sc = -(((sp.lo : ℝ) - sn.hi) / Sc) := by ring
    have m1 := le_max_left (((sp.hi - sn.lo : ℕ) : ℝ) / Sc) (((sn.hi - sp.lo : ℕ) : ℝ) / Sc)
    have m2 := le_max_right (((sp.hi - sn.lo : ℕ) : ℝ) / Sc) (((sn.hi - sp.lo : ℕ) : ℝ) / Sc)
    rw [abs_le]
    constructor
    · linarith
    · linarith

theorem mem_of_sv {x : ℝ} {p n : Pv} (h : Sv.Mem x (Sv.sub (Sv.ofPv p) (Sv.ofPv n)))
    (hx : 0 ≤ x) : Pv.Mem x (Pv.sub p n) := by
  have hS : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  obtain ⟨h1, h2⟩ := h
  dsimp only [Sv.sub, Sv.ofPv] at h1 h2
  push_cast at h1 h2
  have e1 : ((p.lo : ℝ) - n.hi) / Sc = (p.lo : ℝ) / Sc - (n.hi : ℝ) / Sc := sub_div _ _ _
  have e2 : ((p.hi : ℝ) - n.lo) / Sc = (p.hi : ℝ) / Sc - (n.lo : ℝ) / Sc := sub_div _ _ _
  refine ⟨?_, ?_⟩
  · change (((p.lo - n.hi : ℕ)) : ℝ) / Sc ≤ x
    have := div_le_div_of_nonneg_right (nat_sub_le p.lo n.hi) hS.le
    rw [← max_div_div_right hS.le, zero_div] at this
    exact this.trans (max_le hx h1)
  · change x ≤ (((p.hi - n.lo : ℕ)) : ℝ) / Sc
    have := div_le_div_of_nonneg_right (nat_sub_ge p.hi n.lo) hS.le
    refine le_trans ?_ this
    exact h2


theorem integral_Icc_half {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in Set.Icc (a / 2) (b / 2), f x = ∫ x in (a / 2)..(b / 2), f x := by
  rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]

section Bin

variable {Ys Ye : ℝ} {acc : Acc} {tS tE : Pv}

/- On a bin, `W = wp - e` with `wp` in the enclosure `btWp`. -/
theorem exists_wp (hYe : 0 < Ye) (hlt : Ye < Ys) (hS : Pv.Mem (tf Ys) tS)
    (hE : Pv.Mem (tf Ye) tE) {W : ℝ} (hW : W ∈ Set.Icc (uf Ys) (uf Ye)) :
    ∃ wp, Pv.Mem wp (btWp tS tE) ∧ W = wp - (sg0 / xi0 - mu0) := by
  obtain ⟨y, hy, rfl⟩ := exists_y_of_mem hYe hlt.le hW.1 hW.2
  refine ⟨sg0 / xi0 * tf y, ?_, by rw [uf_eq_tf]⟩
  have hy0 : 0 < y := lt_of_lt_of_le hYe hy.1
  have h1 := mem_mul memK hS
  have h2 := mem_mul memK hE
  have hk : 0 ≤ sg0 / xi0 := by norm_num
  refine mem_between h1 h2 ?_ ?_
  · exact mul_le_mul_of_nonneg_left (tf_anti hy0 hy.2) hk
  · exact mul_le_mul_of_nonneg_left (tf_anti hYe hy.1) hk



theorem psi1_bound (hYe : 0 < Ye) (hlt : Ye < Ys) (hS : Pv.Mem (tf Ys) tS)
    (hE : Pv.Mem (tf Ye) tE)
    (hC : ∀ W ∈ Set.Icc (uf Ys) (uf Ye), CrudeAt acc W) :
    ∀ W ∈ Set.Icc (uf Ys) (uf Ye), |Psi' W| ≤ ((btP1 acc tS tE).hi : ℝ) / Sc := by
  intro W hW
  obtain ⟨wp, hwp, hWe⟩ := exists_wp hYe hlt hS hE hW
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hC W hW
  have hg : Pv.Mem (gg W) (btG acc) := ⟨c1, c2⟩
  have hA : Pv.Mem (Aw W) (btA acc) := ⟨c3, c4⟩
  have hB : Pv.Mem (Bw W) (btB acc) := ⟨c5, c6⟩
  have hpos : Pv.Mem (lam0 * wp * gg W + lam0 * (sg0 / xi0 - mu0) * Aw W + lam0 * Bw W * 2)
      (btPos1 acc tS tE) := by
    have h3 := mem_mulNat (mem_mul memLam hB) 2
    push_cast at h3
    exact mem_add (mem_add (mem_mul (mem_mul memLam hwp) hg)
      (mem_mul (mem_mul memLam memEdge) hA)) h3
  have hneg : Pv.Mem (lam0 * (sg0 / xi0 - mu0) * gg W + Aw W + lam0 * wp * Aw W)
      (btNeg1 acc tS tE) :=
    mem_add (mem_add (mem_mul (mem_mul memLam memEdge) hg) hA) (mem_mul (mem_mul memLam hwp) hA)
  have e : Psi' W = (lam0 * wp * gg W + lam0 * (sg0 / xi0 - mu0) * Aw W + lam0 * Bw W * 2) -
      (lam0 * (sg0 / xi0 - mu0) * gg W + Aw W + lam0 * wp * Aw W) := by
    unfold Psi'; rw [hWe]; ring
  rw [e]
  exact abs_sub_le_absSub hpos hneg

theorem psi2_bound (hYe : 0 < Ye) (hlt : Ye < Ys) (hS : Pv.Mem (tf Ys) tS)
    (hE : Pv.Mem (tf Ye) tE)
    (hC : ∀ W ∈ Set.Icc (uf Ys) (uf Ye), CrudeAt acc W) :
    ∀ W ∈ Set.Icc (uf Ys) (uf Ye), |Psi2 W| ≤
      lam0 * ((btWmax tS tE : ℝ) / Sc) * ((acc.g1hi : ℝ) / Sc) +
        (absSub (btPos2 acc tS tE) (btNeg2 acc tS tE) : ℝ) / Sc := by
  intro W hW
  obtain ⟨wp, hwp, hWe⟩ := exists_wp hYe hlt hS hE hW
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hC W hW
  have hS' : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  have hg : Pv.Mem (gg W) (btG acc) := ⟨c1, c2⟩
  have hA : Pv.Mem (Aw W) (btA acc) := ⟨c3, c4⟩
  have hB : Pv.Mem (Bw W) (btB acc) := ⟨c5, c6⟩
  have hl2 : Pv.Mem (lam0 * lam0) btLam2 := mem_mul memLam memLam
  have hpos : Pv.Mem (lam0 * lam0 * (sg0 / xi0 - mu0) * gg W + lam0 * Aw W * 2 +
      lam0 * lam0 * wp * Aw W) (btPos2 acc tS tE) := by
    have h3 := mem_mulNat (mem_mul memLam hA) 2
    push_cast at h3
    exact mem_add (mem_add (mem_mul (mem_mul hl2 memEdge) hg) h3) (mem_mul (mem_mul hl2 hwp) hA)
  have hneg : Pv.Mem (lam0 * lam0 * wp * gg W + lam0 * lam0 * (sg0 / xi0 - mu0) * Aw W +
      lam0 * lam0 * Bw W * 2) (btNeg2 acc tS tE) := by
    have h3 := mem_mulNat (mem_mul hl2 hB) 2
    push_cast at h3
    exact mem_add (mem_add (mem_mul (mem_mul hl2 hwp) hg) (mem_mul (mem_mul hl2 memEdge) hA)) h3
  have e : Psi2 W = lam0 * W * gg' W +
      ((lam0 * lam0 * (sg0 / xi0 - mu0) * gg W + lam0 * Aw W * 2 + lam0 * lam0 * wp * Aw W) -
       (lam0 * lam0 * wp * gg W + lam0 * lam0 * (sg0 / xi0 - mu0) * Aw W +
        lam0 * lam0 * Bw W * 2)) := by
    unfold Psi2; rw [hWe]; ring
  rw [e]
  have hrest := abs_sub_le_absSub hpos hneg
  have hWabs : |W| ≤ (btWmax tS tE : ℝ) / Sc := by
    rw [hWe]
    have hwp0 := hwp.nonneg
    have he0 := memEdge.nonneg
    have h1 : wp ≤ (btWmax tS tE : ℝ) / Sc := by
      refine hwp.2.trans (nat_div_le ?_)
      exact le_max_left _ _
    have h2 : (sg0 / xi0 - mu0) ≤ (btWmax tS tE : ℝ) / Sc :=
      memEdge.2.trans (nat_div_le (le_max_right _ _))
    rw [abs_le]
    constructor <;> linarith
  have hgp : |gg' W| ≤ (acc.g1hi : ℝ) / Sc := c7
  have hlamW : |lam0 * W * gg' W| ≤ lam0 * ((btWmax tS tE : ℝ) / Sc) * ((acc.g1hi : ℝ) / Sc) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ lam0)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hWabs (by norm_num)) hgp (abs_nonneg _)
      (by positivity)
  calc _ ≤ |lam0 * W * gg' W| + _ := abs_add_le _ _
    _ ≤ _ := add_le_add hlamW hrest

theorem a1_bound (hC : ∀ W ∈ Set.Icc (uf Ys) (uf Ye), CrudeAt acc W) :
    ∀ W ∈ Set.Icc (uf Ys) (uf Ye),
      |lam0 * (gg W - Aw W)| ≤ lam0 * ((absSub (btG acc) (btA acc) : ℝ) / Sc) := by
  intro W hW
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hC W hW
  have hg : Pv.Mem (gg W) (btG acc) := ⟨c1, c2⟩
  have hA : Pv.Mem (Aw W) (btA acc) := ⟨c3, c4⟩
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ lam0)]
  exact mul_le_mul_of_nonneg_left (abs_sub_le_absSub hg hA) (by norm_num)



theorem binTerms_sound (hYe : 0 < Ye) (hlt : Ye < Ys) (hS : Pv.Mem (tf Ys) tS)
    (hE : Pv.Mem (tf Ye) tE)
    (hinv : AccInv (uf Ys) (uf Ye) (Set.Icc (uf Ys) (uf Ye)) acc)
    (hok : (binTerms acc tS tE).2.2 = true) :
    ((binTerms acc tS tE).1 : ℝ) / Sc ≤ ∫ x in (uf Ys / 2)..(uf Ye / 2), gh x ^ 2 / fh x ∧
      ∫ x in (uf Ys / 2)..(uf Ye / 2), gh x ^ 2 / fh x ≤ ((binTerms acc tS tE).2.1 : ℝ) / Sc := by
  obtain ⟨hP, hSi, hC⟩ := hinv
  simp only [binTerms, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨-, hMlo⟩, hAlo⟩ := hok
  have hab : uf Ys < uf Ye := uf_strictAnti hYe hlt
  have hS' : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  -- the width of the bin
  have hT : Pv.Mem (uf Ye - uf Ys) (btT tS tE) := by
    rw [uf_sub_eq]; exact mem_mul memK (mem_sub hE hS (tf_anti hYe hlt.le))
  -- increment of `P`
  have hx0 : 0 ≤ Pw (uf Ye) - Pw (uf Ys) := by
    have := Pw_diff_ge hab.le (Alo := 0) (fun W hW => Aw_nonneg W)
    simpa using this
  have hM0 := mem_of_sv hP hx0
  have hMlow : Pv.Mem ((uf Ye - uf Ys) * ((acc.Alo : ℝ) / Sc))
      (Pv.mul (btT tS tE) ⟨acc.Alo, acc.Alo⟩) := mem_mul hT ⟨le_rfl, le_rfl⟩
  have hMhigh : Pv.Mem ((uf Ye - uf Ys) * ((acc.Ahi : ℝ) / Sc))
      (Pv.mul (btT tS tE) ⟨acc.Ahi, acc.Ahi⟩) := mem_mul hT ⟨le_rfl, le_rfl⟩
  have hlo := Pw_diff_ge (a := uf Ys) (b := uf Ye) (Alo := (acc.Alo : ℝ) / Sc) hab.le
    (fun W hW => (hC W hW).2.2.1)
  have hhi := Pw_diff_le (a := uf Ys) (b := uf Ye) (Ahi := (acc.Ahi : ℝ) / Sc) hab.le
    (fun W hW => (hC W hW).2.2.2.1)
  have hM : Pv.Mem (Pw (uf Ye) - Pw (uf Ys)) (btM acc tS tE) :=
    mem_inter hM0 (mem_between hMlow hMhigh hlo hhi)
  have hxpos : 0 < Pw (uf Ye) - Pw (uf Ys) := by
    refine lt_of_lt_of_le ?_ hM.1
    have : (0 : ℝ) < (btM acc tS tE).lo := by exact_mod_cast hMlo
    positivity
  -- increment of `Ψ`
  have hD := mem_abs_sv hSi
  have hDD : Pv.Mem (|Psi (uf Ye) - Psi (uf Ys)| * |Psi (uf Ye) - Psi (uf Ys)|)
      (Pv.mul (btD acc) (btD acc)) := mem_mul hD hD
  have hy2 : |Psi (uf Ye) - Psi (uf Ys)| * |Psi (uf Ye) - Psi (uf Ys)| =
      (Psi (uf Ye) - Psi (uf Ys)) ^ 2 := by rw [abs_mul_abs_self]; ring
  rw [hy2] at hDD
  have hLow : Pv.Mem (4 * (Psi (uf Ye) - Psi (uf Ys)) ^ 2 / (Pw (uf Ye) - Pw (uf Ys)))
      (btLow acc tS tE) := by
    have := mem_div (mem_mulNat hDD 4) hM hMlo
    have e : 4 * (Psi (uf Ye) - Psi (uf Ys)) ^ 2 / (Pw (uf Ye) - Pw (uf Ys)) =
        (Psi (uf Ye) - Psi (uf Ys)) ^ 2 * ((4 : ℕ) : ℝ) / (Pw (uf Ye) - Pw (uf Ys)) := by
      push_cast; ring
    rw [e]; exact this
  -- oscillation of `rW`
  have hAlo' : (0 : ℝ) < (acc.Alo : ℝ) / Sc := by
    have : (0 : ℝ) < acc.Alo := by exact_mod_cast hAlo
    positivity
  have hP1 := psi1_bound hYe hlt hS hE hC
  have hP2 := psi2_bound hYe hlt hS hE hC
  have hA1 := a1_bound (Ys := Ys) (Ye := Ye) hC
  have hosc := rW_osc (a := uf Ys) (b := uf Ye) hab.le hAlo' (fun W hW => (hC W hW).2.2.1)
    hP1 hP2 hA1
  set P1 : ℝ := ((btP1 acc tS tE).hi : ℝ) / Sc with hP1def
  set P2 : ℝ := lam0 * ((btWmax tS tE : ℝ) / Sc) * ((acc.g1hi : ℝ) / Sc) +
    (absSub (btPos2 acc tS tE) (btNeg2 acc tS tE) : ℝ) / Sc with hP2def
  set A1 : ℝ := lam0 * ((absSub (btG acc) (btA acc) : ℝ) / Sc) with hA1def
  set Alo : ℝ := (acc.Alo : ℝ) / Sc with hAlodef
  have hP2m : Pv.Mem P2 (btP2 acc tS tE) := by
    refine mem_add (mem_mul (mem_mul memLam ⟨le_rfl, le_rfl⟩) ⟨le_rfl, le_rfl⟩) ⟨le_rfl, le_rfl⟩
  have hP1m : Pv.Mem P1 (btP1 acc tS tE) := ⟨le_rfl, le_rfl⟩
  have hA1m : Pv.Mem A1 (btA1 acc) := mem_mul memLam ⟨le_rfl, le_rfl⟩
  have hAm : Pv.Mem Alo (btAlo acc) := ⟨le_rfl, le_rfl⟩
  have hRm : Pv.Mem ((P2 / Alo + P1 * A1 / (Alo * Alo)) * ((2 : ℕ) : ℝ)) (btR acc tS tE) :=
    mem_mulNat (mem_add (mem_div hP2m hAm hAlo) (mem_divSq (mem_mul hP1m hA1m) hAlo)) 2
  have hρm := mem_mul hRm hT
  set ρ : ℝ := 2 * (P2 / Alo + P1 * A1 / Alo ^ 2) * (uf Ye - uf Ys) with hρdef
  have hρe : (P2 / Alo + P1 * A1 / (Alo * Alo)) * ((2 : ℕ) : ℝ) * (uf Ye - uf Ys) = ρ := by
    rw [hρdef]; push_cast; ring
  rw [hρe] at hρm
  have hρ0 : 0 ≤ ρ := hρm.nonneg
  have hρ2 := mem_mul hρm hρm
  have hUp : Pv.Mem (4 * (Psi (uf Ye) - Psi (uf Ys)) ^ 2 / (Pw (uf Ye) - Pw (uf Ys)) +
      (Pw (uf Ye) - Pw (uf Ys)) * (ρ * ρ)) (btUp acc tS tE) :=
    mem_add hLow (mem_mul hM hρ2)
  have hbl := bin_lower_W hab hxpos
  have hbu := bin_upper_W hab hxpos hρ0 hosc
  rw [integral_Icc_half hab.le] at hbl hbu
  refine ⟨?_, ?_⟩
  · exact (hLow.1).trans hbl
  · refine hbu.trans ?_
    have := hUp.2
    have e : (Pw (uf Ye) - Pw (uf Ys)) * ρ ^ 2 = (Pw (uf Ye) - Pw (uf Ys)) * (ρ * ρ) := by ring
    rw [e]; exact this



/- Invariant at bin boundaries. -/
def BinInv (Ws : ℝ) (ps : PS) (lo up : ℕ) : Prop :=
  NodeSound ps.la ps.na ∧ Pv.Mem (Aw (Wl ps.la)) ps.A ∧ Pv.Mem (Bw (Wl ps.la)) ps.B ∧
    Ws ≤ Wl ps.la ∧ ps.acc = Acc.zero ∧
    (lo : ℝ) / Sc ≤ ∫ x in (Ws / 2)..(Wl ps.la / 2), gh x ^ 2 / fh x ∧
    ∫ x in (Ws / 2)..(Wl ps.la / 2), gh x ^ 2 / fh x ≤ (up : ℝ) / Sc

theorem runBinsGo_ok_mono : ∀ (bs : List ℕ) (ps : PS) (lo up : ℕ) (ok : Bool),
    (runBinsGo bs ps lo up ok).2.2.2 = true → ok = true := by
  intro bs
  induction bs with
  | nil => intro ps lo up ok h; exact h
  | cons n bs ih =>
    intro ps lo up ok h
    have := ih _ _ _ _ h
    simp only [Bool.and_eq_true] at this
    exact this.1.1

theorem integrable_F_interval (a b : ℝ) :
    IntervalIntegrable (fun x => gh x ^ 2 / fh x) volume a b :=
  integrable_F.intervalIntegrable

theorem runBinsGo_sound {Ws : ℝ} : ∀ (bs : List ℕ) (ps : PS) (lo up : ℕ) (ok : Bool),
    BinInv Ws ps lo up → (runBinsGo bs ps lo up ok).2.2.2 = true →
    BinInv Ws (runBinsGo bs ps lo up ok).1 (runBinsGo bs ps lo up ok).2.1
      (runBinsGo bs ps lo up ok).2.2.1 ∧
    (runBinsGo bs ps lo up ok).1.ls = ps.ls.drop bs.sum ∧ bs.sum ≤ ps.ls.length := by
  intro bs
  induction bs with
  | nil =>
    intro ps lo up ok h _
    exact ⟨h, rfl, Nat.zero_le _⟩
  | cons n bs ih =>
    intro ps lo up ok h hok
    obtain ⟨hna, hA, hB, hWs, hacc0, hlo, hup⟩ := h
    have hdef : runBinsGo (n :: bs) ps lo up ok =
        runBinsGo bs { runPanels n ps with acc := Acc.zero }
          (lo + (binTerms (runPanels n ps).acc ps.na.t (runPanels n ps).na.t).1)
          (up + (binTerms (runPanels n ps).acc ps.na.t (runPanels n ps).na.t).2.1)
          (ok && (binTerms (runPanels n ps).acc ps.na.t (runPanels n ps).na.t).2.2 &&
            decide (0 < n)) := rfl
    rw [hdef] at hok ⊢
    have hok1 := runBinsGo_ok_mono bs _ _ _ _ hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok1
    obtain ⟨⟨-, htt2⟩, hn⟩ := hok1
    have hacc_ok : (runPanels n ps).acc.ok = true := by
      simp only [binTerms, Bool.and_eq_true, decide_eq_true_eq] at htt2
      exact htt2.1.1
    have hinv : PSInv (Wl ps.la) ∅ ps :=
      ⟨hna, hA, hB, by rw [hacc0]; exact accInv_zero _, Or.inr rfl, le_rfl⟩
    obtain ⟨S', hS', hdrop, hlen, hW, hWlt⟩ := runPanels_sound n ps ∅ hinv hacc_ok
    have hstrict := hWlt hn
    obtain ⟨hna', hA', hB', hacc', hcov', hWs'⟩ := hS'
    have hsub : Set.Icc (Wl ps.la) (Wl (runPanels n ps).la) ⊆ S' := by
      rcases hcov' with h | h
      · exact h
      · exact absurd h (ne_of_gt hstrict)
    have hinv2 : AccInv (uf (Yl ps.la)) (uf (Yl (runPanels n ps).la))
        (Set.Icc (uf (Yl ps.la)) (uf (Yl (runPanels n ps).la))) (runPanels n ps).acc :=
      ⟨hacc'.1, hacc'.2.1, fun W hW => hacc'.2.2 W (hsub hW)⟩
    have hlt : Yl (runPanels n ps).la < Yl ps.la := by
      by_contra hcon
      have := uf_anti (Yl_pos ps.la) (not_lt.1 hcon)
      exact absurd hstrict (not_lt.2 this)
    have hbin := binTerms_sound (Yl_pos _) hlt hna.2.1 hna'.2.1 hinv2 htt2
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (integrable_F_interval (Ws / 2) (Wl ps.la / 2))
      (integrable_F_interval (Wl ps.la / 2) (Wl (runPanels n ps).la / 2))
    have hS0 : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
    have hWle : Ws ≤ Wl (runPanels n ps).la := hWs.trans hstrict.le
    have hbin' : BinInv Ws { runPanels n ps with acc := Acc.zero }
        (lo + (binTerms (runPanels n ps).acc ps.na.t (runPanels n ps).na.t).1)
        (up + (binTerms (runPanels n ps).acc ps.na.t (runPanels n ps).na.t).2.1) := by
      refine ⟨hna', hA', hB', hWle, rfl, ?_, ?_⟩
      · change _ ≤ ∫ x in (Ws / 2)..(uf (Yl (runPanels n ps).la) / 2), gh x ^ 2 / fh x
        simp only [Wl] at hlo hadd
        push_cast
        rw [add_div]
        linarith [hbin.1]
      · change ∫ x in (Ws / 2)..(uf (Yl (runPanels n ps).la) / 2), gh x ^ 2 / fh x ≤ _
        simp only [Wl] at hup hadd
        push_cast
        rw [add_div]
        linarith [hbin.2]
    obtain ⟨hres, hls, hlen2⟩ := ih _ _ _ _ hbin' hok
    refine ⟨hres, ?_, ?_⟩
    · rw [hls]
      change (runPanels n ps).ls.drop bs.sum = _
      rw [hdrop, List.drop_drop]
      simp [List.sum_cons]
    · have : (runPanels n ps).ls.length = ps.ls.length - n := by rw [hdrop]; simp
      simp only [List.sum_cons]
      change n + bs.sum ≤ _
      have h2 : bs.sum ≤ (runPanels n ps).ls.length := hlen2
      omega

end Bin

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Num

end

end CertBin

section Init

/-! # Initial bounds for the recursion

Far to the left of the mode `gg` is increasing, so `Aw W ≤ gg W` and `Bw W ≤ gg W / λ`
there.
-/


open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Half

open Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore
open Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Conv

theorem integral_pdf_eq_one : ∫ s, exponentialPDFReal lam0 s = 1 := by
  have h := integral_w_mul lam0 (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h]
  have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := lam0) one_pos (by norm_num)
  simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] at this
  rw [integral_const_mul, this]
  norm_num

theorem integral_pdf_mul_s : ∫ s, exponentialPDFReal lam0 s * s = 1 / lam0 := by
  have h := integral_w_mul lam0 (fun s => s)
  rw [h]
  have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := lam0) (by norm_num) (by norm_num)
  have e : ((2 : ℝ) - 1) = 1 := by norm_num
  simp only [e, Real.rpow_one, Real.Gamma_two, mul_one] at this
  have e2 : ∫ s in Set.Ioi (0 : ℝ), lam0 * Real.exp (-(lam0 * s)) * s =
      lam0 * ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-(lam0 * s)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
    ring
  rw [e2, this, Real.rpow_two]
  field_simp


theorem integral_pdf_mul_sq : ∫ s, exponentialPDFReal lam0 s * s ^ 2 = 2 / lam0 ^ 2 := by
  have h := integral_w_mul lam0 (fun s => s ^ 2)
  rw [h]
  have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := lam0) (by norm_num) (by norm_num)
  have e : ((3 : ℝ) - 1) = 2 := by norm_num
  have e3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  simp only [e, e3] at this
  have e2 : ∫ s in Set.Ioi (0 : ℝ), lam0 * Real.exp (-(lam0 * s)) * s ^ 2 =
      lam0 * ∫ s in Set.Ioi (0 : ℝ), s ^ (2 : ℝ) * Real.exp (-(lam0 * s)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
    rw [show (s : ℝ) ^ (2 : ℝ) = s ^ 2 by norm_cast]
    ring
  rw [e2, this, show ((1 : ℝ) / lam0) ^ (3 : ℝ) = (1 / lam0) ^ 3 by norm_cast]
  field_simp

theorem pe_anti {a y0 y : ℝ} (ha : 0 < a) (hy0 : a ≤ y0) (hy : y0 ≤ y) :
    y ^ a * Real.exp (-y) ≤ y0 ^ a * Real.exp (-y0) := by
  have hy0p : 0 < y0 := lt_of_lt_of_le ha hy0
  have hyp : 0 < y := lt_of_lt_of_le hy0p hy
  rw [Real.rpow_def_of_pos hyp, Real.rpow_def_of_pos hy0p, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := Real.log_le_sub_one_of_pos (div_pos hyp hy0p)
  rw [Real.log_div hyp.ne' hy0p.ne'] at h1
  have h2 : a * (Real.log y - Real.log y0) ≤ a * (y / y0 - 1) :=
    mul_le_mul_of_nonneg_left h1 ha.le
  have h3 : a * (y / y0 - 1) ≤ y - y0 := by
    have : a * (y / y0 - 1) = a / y0 * (y - y0) := by field_simp
    rw [this]
    have h4 : a / y0 ≤ 1 := (div_le_one hy0p).2 hy0
    nlinarith [sub_nonneg.2 hy]
  nlinarith

theorem gg_eq_zero_of_nonpos {v : ℝ} (h : xi0 / sg0 * v + (1 - xi0 * mu0 / sg0) ≤ 0) :
    gg v = 0 := by
  unfold gg gev gc
  rw [ite_eq_right (not_lt.2 h)]; simp

theorem exists_y_uf {v : ℝ} (h : 0 < xi0 / sg0 * v + (1 - xi0 * mu0 / sg0)) :
    ∃ y, 0 < y ∧ uf y = v := by
  set t := xi0 / sg0 * v + (1 - xi0 * mu0 / sg0) with ht
  refine ⟨t ^ (-(1 / xi0)), Real.rpow_pos_of_pos h _, ?_⟩
  rw [uf_eq, tf]
  rw [← Real.rpow_mul h.le]
  have : -(1 / xi0) * -xi0 = 1 := by field_simp
  rw [this, Real.rpow_one, ht]
  field_simp
  ring

theorem gg_le_of_le {y0 : ℝ} (hy0 : 1 + xi0 ≤ y0) :
    ∀ v ≤ uf y0, gg v ≤ gg (uf y0) := by
  intro v hv
  have hy0p : 0 < y0 := lt_of_lt_of_le (by norm_num [xi0]) hy0
  by_cases ht : 0 < xi0 / sg0 * v + (1 - xi0 * mu0 / sg0)
  · obtain ⟨y, hy, rfl⟩ := exists_y_uf ht
    have hyy : y0 ≤ y := by
      by_contra hc
      have := uf_strictAnti hy (not_le.1 hc)
      linarith
    rw [gg_uf hy, gg_uf hy0p]
    have := pe_anti (a := 1 + xi0) (by norm_num [xi0]) hy0 hyy
    have hs : (0 : ℝ) < sg0 := by norm_num [sg0]
    exact div_le_div_of_nonneg_right this hs.le
  · rw [gg_eq_zero_of_nonpos (not_lt.1 ht)]
    exact gg_nonneg _

theorem Aw_le_of {W G : ℝ} (hG : ∀ v ≤ W, gg v ≤ G) : Aw W ≤ G := by
  unfold Aw cv0
  have h1 : Integrable (fun s => exponentialPDFReal lam0 s * gg (W - s)) :=
    integrable_cv0 (by norm_num) (measurable_of_hasDerivAt hasDerivAt_gg) (fun x => by
      rw [abs_of_nonneg (gg_nonneg x)]; exact (le_abs_self _).trans (abs_gg_le x)) W
  have h2 : Integrable (fun s => exponentialPDFReal lam0 s * G) :=
    (integrable_exponentialPDFReal (by norm_num)).mul_const G
  have := integral_mono h1 h2 (fun s => by
    simp only
    by_cases hs : 0 ≤ s
    · exact mul_le_mul_of_nonneg_left (hG _ (by linarith)) (exponentialPDFReal_nonneg' (by
        norm_num) s)
    · rw [exponentialPDFReal_eq, ite_eq_right hs]; simp)
  rw [integral_mul_const, integral_pdf_eq_one, one_mul] at this
  exact this

theorem Bw_le_of {W G : ℝ} (hG : ∀ v ≤ W, gg v ≤ G) : Bw W ≤ G / lam0 := by
  unfold Bw cv1
  have h1 : Integrable (fun s => exponentialPDFReal lam0 s * (s * gg (W - s))) :=
    integrable_cv1 (by norm_num) (measurable_of_hasDerivAt hasDerivAt_gg) (fun x => by
      rw [abs_of_nonneg (gg_nonneg x)]; exact (le_abs_self _).trans (abs_gg_le x)) W
  have h2 : Integrable (fun s => exponentialPDFReal lam0 s * s * G) := by
    have := (integrable_mul_exponentialPDFReal (r := lam0) (by norm_num)).mul_const G
    refine this.congr (Eventually.of_forall fun s => ?_)
    simp only; ring
  have := integral_mono h1 h2 (fun s => by
    simp only
    by_cases hs : 0 ≤ s
    · have := hG (W - s) (by linarith)
      have hp := exponentialPDFReal_nonneg' (r := lam0) (by norm_num) s
      calc exponentialPDFReal lam0 s * (s * gg (W - s)) ≤ exponentialPDFReal lam0 s * (s * G) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this hs) hp
        _ = _ := by ring
    · rw [exponentialPDFReal_eq, ite_eq_right hs]; simp)
  rw [integral_mul_const, integral_pdf_mul_s] at this
  calc _ ≤ _ := this
    _ = G / lam0 := by field_simp

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Half

end

end Init

section CertChain

/-! # Soundness of the whole certificate run -/


open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Num

open Pv Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Half

/- Invariant of a checkpoint state. -/
def StInv (Ws : ℝ) (st : St) : Prop :=
  Pv.Mem (Aw (Wl st.la)) st.A ∧ Pv.Mem (Bw (Wl st.la)) st.B ∧ Ws ≤ Wl st.la ∧
    (st.lo : ℝ) / Sc ≤ ∫ x in (Ws / 2)..(Wl st.la / 2), gh x ^ 2 / fh x ∧
    ∫ x in (Ws / 2)..(Wl st.la / 2), gh x ^ 2 / fh x ≤ (st.up : ℝ) / Sc

theorem initSt_sound (l0 : ℤ) (hok : (initSt l0).ok = true) :
    Pv.Mem (Aw (Wl l0)) (initSt l0).A ∧ Pv.Mem (Bw (Wl l0)) (initSt l0).B := by
  simp only [initSt, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨h1, h2⟩ := hok
  have hn := mkNode_sound l0
  have hy0 : 1 + xi0 ≤ Yl l0 :=
    memXi1.2.trans ((nat_div_le h2).trans hn.1.1)
  have hy0p : 0 < Yl l0 := Yl_pos l0
  have hg : Pv.Mem (gg (Wl l0)) (Pv.div (Pv.mul (mkNode l0).y (mkNode l0).eny)
      (Pv.mul cSg (mkNode l0).t)) := by
    unfold Wl
    rw [gg_uf_eq_t hy0p]
    exact mem_div (mem_mul hn.1 hn.2.2) (mem_mul memSg hn.2.1) h1
  have hmono := gg_le_of_le hy0
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · change ((0 : ℕ) : ℝ) / Sc ≤ Aw (Wl l0)
    simpa using Aw_nonneg (Wl l0)
  · exact (Aw_le_of (W := Wl l0) (G := gg (Wl l0)) (fun v hv => hmono v hv)).trans hg.2
  · change ((0 : ℕ) : ℝ) / Sc ≤ Bw (Wl l0)
    simpa using Bw_nonneg (Wl l0)
  · have := Bw_le_of (W := Wl l0) (G := gg (Wl l0)) (fun v hv => hmono v hv)
    refine this.trans ?_
    exact (mem_div hg memLam cLam_lo_pos).2


theorem runBurn_sound (ls : List ℤ) (n : ℕ) (st : St) (hA : Pv.Mem (Aw (Wl st.la)) st.A)
    (hB : Pv.Mem (Bw (Wl st.la)) st.B) (hlo : st.lo = 0) (hup : st.up = 0)
    (hok : (runBurn ls n st).ok = true) :
    StInv (Wl (runBurn ls n st).la) (runBurn ls n st) := by
  have hna := mkNode_sound st.la
  have hok' := hok
  simp only [runBurn, Bool.and_eq_true] at hok'
  obtain ⟨⟨-, hacc⟩, -⟩ := hok'
  have hinv : PSInv (Wl st.la) ∅ ⟨ls, st.la, mkNode st.la, st.A, st.B, Acc.zero⟩ :=
    ⟨hna, hA, hB, accInv_zero _, Or.inr rfl, le_rfl⟩
  obtain ⟨S', hS', -⟩ := runPanels_sound n _ ∅ hinv hacc
  obtain ⟨-, hA', hB', -⟩ := hS'
  refine ⟨hA', hB', le_rfl, ?_, ?_⟩ <;>
  · simp only [runBurn, hlo, hup]
    simp

theorem runChunk_sound {Ws : ℝ} (ls : List ℤ) (bs : List ℕ) (st : St) (hinv : StInv Ws st)
    (hok : (runChunk ls bs st).ok = true) : StInv Ws (runChunk ls bs st) := by
  obtain ⟨hA, hB, hWs, hlo, hup⟩ := hinv
  have hok' := hok
  simp only [runChunk, Bool.and_eq_true] at hok'
  obtain ⟨hr, -⟩ := hok'
  have hbin : BinInv Ws ⟨ls, st.la, mkNode st.la, st.A, st.B, Acc.zero⟩ st.lo st.up :=
    ⟨mkNode_sound st.la, hA, hB, hWs, rfl, hlo, hup⟩
  obtain ⟨⟨-, hA', hB', hWs', -, hlo', hup'⟩, -⟩ := runBinsGo_sound bs _ _ _ st.ok hbin hr
  exact ⟨hA', hB', hWs', hlo', hup'⟩

set_option linter.flexible false in
theorem verifyChunks_sound {Ws : ℝ} : ∀ (l lc b bc sts : List ℕ) (st stf : St),
    verifyChunks l lc b bc sts st = some stf → StInv Ws st → st.ok = true →
    StInv Ws stf ∧ stf.ok = true := by
  intro l
  induction l with
  | nil =>
    intro lc b bc sts st stf h hinv hok
    cases lc <;> cases b <;> cases bc <;> simp [verifyChunks] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨hinv, hok⟩
  | cons x l ih =>
    intro lc b bc sts st stf h hinv hok
    cases lc with
    | nil => simp [verifyChunks] at h
    | cons y lc =>
    cases b with
    | nil => simp [verifyChunks] at h
    | cons z b =>
    cases bc with
    | nil => simp [verifyChunks] at h
    | cons w bc =>
    simp only [verifyChunks] at h
    split_ifs at h with he
    · have hok' : (runChunk (decodeInts x y) (decodeBins z w) st).ok = true := by
        rw [he]; rfl
      exact ih lc b bc _ _ _ h (he ▸ (runChunk_sound _ _ st hinv hok')) rfl

theorem runCert_sound (l0 : ℤ) (burnL burnN : ℕ) (chL chLc chB chBc sts : List ℕ) (stf : St)
    (h : runCert l0 burnL burnN chL chLc chB chBc sts = some stf) :
    ∃ Ws, Ws = Wl (stOfWords (sts.take 7)).la ∧ StInv Ws stf ∧ stf.ok = true := by
  simp only [runCert] at h
  split_ifs at h with hb
  · have hok1 : (stOfWords (sts.take 7)).ok = true := rfl
    have hburn_ok : (runBurn (decodeInts burnL burnN) burnN (initSt l0)).ok = true := by
      rw [hb]; exact hok1
    have hinit : (initSt l0).ok = true := by
      simp only [runBurn, Bool.and_eq_true] at hburn_ok
      exact hburn_ok.1.1
    have hinit' := initSt_sound l0 hinit
    have hs := runBurn_sound (decodeInts burnL burnN) burnN (initSt l0) hinit'.1 hinit'.2 rfl rfl
      hburn_ok
    rw [hb] at hs
    exact ⟨_, rfl, verifyChunks_sound _ _ _ _ _ _ _ h hs hok1⟩

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Num

end

end CertChain

section CertData

/-! # The certificate data for `I(1/2)`

The nodes, the bin structure and the checkpoint states are generated data; they are only ever
used as input of a computation that is checked by the kernel (and whose result is
independently proved sound), so nothing here needs to be trusted.
-/

set_option linter.style.longLine false


namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Num

set_option linter.style.longLine false in
def ckL0 : ℕ := 2538685948
set_option linter.style.longLine false in
def ckBurnL : ℕ := 11475056978490175616293289579349572253740023274042450022162023299718519467662281129566776400083938033012571007051370021729640495761191738094770214806714948393704636353310023111719334023385810910276874258
set_option linter.style.longLine false in
def ckBurnN : ℕ := 21
set_option linter.style.longLine false in
def ckLs : List ℕ := [17987858230597610912632636573754497606048730215982988330825917943761355596038286599172535849117411700441960101567473581288599396218772285536006829483239269696181123663026510522939314667054842242007039418064913626366884157130686774748783367702767095641411892272229317286944992125858645960727425893596909588287497640378572850458581404653369463978646234763991208658068401491730407676346082517804678999914756827210191810065655511686593246042152072311719172042445183465525092469375706253739725189130706954254695967078448916957213949743422061825935844013461571206249829233975695249201170223361731182962155680178811463673540, 17461380727459801827604451535609721117374370800040966920184728206404017253048686803151455863445059410154295837661332407447942817010797786266300625569967225581453427989095166710920396706931423905984833728794811202997363287570220342436851992182003209038050028373495497685970777067840589988545368741526767345549682359135612866720879136150646583182996391149869447372687332258263987990109411079605591681562548376054895000273019365235587797639467260209440547423167458225009657399067094053050559109613643479416418458271149391006222506351499149542983504311302261224989503341280225313938826411205144244948685559513292580114388, 16784504421226824272323494984226885143019858983710438186901914691967423990486025511930216043929993049680698261953062585917847609763228651304785499893931821705305752083759030057088393765408731587793286662139155754652182446816753658325574357235053029131687753872967551218015007487006768093525598431775336802516931848577058572408838846494695757392873495716493363398304651770547842471045322216952682401492465268817997000556451347595540045671142638004160716590989120260993586635797017853788851072842622420649710240640325358810459891435060484733815159307468312014084507254065721339257107092382558873897377730136034001599412, 16078109213322632958412031823338872852596284447484128889081533841140292711794459416333457926653858567818689377404991029775251324826705893294740575838684412372087173144111921569542772003121457156439726438961909129277342513488680790993182159923704396191297519497138390288006287168856499386884816798739981102826188814274011452635465097041262768722072358496643159931486674109057870550107270641430247160499223622620351790122335649260205877050875985515104294480205410010860381249664174291954631183040660553974948247877056186853505464666884302982248085224737276822011673108555232485966870132058282273273871941421427162630236, 15437877134568228286931148905628881232146202302193747822554897046309486286173411550522065829229740243110873270427212455330094087041707215500644555038707831678401551234956981376942572314116056940760061113700609542244731949021196718868394885031519624618280963715423386864616716820916594407243700721329768310106037432401085813835528399842788514737084612655980468621695247042669924983937899828752114125211940437574075319016438250405460759898010047516386107810589921433706623891151969577038846238715308296260284749497513184017888496877172277310176339758922480956836143638606191147159107562230574973659601367006629718970366, 15052810942746099016370667069241632993711160592023088990063540328050600186112617905327168517555973146155676336650832869135096813573030178679670387823771047395490568271993443244060257180498937014219039480345114574873524351263593840116940981707118544660278999848995243446413050728785635192150457047780570390226202435571031686385813950898396958460322203072513468409325498637135123505589454395326236122389283256629413593904212341739696230638584442283902398235467162070634691840417988781639373645404903803918285037235066732105477171800977274043643186495376286069400962478695804930999412451356584951234858501433775177323040, 14776544591412174212942818112634598219463538963905350166268038167862843277216197062862598524263333885190088649112976727125961935618834458966995884144486373445576873687552433701615409035920504405726714402594750568487449152357220780164197466953342428829825661584573367218949497000810160457863114361128719247405851762375156304378811623055578681117046295494023384639181530057027482273805881109972836674948586310021788800858597669397665273364242815402741236944536674714627169978951341587071064819174708778845736835707490224817921514722200277468400146368725545966174944804931198362792586417856252019582864230481861115360298, 14560950732045189908807979138809782444406703140987073132980316626989138549165304370511142297215674017836716669617756192834694466753280948821309114553753657739863593862368141231811431386704709934920108610097919439386786234976800876145471943599947048415397869390010814036566245662173637476676034598357235473434662772482648156486953189761175823344577148338245279708763526290446351305428936383184101729093270358621207056560581982093303896620102568317485525570521366155557451404994965072541607722004604198519060982158556218184709931080384313014454781971329069306220310031410863227586469798515459167000639594837211781392344, 14384120494902248602671073718020438353742634413786176049701921670943140599514158815652812770531189627621204398573104975135763607861518092696497427781890264655158146791015044898618495202592110506037623148900696300278770552997888024732477937677663526829228515531566191587901939308746508684823311303975533528272358522814553257601781772636908855298903732403323621604269754925017758520662196659184521730911123194578213834758404496592715271827983580423666290355720292984094850332566479680507573013728574022589897827721876574150418940194816954794384568055922610343172066966477977007630689384427909216663638935966399966883932, 14191685908296905021201011206372116211057080152883231955063310602063378692458941334294823293701553487234239869881665934884132211544527568571506106195622009500731500394953140807089740303068020759713563081093484385367710586919068440081950919510524299991978634207663742452390028850771012117563367566721276468772529219887359729508245812305068334055755408372608580419250084482378001331874050874108859650349034223422731599993254521300183877072644827657875691961574180576484779372109691018690693792836942048370627063368291640176814845036009049586277693065011615004746361796357848916372625942128480194628110325144741244344350, 13955846415350066763141252926184106631572849063438049765390494408063723750105994521109431490530630141505836340666039730153405159528329627541545262963134767550004220033079415683008313617197290650391311706509223036547832162522367980085443273079550958244697883461767690198735763663688342989693696841566728128717891144900713663342665684504759151553952430617965418976434410021696867645135066241494878808474955497872903745181088106498715256618511111598868334707100301232409645912205941146420568869975500820963445414863460625401245063668885446158085126398771119863492459235705866232432396893596969743777878512309326359759872, 13674550912679543073408848275718865099111411446260803622181502872200529124489503154364611586331934280933332307034388149831820897765739822730521842315029643327997832977706762498844067366034258266031093641057372151206155190338548017824001165549450594929580431427181177209205020017863993194383406742637314231509547795677516813260459997322987213813556900475565946117359385965283075657804043666487619515907288962840021333780379601843613879830595718645936602804827814468823039910631010671459025179432014595841955786045457584259650585233864522652541347732756508995033831551980358491746043921747819664369941093035887995294408, 13274651154788285485413377243867422327527256436591577046197266329474163366951249853785891652781564867755466652808642379359201119680389685782293778322272646492551255303194296997974823087780197790635923622243202826266004840296085891016161529316404487960031561041451650220555791078661226588702412494537564044493199375948716502707178541012504569357457795333837212725882198211423489858234736658142015496830939485506265685229164427764683262495293939052121696183893960426726600201379871517401743863879048519982801460390525388232670257090706985841050621945458715419095086773209557897219342243994497393497937125872153317811852, 12990921617510826571956353138967834090989918484436100856803454189947550501774951505932638576076697574161403725956268980945411932439626695492401390494886023538710978769070401049509037876431314457608842745275592893643559196115523684346199176272645633483763847380880672018865090825049021027442469479341755690228854730441545822107503559537750219500324476878300892557471246845393097593482703617810015034681693591008962886639986915482262014683972667959680539126431660083583369425923087959221203702941419584298366947774073123039986382551354268931954802647243745916109072696061628555668121816583397721034189452131260031657072, 12770834493813742151096595869944676700480190803192189563447909932289318060256739592024638350132784785553518614236350810986092800794285170933567383238343658879388297596055809244651665014759498769370854248863139655000736665595032737291632394924691343034985819988687861034345898514109890902776678105497374701030833512620297706523742420548209301849254707243440145068343370116820070299193393803504887695266341972568703266955018158526610462486505461541223230061643280974933337928070359201169504019541376101260738859432327669258005885079729376944689635667398898051627306926013615180406704618573222690518111690691214214995404, 12591002236012504480422299271009252184069769807756512374766624512080362427542162318656144457307249489641614169979280920166758659003185845772089070402189558748951240791969995226333570464663438718428184451675698641098665668909315975212764235820696073744098648328216800007698829902763242332673880197617301368611478593649632969874387439869608514000486743421234727230850956499061045791256547288059459173250602697994947057862378945402970988751466867851451105276677593484915641674438764165538346668348750503540000950547626210647755848847937383700481773574238096822196688282100041710344783114861746700391950827743211214330990, 12438950384774692879382500173914667158328629163881004635742531360629271116885520879673801238994842958847632129037831016472166485401287024357146141680111182791070553901405873494392095604521099159076377259370726642087898414900253672328179289570810041499569596381033742155144878950977062223201123005539932062759039861914145109070056398454732314724960040886541352013891636989659723789227400537091984334519408889084153465499423709496646306963290187052756316586327740575675474655845844166664116029945821682712907373005324954119634546409929824277218282654952339197642511132336486388180648488187987712064032420034567936161780, 12307232849569322780119532749189866887034537022014749165453071869261885721933199524955283423154595456711694301075249161972906122520056697289124400343311931777995152286659869657292570161421469349562782114561835651654504877078766637933422397298120039469773388232717940183964638314683125413049226437195425011631175205068035666447396833517254326100893205127791722300480305190902880479962156858997747727635139089908343600328140535235381849617939414786411167615914861720068037037207738106582433224405737679377990771603516790385480421413483115537575105130849275272536527036164814000430796775621119205781714900540526074043752, 12191046662201622440768849366000119393128182624417314156089183665748114422124071964248710331254104970268584854978720470454401890656986026756790681194418623697111886668234916801312438852004575268854210915288579128861825152662938775390286451005681034880041705659332389914270430862268989498222398652918940892456851255523479389022355050444499048038036798350566692055429031163173662328459606228835540531383252291273370749605953091703969787900225062304856208517893508725151064976061866368284848153112590369692848660264785234313250169466315273790203869831308941268508246807601965883256007458644285376546724068200534786052024, 12080946923262778720521982444201786817293879251284547926671236850927639266533308124487394667284251242846530039141107354101660465039550445862143233299482368848123784801933615210775016147010986711060536107678702360576001412337935923509562683088824443176911507300087380316403672563305762230423664440560071312697571361254710270420338278284153132361037805048470685826554460803226067721805313962059800166155486910220728045146063254056935672988243009891044714858432161043117421530718594398093963207649560258938584304644034163954860642516952559552551228636950968279810589122154552035755889794580531005753074316497230091968852, 11902115650022397513898853018156091130142095108600350315989697348069184199468096409806288207398314261969432763585738090925456074751939368127739322022671789026862571443870138413205943693608009561343864127917543742128092157595250188196560324468975598429323938595683533556497189384491573095648492221691027938394335077402965837817561689335602241462589012832634158634073500753190919213741684412926453881209626659435544041860246469987999337559538894510617288099451809397872429566325484047906166249217145794182494265713913199071433732673799546732133077295648810374024606117495265945631760593864416261831407567826869212211212, 11720562203212058548104454621880807106955944842606249525566595491719078115554727089186381606796589013146174711942863796065700799726667450732900331691951170311423648867767413223652937031399894419047421547577469018567541017607953830834377608983713415382695899822782843317644391696523492791020363797151292207057484796084303509491621053670075058093241134581892697498310210254392924187624527919143330000390170024779282692449906802515790448293000397162513668988150405668077968706849340570254986810775631779407103032683228344509743609850638348058495429808554528217490262844954550197027535708069150145933901963744982050489684, 11480216052522118207819969720589892169771582627682805162951992728618712227865448327409090337226446516892276502258697633843374197655613843826894664847984652706252206759867246660942651948356717188773922980324580285665228686674648003230256030505684140431850381793532396725270550311189821167591621791867575801164832271986854721139076296772155588129250183879465768889300503372201293702450631221182369315697475787186569076187365369585460877680847218392815730374890400371952028022550066910880496542569659338816309850197397431444852643196799379859676046019705190830962806655345865101174141942541220714209147530237287024533794, 11287098371755656973445022905615199233122405600572854798555114429441691270736228655183814844971451801974333213356460737112545085116549816153841583131618044479197695226921339583259798397333142442917084478368442348075541009270506344189840490083653269541045516379208279995000472449090826364443408577262042516115342448610366659864606153084319443822797784492073161918577471178931128401699095690698809839006144643009858211149029230168704387524880719012564167420793335814946764348468079593213400215731295965849578327006032471734498812159440096769022478222699405330107688171262395638193461404180325803186715035336244470618072, 11125667339125043928571878715524269995522749154958971560223202822488022593232681306065270161991499231420507128433058410259169758054757227117041457368557444618042201622579600355179723913531767103550339207542500483873985950689361415667373332708698143378137534924193087053657418566988431691697794908814866471604045062801457360219110161231473343853418296553855472538719792283899547937797859510302527754907046160220746862972292492929117810075202309436794946788304349219197634506675079445245375618646348079527131094783594597894765702213831099915019607621539066529441387157745290992666841150161269985921612948754331827678032, 10986966117210353269739999328127090089600342846305441827060556992654320342326780516757001429191128844825648414660552307638952604176092625015776573107706780507547202824103290010714884793630287049462783363260865628084785266933812377758325803908548618816270217229473512645932978170954144371112696674750683292295940280865601573062239854687444097202507812732574564125488036757724549340292532568744806873890133785282791273909898236632241185049483619992576819588835264766091745585544884268588378859449528682793244441199944656735330240225755313476533164867998860469629512908644263112530922649065464974579675749927799117127948, 10778194275524080781655968976011990188150195484015596218899881110217244306673460701151799991388821682154559875811232249629132646396146412071433991183104716852173564428487659932124329504014889901137606734221030213171842220281107054911596336429605460165658002801808505065164187053489809414115528130127173184634787871441627223359921229889203381472756684936061621259168267137296354420088693562198152495270921884702956628847324017939779099119289786119935360087620173881688391107833109075283958843529015063603241549448078922146917412644819440219218243473815944177536458806575296008200106719229796427729428492713268133263898, 10588268681490299518565593590778787261582478403532866165360672092809430770295075913271991561973346091208838956079224184011224581019926421134468304960509066945671604902540423558947789873313836127054437369362640342985965848132764515770312897086441877574753381255797273650096589287271110161220617431989576179284069169485818562553352614552078963514548620796707523519518545636200969112584942985502422675615308214854931527435491232219188392822942119838108015718266196490384653641145563287493130337862668258457126793155791048963028997935228789839982327656455193870653308253167758067853110865026506570724119528634076859372570, 10429066779295161901515957520929435931881804725686409948221649902742847727909048683793636204654286597151911248671482704269954522288747295116618298808693253688037656785806698207568845335737210170339982481715368569822269160636401793341572143256234165843325828799370142273664380404952560797077242207096219667675565163883948590784561212367810065840025573401579624282660777310027477624558876018055692161274184636458887538077162730046661617637490426185878269093748701905724171583017320229867594839113442742239771668318184381605543606531244522289047914558756080021758123661072140981200202675884494331243312893462496518248094, 10292018740959354890322627019465142973493180715705530818266460032115807238592404729775773722548447169883517529890627869246311338280343713234031220954826922879001655529377703364013215382104450076632220751349943331015317903190237527964792724246362550735227597810207929848188471508774973757835705144570197964522291002837350788210132677647675094699946517065632568127990849799086566957467151213237089546249294501059518077131762576665789032196186468770076061414045384237215370870836093472623535656569440985752518105734583142069497445742745452834689598041702570176211242275558419168373745955462934520045844100624440953966218, 10171705335753502783746777300638808986835306195296838141753805054558505254724901804391506407293406644378741487333701810506928438237381628922244371681788368545018542829986145895741316763873372420868722161650230402427452347396083917814155622003805876919165266966146869845660660545268873125678088482950845451452924235710094560402001872367088974100174331750420529520929781641566567230350479414952123535504320967578119880263577837733908259148524334901450855806058284220337264355700653453743017320049338030444794234066826969977035596064907872928908512246398408565023517436617340716277417868982645125917591115857287356562784, 10064480831512442518442343011672106411473145921163656374151112472940074221600915788203637695669826410598301657552542861850298487657266521464782753758408412887535346515655973529061105919922979822049597068842038250804166315483718594337557924902655422342846439017350642927171948245683239211256594280602122807160321095456083329210292633951554378139291469551111457050511322988118721317370089923645022340549377128145189085070467126685696526479508598457966007466048235392580148998020118590940267897283557321168453147912289425620037304378469465379371802734382556749098945582967070111619999263408392852762579805891372562495590, 9921383199207408031980384172196838850901434758648963648398480391481536956480054572939828396662746250416560793988759754693379514940450271747749349940121802637676599992764698167213683644601693703033656973751049348902753676480324673232946360274567739047623090103160910722916743868071957820369993443349284124339445508665167267649160419603449799101005784491902373471782105997519817109996560267183458512917218906978751501667578511368239732288010411773565130757357649998568506018873026201485150131317154043565696992639209404781344928573023145732866442728335725892778101230311788181817590373731285587313388838247513961440752, 9779941113138939389405667093866568251348374298928487678280044577621029014911215619788414014265016988685515592870848806000480650489542892763315277232287336689189125202086455260386864438613021882149435207569996713170458212837989649067520847521497577422311873779871271680705361770986984402335764656664723528062304116192711007554503068597422136828091507433375636218718990935403071101546287522671942844264097808330053895923938710025736680784827410421572959896097920047550767874958258710571598016776086114603204897499431864317726519905989450234825703649076813918485878144495961351744880092562744792634764911374994425126356, 9674260884465969745836083836930666521839815561131059067573193837684298052915711363542977125070928255636089399773668779053765375867119903149283108000891437103024522636425918571579579107402740622597594404452864903688831837854467487688364141401630859487684457888931362986131598343213835431090081412232435550361280455382761995329784726309708156646479603977676441095783175986235036266341240506989187238615205852874330403756545150440209723167419508166959250644541969619717901260013713612595802608347956811008745999727979194390015154550575119139409722107017839603743223600742389234382636742505497546273089759978479995442024, 9516528360067252612374324926555746040765271300818586087556456985032670375726357520377823849838547594507731350931918635016051039961873552466672272892281702293853598662662381816460462338172197806531293742005624040546014968454011581020523153329697137714664761480230408153903784723987174005936967919053325558128800036386031061129051521313441243006108320387038429513141675873332869564742419563340142204963886757111016682238096025914218936793271505858279289792637556777299060216476941094585968101929307149016456580327395386183392225529855960455303488606933330700299153868133564804893172909754118205393542649579167935176172, 9380569988744903001168146250614997343997504885769031960569294270316013283148610933224905610865895570996496414727804579693025197829717855538598718737228272178777288536407439144171023035697267224005811036875660813244004251843696984835907162462577887657013243729955731859187915623798489456763546984673744471452155827805675529247598550954726708319205593534014038948231788454170452476547201904514091265967571053586150141051843982607253226567243405701426436293183588274491794566165180331545052941581506995411449561962774135195375018738870677279416001032374078292244348951042177344374780998334611868557940545293107349818578, 9261096907339012962437662557136168808919167725424482698579253413009566649969254069001942166982835262941746182367250223056930848326130403776180323912527832060746486855688204962154778666818831407548926954365789992555586060961154521169508708447891407841647893319016843418396225782547530583177173016980773787873638490161866243334805253425067556759610323291217603358277824028410873902974909041398593449569782569138399821436102899697174044358980396890690814877947652504097849372048336700934415985262163002125715316592698738470234376371717696096968025798954478058786191979571925141196284214916629389780405012992574513409766, 9154540177601883810685863689079087717917416795833569497787375715798045627734866263535701760739520348448865831325117691753515256545392493634616425020056008993071887131471146072711124995019583305939429374259672975631876126271817792506796859332125840750787710931772022775335105894880952033500575029855765479223554315758198945925097910065083929175117288321505493243302412681274324829953951160955855997171049136744325351557932150057754011371606268458832444731350708771669380397569844502505922740955184350129545606743083473680106338833256772233624472022907406673908458359133568737115909362271263595371198392302458394713220, 9058377488792328475896894657438466879494302708633243597946588251922586875502790260368264599640621346990391007540077415806796734180386857461193800621414074830022960072138470595119533201456412782246445012697595141832105704435802406547163453822187414758391746382549296619474140580365064333801525303889646549695293954693277916866252824248052710340991073410547668251187818436797423466884146947301701994398503319170718381400238299315903257805363407798715394824833095824380171627946606374099162897129511170425958952510256122778607996449979350364200928422409459458474219075777900019822928925145312026275248197583419012637580, 8970760068355315456428325619699703204185135646562888406576417380426549327633027938756449540786657274365020644587241053481169280075126435877747110433659385371055052670464973935919949196809850734154072730065528901043489459220888869614724685043516649853442713855837901908130311430540809187563776235543275861594916641798561538474397538891733523139314299172111278315050806174389626230643148500691889606466438555274711355504131981123518195804709291463667740500762605465532030018172245517969870717453067649364008524964872149698215348745602582062306615086286733485057782947270888268464439007333542231449193312054460551179580, 154742802947622497976942260955193824305412002885230961571559272528359592629015972024210769171699969016818170838865107603635072687264867630892100073933454620468578968068180610794641799464657005550771021732204541318219834571722412712051981561160334067556724074586674907370082707645640062202012462279823014081604013221306617955673582075714960976652741607556006250950567050116546129099800175798103469537119143753620088789404539164572974575227899439446048316]
set_option linter.style.longLine false in
def ckLc : List ℕ := [64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 47]
set_option linter.style.longLine false in
def ckBs : List ℕ := [1284232462421209675987729276357397705787829966356462680277294490716406721122351310808250012671723738759925650443867178298533969316590844653171172712490012011542674520016852557889732388417017205503098120962049, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 2743103890840491199709018373066338191222975477137875292186313895746283296032669003322018422559052964387275713433606368469654227036154980125014838340420754167662590881587937518521434647154132816349326054048752662986772727280727288952070086374316429955952552234448558758525173509399247979016332590671003649, 361479302451078400254021057855931623278127324876622232946965482634473798228711263079246406052520856251316847512044390325279891860463605666138516582749771938719374800326247719703433981603248230018947627615518839888643424257]
set_option linter.style.longLine false in
def ckBc : List ℕ := [44, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 47]
set_option linter.style.longLine false in
def ckSt : List ℕ := [2515113716, 814528831683, 1120640232733, 56626493, 208788375490, 0, 0, 2390607058, 1336680022699021485034063, 1336681241104102144952562, 782269609108562347680, 809055214112877352397, 2389194052281983542724107, 6136846151988651499276177, 2320637592, 408278448565638285089658228, 408278618914909737453566013, 742156155430564367523308, 744422250266277104620396, 131572961688720332953337660, 147619854814704782161200115, 2230679952, 11566533125158016736107631716, 11566560055531522626113467226, 80635420205262066195834198, 80831437258185490947844648, 373785916792942294643250921, 429124866110883289284916846, 2136799216, 45668807787644538351841492929, 45668938867189079943184326066, 1117288779011814423156282752, 1117998135488038724647078622, 441277376559052159337200867, 514775587946730353141157107, 2051711636, 71776045639549937123678401020, 71776301194891278863772702344, 4787593325045874821908347420, 4788758499135959446918002888, 3057882423437410143874272227, 3145617118624892689214610572, 2000535896, 77833497433810332178018273273, 77833763076227829978668646496, 8983254050194213447701550569, 8984436505819429829350312134, 9312708914419108049204408403, 9404568038807176410302413114, 1963819780, 77285524498509273398403408676, 77285778388485545117552560548, 12934679453940163699078851061, 12935808302517302991836656961, 16784217012908220670003309847, 16878495933411438331104745830, 1935167108, 74174701860293376944644196364, 74174938551517495320764528553, 16407308924967684512621764930, 16408367903688135577402281765, 23883735448589050050827591600, 23979903974311527864868902646, 1911666166, 70015020415197621894816999370, 70015238854169560487869749890, 19341178815415724186370536956, 19342165314335680551219952168, 29919115206704237078776918470, 30016828782875259877726661748, 1886091388, 64030840794088789064713028445, 64031038638300633712254901780, 22390764048062505484755850130, 22391665988576420036727787485, 35922333473956026921977211517, 36022146155179008517559249217, 1854748048, 55007279499655711582081966337, 55007449656977204904213793913, 25478754167240883964700741400, 25479540524369366818794475930, 41299641644962820330881822561, 41402286226324119340730117994, 1817363552, 42681467498967788629467342846, 42681605788145353133468692739, 27363928129401626655960640146, 27364572877828934121752995214, 43849827773569632803283522785, 43956776110651295802837310104, 1764216414, 24961899600908007822913711901, 24961997548662701228834152833, 24961974156732459032658420975, 24962426250435204896395243733, 45142875709838552761951348415, 45258784636831057286390096020, 1726508432, 14443597786464927114382381641, 14443659020673203041436134166, 19540624919991208897552645310, 19540918076710894959014777438, 55116616588129966632658456628, 55239362536598791940006748271, 1697258600, 8347501394601804970590397191, 8347538375363858671048608758, 14136495025295202195785652423, 14136680255305413895865886365, 73969511392242229798683448201, 74098474696400219056108411584, 1673358686, 4841173335659890792385705850, 4841195406306813422120654088, 9753253085668835484685301789, 9753368713794388739734067235, 96273096351999066309126596403, 96409239712720734684770249713, 1653150820, 2828049167608009972748822372, 2828062307816634232815743563, 6524381512540521881557124740, 6524453246432343314929870922, 117383197904926678113211800739, 117526306906115776446875568311, 1635645408, 1670629983451310391866112507, 1670637831206157096814489616, 4274389560243208850935149986, 4274433945596830435901532457, 134817472674025012807552069986, 134966428273284730121787852435, 1620204130, 1002603509191078205324604427, 1002608231084745192623682803, 2761531117996157030202036315, 2761558585454113250956221720, 147864586260891074475715163194, 148017956031163775037408736723, 1605571748, 596509166756416671259924230, 596512055453751651977285826, 1719786588797181063354540851, 1719803412411249050814364442, 157308032248234802750115038395, 157465345630099120046877390756, 1581804866, 245695647409312007694694162, 245697451076190566223196512, 700367381243099386313127622, 700376098086879133635178925, 166155899332218252468706061995, 166323572293219047405132088742, 1557676204, 102674103305409864799972928, 102675817872437320654411072, 242535616334752354223750502, 242541941356548010926209666, 168969532658619639570638856006, 169142853087072978658806338245, 1525733924, 40057410695253573698004112, 40058753681244387104713626, 56164211984510315189451595, 56168969378515445395989562, 169288539575554814133468039731, 169466144560052494555077102661, 1500068362, 22410035943359679983057715, 22410749370975210761142791, 21896477822913143878216728, 21899057237578710796815823, 169351921712756263586726439314, 169533379544346384552642144518, 1478613992, 14578517667658376520435057, 14578914484488240668421659, 12384112210837665071502737, 12385541820229050948873587, 169460242314163179739793978181, 169644887702133335720795826637, 1460180440, 10230357589535585218031879, 10230596775566392459268235, 8240140923842324420708099, 8240994194759399719484210, 169553262019728983144682953757, 169740235050429115875070729690, 1432434422, 6072170144004410407949573, 6072606291364903584471246, 4686278614871575289724884, 4687760238379811808813104, 169672680299917085223670358969, 169870477956443728348778723603, 1407193092, 3805026687696031796521908, 3805257243455288304560058, 2861594610037200416676282, 2862390652551089970786393, 169759336267115673428426060962, 169965616247625595871620155423, 1386034976, 2581208107324037667628472, 2581340269456954991040757, 1908891177245557624993723, 1909345299270843170298576, 169818172764878369387080489772, 170030034660566060999420798654, 1367821134, 1852101110926683463304797, 1852183202884108247892391, 1353532599101205336256887, 1353813556089902033304578, 169860322238187554504980814698, 170076099585666250840339855718, 1351831344, 1385766222454301601086982, 1385820377909894801893766, 1003807353443532411838671, 1003992157654461290993289, 169891789394644430053464456924, 170110446135724320888008018703, 1337581084, 1071049739886430006478024, 1071087171119220913041456, 770532114950269050579971, 770659563176196075202324, 169916055495310337611996579477, 170136907647415730026605196275, 1318563244, 760281899069877470787498, 760372770768371842002955, 542545405322609237376392, 542846351377790165994170, 169943532390799487619768668615, 170172629065229161042281859621, 1299765428, 542440511607907524983851, 542467267376332972555106, 384600342699445639377208, 384697064699209883538851, 169966094469167961955194419259, 170203184696809360971988774827, 1285720404, 421737090845249537685016, 421791812112114100818160, 297686127496206681614965, 297857501054397566739622, 169980487961813524717168355933, 170221714568776000385408459410, 1264757570, 289909495713041220555953, 289945443065754932504228, 203506797323577076326745, 203625175820425006023361, 169998443435574304374693420651, 170252011923028038182139707457, 1246688546, 210013337303677218866697, 210035985944362932474986, 146832173443994722773790, 146906662036742267950025, 170011217048380427656978234869, 170273486032071442152294014621, 1230810436, 158270068269445857772676, 158285169821966990553352, 110316922950890420628806, 110366541504014301396775, 170020712538814878865566764415, 170289403235657116672592149432, 1216648924, 123016443751479102572592, 123026968805371914442209, 85537467147315420362139, 85572022286631229559815, 170028014020873782786457847293, 170301615439747185235099239089, 1203868792, 98015953391044333705979, 98023554187795453040690, 68020569631289951698218, 68045508581362583312313, 170033781419716516603315737991, 170311244728793483623548432133, 1192224336, 79701821496107480245614, 79707472929171925090042, 55221733439597987486084, 55240266872849497595701, 170038437847238334473205620636, 170319007929311840580907980540, 1184286672, 69226124431221016237468, 69230743729935893745963, 47914794130138804066576, 47929937104370349129670, 170041317862492854115198001166, 170323804450352994879430315664]

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Num

end CertData

section Tails

/-! # Tails of the Fisher integrand

A restricted-set version of the Cauchy–Schwarz bound for the Fisher integrand: on a set `T` of
sample values, split the exponential variable `s` at `S` and bound the joint integrand pointwise
for small `s`, and globally for large `s`.
-/


open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore

variable {lam ξ σ μ : ℝ}

theorem tail_lintegral_le (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (hlam : 0 < lam) {p : ℝ}
    (hp : p < 1) {T : Set ℝ} (hT : MeasurableSet T) (S : ℝ) (b1 : ℝ → ℝ → ℝ)
    (hb1 : ∀ s, 0 ≤ s → s ≤ S → ∀ x ∈ T, sc ξ σ μ p x s ≤ b1 x s) :
    ∫⁻ x in T, ENNReal.ofReal (fam' lam ξ σ μ p x ^ 2 / fam lam ξ σ μ p x) ≤
      (∫⁻ s in Set.Iic S, ∫⁻ x in T, ENNReal.ofReal (exponentialPDFReal lam s * b1 x s)) +
      ∫⁻ s in Set.Ioi S, ENNReal.ofReal (exponentialPDFReal lam s *
        ((4 * (∫ z, z ^ 2 * Rg ξ σ μ z) + 4 * s ^ 2 * (∫ z, Rg ξ σ μ z) + 2) / (1 - p) ^ 2)) := by
  have hjm : Measurable (Function.uncurry fun (x : ℝ) (s : ℝ) =>
      ENNReal.ofReal (exponentialPDFReal lam s * sc ξ σ μ p x s)) := by
    have : Measurable (fun z : ℝ × ℝ => exponentialPDFReal lam z.2 * sc ξ σ μ p z.1 z.2) :=
      ((measurable_exponentialPDFReal lam).comp measurable_snd).mul (measurable_sc_prod hξ p)
    exact this.ennreal_ofReal
  have hw0 : ∀ s, 0 ≤ exponentialPDFReal lam s := exponentialPDFReal_nonneg' hlam.le
  calc ∫⁻ x in T, ENNReal.ofReal (fam' lam ξ σ μ p x ^ 2 / fam lam ξ σ μ p x)
      ≤ ∫⁻ x in T, ∫⁻ s, ENNReal.ofReal (exponentialPDFReal lam s * sc ξ σ μ p x s) :=
        lintegral_mono (cs_family hξ hξ1 hσ hlam hp)
    _ = ∫⁻ s, ∫⁻ x in T, ENNReal.ofReal (exponentialPDFReal lam s * sc ξ σ μ p x s) :=
        lintegral_lintegral_swap hjm.aemeasurable
    _ = (∫⁻ s in Set.Iic S, ∫⁻ x in T, ENNReal.ofReal (exponentialPDFReal lam s * sc ξ σ μ p x s)) +
        ∫⁻ s in Set.Ioi S, ∫⁻ x in T, ENNReal.ofReal (exponentialPDFReal lam s * sc ξ σ μ p x s) :=
            by
        rw [← lintegral_add_compl _ (measurableSet_Iic (a := S))]
        rw [Set.compl_Iic]
    _ ≤ _ := by
        refine add_le_add ?_ ?_
        · refine setLIntegral_mono' measurableSet_Iic fun s hs => ?_
          refine lintegral_mono_ae ?_
          refine (ae_restrict_iff' hT).2 (Eventually.of_forall fun x hx => ?_)
          by_cases h0 : 0 ≤ s
          · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hb1 s h0 hs x hx) (hw0 s))
          · have : exponentialPDFReal lam s = 0 := by
              rw [exponentialPDFReal_eq, ite_eq_right h0]
            simp [this]
        · refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
          exact (setLIntegral_le_lintegral T _).trans (lintegral_x_sc_le hξ hξ1 hσ hlam hp s)


theorem tail_lintegral_le' (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) (hlam : 0 < lam) {p : ℝ}
    (hp : p < 1) {T : Set ℝ} (hT : MeasurableSet T) (b1 : ℝ → ℝ → ℝ)
    (hb1 : ∀ s, 0 ≤ s → ∀ x ∈ T, sc ξ σ μ p x s ≤ b1 x s) :
    ∫⁻ x in T, ENNReal.ofReal (fam' lam ξ σ μ p x ^ 2 / fam lam ξ σ μ p x) ≤
      ∫⁻ s, ∫⁻ x in T, ENNReal.ofReal (exponentialPDFReal lam s * b1 x s) := by
  have hjm : Measurable (Function.uncurry fun (x : ℝ) (s : ℝ) =>
      ENNReal.ofReal (exponentialPDFReal lam s * sc ξ σ μ p x s)) := by
    have : Measurable (fun z : ℝ × ℝ => exponentialPDFReal lam z.2 * sc ξ σ μ p z.1 z.2) :=
      ((measurable_exponentialPDFReal lam).comp measurable_snd).mul (measurable_sc_prod hξ p)
    exact this.ennreal_ofReal
  have hw0 : ∀ s, 0 ≤ exponentialPDFReal lam s := exponentialPDFReal_nonneg' hlam.le
  calc ∫⁻ x in T, ENNReal.ofReal (fam' lam ξ σ μ p x ^ 2 / fam lam ξ σ μ p x)
      ≤ ∫⁻ x in T, ∫⁻ s, ENNReal.ofReal (exponentialPDFReal lam s * sc ξ σ μ p x s) :=
        lintegral_mono (cs_family hξ hξ1 hσ hlam hp)
    _ = ∫⁻ s, ∫⁻ x in T, ENNReal.ofReal (exponentialPDFReal lam s * sc ξ σ μ p x s) :=
        lintegral_lintegral_swap hjm.aemeasurable
    _ ≤ _ := by
        refine lintegral_mono fun s => ?_
        refine lintegral_mono_ae ?_
        refine (ae_restrict_iff' hT).2 (Eventually.of_forall fun x hx => ?_)
        by_cases h0 : 0 ≤ s
        · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hb1 s h0 x hx) (hw0 s))
        · have : exponentialPDFReal lam s = 0 := by
            rw [exponentialPDFReal_eq, ite_eq_right h0]
          simp [this]

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore

end

end Tails

section TailL

/-! # The left tail of the Fisher integrand -/


open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Half

open Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore
open Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Conv

theorem Rg_eq_zero_of_gg_eq_zero {z : ℝ} (h : gg z = 0) : Rg xi0 sg0 mu0 z = 0 := by
  unfold Rg
  have : gev xi0 sg0 mu0 z = 0 := h
  rw [this, div_zero]

theorem exists_y_of_gg_ne_zero {v : ℝ} (h : gg v ≠ 0) : ∃ y, 0 < y ∧ uf y = v := by
  by_cases ht : 0 < xi0 / sg0 * v + (1 - xi0 * mu0 / sg0)
  · exact exists_y_uf ht
  · exact absurd (gg_eq_zero_of_nonpos (not_lt.1 ht)) h

theorem Rg_uf_le {y : ℝ} (hy : 1 ≤ y) :
    Rg xi0 sg0 mu0 (uf y) ≤ y ^ 6 * Real.exp (-y) / sg0 ^ 3 := by
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy
  have hs : (0 : ℝ) < sg0 := by norm_num [sg0]
  have ht := tf_pos hy0
  have hgg : gg (uf y) = y * Real.exp (-y) / (sg0 * tf y) := gg_uf_eq_t hy0
  have hgp : 0 < gg (uf y) := by rw [hgg]; positivity
  have hRg : Rg xi0 sg0 mu0 (uf y) = gg' (uf y) ^ 2 / gg (uf y) := rfl
  rw [hRg, gg'_uf hy0, hgg]
  have htf : tf y = y ^ (-xi0) := rfl
  have h1 : 1 / tf y ≤ y := by
    rw [htf, Real.rpow_neg hy0.le, one_div, inv_inv]
    calc y ^ xi0 ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy (by norm_num [xi0])
      _ = y := Real.rpow_one y
  have h2 : (y - 1 - xi0) ^ 2 ≤ y ^ 2 := by
    have : (0 : ℝ) < xi0 := by norm_num [xi0]
    have h3 : xi0 < 1 := by norm_num [xi0]
    nlinarith
  have e : (y * Real.exp (-y) / (sg0 * tf y) * (y - 1 - xi0) / (sg0 * tf y)) ^ 2 /
      (y * Real.exp (-y) / (sg0 * tf y)) =
      y * Real.exp (-y) * (y - 1 - xi0) ^ 2 / (sg0 ^ 3 * tf y ^ 3) := by
    field_simp
  rw [e]
  have hyt : 1 ≤ y * tf y := by
    have := mul_le_mul_of_nonneg_right h1 ht.le
    rwa [one_div, inv_mul_cancel₀ ht.ne'] at this
  have hE := Real.exp_pos (-y)
  have h3 : y * Real.exp (-y) * (y - 1 - xi0) ^ 2 ≤ y ^ 6 * Real.exp (-y) * tf y ^ 3 := by
    have h4 : 1 ≤ (y * tf y) ^ 3 := one_le_pow₀ hyt
    have h5 : y * Real.exp (-y) * (y - 1 - xi0) ^ 2 ≤ y * Real.exp (-y) * y ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    calc _ ≤ y * Real.exp (-y) * y ^ 2 := h5
      _ = y ^ 3 * Real.exp (-y) * 1 := by ring
      _ ≤ y ^ 3 * Real.exp (-y) * (y * tf y) ^ 3 :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hs3 : 0 < sg0 ^ 3 := by positivity
  calc _ ≤ y ^ 6 * Real.exp (-y) * tf y ^ 3 * sg0 ^ 3 := mul_le_mul_of_nonneg_right h3 hs3.le
    _ = _ := by ring

theorem gg_uf_le {y : ℝ} (hy : 1 ≤ y) : gg (uf y) ≤ y ^ 2 * Real.exp (-y) / sg0 := by
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy
  have hs : (0 : ℝ) < sg0 := by norm_num [sg0]
  rw [gg_uf hy0]
  refine div_le_div_of_nonneg_right ?_ hs.le
  have : y ^ (1 + xi0) ≤ y ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hy (by norm_num [xi0])
  rw [show (y : ℝ) ^ (2 : ℝ) = y ^ 2 by norm_cast] at this
  exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le

theorem pow_exp_anti {n : ℕ} {y0 y : ℝ} (hn : 0 < n) (hy0 : (n : ℝ) ≤ y0) (hy : y0 ≤ y) :
    y ^ n * Real.exp (-y) ≤ y0 ^ n * Real.exp (-y0) := by
  have := pe_anti (a := (n : ℝ)) (by exact_mod_cast hn) hy0 hy
  simpa [Real.rpow_natCast] using this



/- The left end of the support of `gg`, negated. -/
def eE : ℝ := sg0 / xi0 - mu0

theorem eE_pos : 0 < eE := by norm_num [eE, sg0, xi0, mu0]
theorem eE_le : eE ≤ 0.026 := by norm_num [eE, sg0, xi0, mu0]

theorem gg_eq_zero_of_le {z : ℝ} (h : z ≤ -eE) : gg z = 0 := by
  apply gg_eq_zero_of_nonpos
  have : xi0 / sg0 * z + (1 - xi0 * mu0 / sg0) = xi0 / sg0 * (z + eE) := by
    unfold eE; field_simp
  rw [this]
  have : (0 : ℝ) ≤ xi0 / sg0 := by norm_num [xi0, sg0]
  nlinarith [mul_nonneg this (sub_nonneg.2 h)]

theorem lt_of_gg_ne_zero {z : ℝ} (h : gg z ≠ 0) : -eE < z := by
  by_contra hc
  exact h (gg_eq_zero_of_le (not_lt.1 hc))

theorem uf_nonpos {Y : ℝ} (hY : 39 ≤ Y) : uf Y ≤ 0 := by
  have hY0 : 0 < Y := by linarith
  rw [uf_eq_tf]
  have h1 : (6 : ℝ) ≤ Y ^ xi0 := by
    have : Y ^ (1 / 2 : ℝ) ≤ Y ^ xi0 :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [xi0])
    refine le_trans ?_ this
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have h2 : tf Y ≤ 1 / 6 := by
    unfold tf
    rw [Real.rpow_neg hY0.le]
    rw [one_div]
    exact inv_anti₀ (by norm_num) h1
  have hK : (0 : ℝ) ≤ sg0 / xi0 := by norm_num [sg0, xi0]
  have : sg0 / xi0 * tf Y ≤ sg0 / xi0 * (1 / 6) := mul_le_mul_of_nonneg_left h2 hK
  have h3 : sg0 / xi0 * (1 / 6) - (sg0 / xi0 - mu0) ≤ 0 := by norm_num [sg0, xi0, mu0]
  linarith

/- The sup bound for `Rg` far to the left. -/
def SRc : ℝ := 39 ^ 6 * Real.exp (-39) / sg0 ^ 3
def Gmc : ℝ := 39 ^ 2 * Real.exp (-39) / sg0

theorem SRc_nonneg : 0 ≤ SRc := by unfold SRc; positivity
theorem Gmc_nonneg : 0 ≤ Gmc := by unfold Gmc; positivity

theorem Rg_le_SRc {Ys z : ℝ} (hY : 39 ≤ Ys) (hz : z ≤ uf Ys) : Rg xi0 sg0 mu0 z ≤ SRc := by
  by_cases hg : gg z = 0
  · rw [Rg_eq_zero_of_gg_eq_zero hg]; exact SRc_nonneg
  · obtain ⟨y, hy0, rfl⟩ := exists_y_of_gg_ne_zero hg
    have hyY : Ys ≤ y := by
      by_contra hc
      have := uf_strictAnti hy0 (not_le.1 hc)
      linarith
    refine (Rg_uf_le (by linarith)).trans ?_
    unfold SRc
    have := pow_exp_anti (n := 6) (y0 := 39) (y := y) (by norm_num) (by norm_num) (by linarith)
    have hs : (0 : ℝ) < sg0 ^ 3 := by norm_num [sg0]
    exact div_le_div_of_nonneg_right this hs.le

theorem gg_le_Gmc {Ys z : ℝ} (hY : 39 ≤ Ys) (hz : z ≤ uf Ys) : gg z ≤ Gmc := by
  have h1 := gg_le_of_le (y0 := Ys) (by norm_num [xi0]; linarith) z hz
  refine h1.trans ((gg_uf_le (by linarith)).trans ?_)
  unfold Gmc
  have := pow_exp_anti (n := 2) (y0 := 39) (y := Ys) (by norm_num) (by norm_num) hY
  have hs : (0 : ℝ) < sg0 := by norm_num [sg0]
  exact div_le_div_of_nonneg_right this hs.le


theorem F_eq (x : ℝ) : gh x ^ 2 / fh x =
    fam' lam0 xi0 sg0 mu0 (1 / 2) x ^ 2 / fam lam0 xi0 sg0 mu0 (1 / 2) x := by
  unfold gh fh
  rw [deriv_shapeDensity half_mem x, shapeDensity_eq_fam half_mem x]

theorem zf_eq (x s : ℝ) : (x - 1 / 2 * s) / (1 - 1 / 2) = 2 * x - s := by ring

theorem sc_zero_of_gg_zero {x s : ℝ} (h : gg (2 * x - s) = 0) :
    sc xi0 sg0 mu0 (1 / 2) x s = 0 := by
  have hHq : Hq xi0 sg0 mu0 (1 / 2) x s = 0 := by
    unfold Hq
    rw [zf_eq]
    have : gev xi0 sg0 mu0 (2 * x - s) = 0 := h
    rw [this]; simp
  unfold sc
  rw [Hq'_eq_zero_of_Hq_eq_zero (by norm_num [sg0]) (by norm_num) hHq, hHq]
  simp

theorem sc_left_le {Ys x s : ℝ} (hY : 39 ≤ Ys) (hs : 0 ≤ s) (hx : x ≤ uf Ys / 2) :
    sc xi0 sg0 mu0 (1 / 2) x s ≤
      if -eE / 2 ≤ x then (32 * eE ^ 2 * SRc + 16 * Gmc) + 32 * SRc * s ^ 2 else 0 := by
  have hSR := SRc_nonneg
  have hGm := Gmc_nonneg
  have hsc0 := sc_nonneg (ξ := xi0) (σ := sg0) (μ := mu0) (by norm_num [sg0]) (p := 1 / 2)
    (by norm_num) x s
  have hz : 2 * x - s ≤ uf Ys := by linarith
  by_cases hg : gg (2 * x - s) = 0
  · rw [sc_zero_of_gg_zero hg]
    split_ifs
    · positivity
    · exact le_rfl
  · have hlt := lt_of_gg_ne_zero hg
    have hxe : -eE / 2 ≤ x := by linarith
    rw [ite_eq_left hxe]
    have hle := sc_le (ξ := xi0) (σ := sg0) (μ := mu0) (by norm_num [sg0]) (p := 1 / 2) (by
        norm_num) x s
    rw [zf_eq] at hle
    have hR : Rg xi0 sg0 mu0 (2 * x - s) ≤ SRc := Rg_le_SRc hY hz
    have hG : gev xi0 sg0 mu0 (2 * x - s) ≤ Gmc := gg_le_Gmc hY hz
    have hR0 := Rg_nonneg (ξ := xi0) (σ := sg0) (μ := mu0) (by norm_num [sg0]) (2 * x - s)
    have hz2 : (2 * x - s) ^ 2 ≤ eE ^ 2 := by
      have h1 := uf_nonpos hY
      have h2 := eE_pos
      nlinarith
    refine hle.trans ?_
    have h8 : ((1 : ℝ) - 1 / 2) ^ 3 = 1 / 8 := by norm_num
    rw [h8]
    have : (4 * (2 * x - s) ^ 2 + 4 * s ^ 2) * Rg xi0 sg0 mu0 (2 * x - s) ≤
        (4 * eE ^ 2 + 4 * s ^ 2) * SRc := by
      have := mul_le_mul (by linarith : 4 * (2 * x - s) ^ 2 + 4 * s ^ 2 ≤ 4 * eE ^ 2 + 4 * s ^ 2)
        hR hR0 (by positivity)
      exact this
    rw [div_le_iff₀ (by norm_num)]
    have e1 : (4 * eE ^ 2 + 4 * s ^ 2) * SRc = 4 * (eE ^ 2 * SRc) + 4 * (SRc * s ^ 2) := by ring
    have e2 : (32 * eE ^ 2 * SRc + 16 * Gmc + 32 * SRc * s ^ 2) * (1 / 8) =
        4 * (eE ^ 2 * SRc) + 2 * Gmc + 4 * (SRc * s ^ 2) := by ring
    rw [e2]
    linarith


/- The integral of the Fisher integrand over a set, from a `lintegral` bound. -/
theorem setIntegral_F_le {T : Set ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∫⁻ x in T, ENNReal.ofReal (fam' lam0 xi0 sg0 mu0 (1 / 2) x ^ 2 /
      fam lam0 xi0 sg0 mu0 (1 / 2) x) ≤ ENNReal.ofReal C) :
    ∫ x in T, gh x ^ 2 / fh x ≤ C := by
  simp_rw [F_eq]
  have hnn : ∀ x, 0 ≤ fam' lam0 xi0 sg0 mu0 (1 / 2) x ^ 2 / fam lam0 xi0 sg0 mu0 (1 / 2) x :=
    fun x => div_nonneg (sq_nonneg _)
      (fam_nonneg (by norm_num [sg0]) (by norm_num [lam0]) (by norm_num) x)
  have hm : Measurable (fun x => fam' lam0 xi0 sg0 mu0 (1 / 2) x ^ 2 /
      fam lam0 xi0 sg0 mu0 (1 / 2) x) :=
    ((measurable_fam' (by norm_num [xi0]) _).pow_const 2).div (measurable_fam (by norm_num [xi0]) _)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC h

/- Coefficients of the bound on the left tail. -/
def cL1 : ℝ := 32 * eE ^ 2 * SRc + 16 * Gmc
def cL2 : ℝ := 32 * SRc

theorem TL_lintegral {Ys : ℝ} (hY : 39 ≤ Ys) :
    ∫⁻ x in Set.Iic (uf Ys / 2), ENNReal.ofReal (fam' lam0 xi0 sg0 mu0 (1 / 2) x ^ 2 /
      fam lam0 xi0 sg0 mu0 (1 / 2) x) ≤
      ENNReal.ofReal ((uf Ys / 2 + eE / 2) * (cL1 + cL2 * (2 / lam0 ^ 2))) := by
  have hξ : (0 : ℝ) < xi0 := by norm_num [xi0]
  have hξ1 : xi0 ≤ 1 := by norm_num [xi0]
  have hσ : (0 : ℝ) < sg0 := by norm_num [sg0]
  have hlam : (0 : ℝ) < lam0 := by norm_num [lam0]
  have h1 := tail_lintegral_le' (lam := lam0) (μ := mu0) hξ hξ1 hσ hlam (p := 1 / 2)
    (by norm_num) (measurableSet_Iic (a := uf Ys / 2))
    (fun x s => if -eE / 2 ≤ x then cL1 + cL2 * s ^ 2 else 0)
    (fun s hs x hx => by
      have := sc_left_le hY hs hx
      simpa [cL1, cL2] using this)
  refine h1.trans ?_
  set X := uf Ys / 2 with hX
  have hlen : 0 ≤ X + eE / 2 := by
    have : -eE < uf Ys := by
      rw [uf_eq_tf]
      have := tf_pos (show 0 < Ys by linarith)
      have h0 : (0 : ℝ) < sg0 / xi0 := by norm_num [sg0, xi0]
      unfold eE; nlinarith [mul_pos h0 this]
    rw [hX]; linarith
  have hc1 : 0 ≤ cL1 := by
    unfold cL1
    have := eE_pos
    have := SRc_nonneg
    have := Gmc_nonneg
    positivity
  have hc2 : 0 ≤ cL2 := by unfold cL2; have := SRc_nonneg; positivity
  have hinner : ∀ s, ∫⁻ x in Set.Iic X, ENNReal.ofReal (exponentialPDFReal lam0 s *
      (if -eE / 2 ≤ x then cL1 + cL2 * s ^ 2 else 0)) =
      ENNReal.ofReal (exponentialPDFReal lam0 s * (cL1 + cL2 * s ^ 2)) *
        ENNReal.ofReal (X + eE / 2) := by
    intro s
    have e : (fun x => ENNReal.ofReal (exponentialPDFReal lam0 s *
        (if -eE / 2 ≤ x then cL1 + cL2 * s ^ 2 else 0))) =
        (Set.Ici (-eE / 2)).indicator (fun _ => ENNReal.ofReal (exponentialPDFReal lam0 s *
          (cL1 + cL2 * s ^ 2))) := by
      funext x
      by_cases hx : -eE / 2 ≤ x
      · simp [hx]
      · simp [hx]
    rw [e, lintegral_indicator_const measurableSet_Ici, Measure.restrict_apply measurableSet_Ici]
    congr 1
    rw [show Set.Ici (-eE / 2) ∩ Set.Iic X = Set.Icc (-eE / 2) X by
      ext x; simp [Set.mem_Icc], Real.volume_Icc]
    congr 1; ring
  simp_rw [hinner]
  rw [lintegral_mul_const _ (by
    have : Measurable (fun s => exponentialPDFReal lam0 s * (cL1 + cL2 * s ^ 2)) :=
      (measurable_exponentialPDFReal lam0).mul (by fun_prop)
    exact this.ennreal_ofReal)]
  have hint : Integrable (fun s => exponentialPDFReal lam0 s * (cL1 + cL2 * s ^ 2)) := by
    have a1 := (integrable_exponentialPDFReal hlam).const_mul cL1
    have a2 := (integrable_sq_mul_exponentialPDFReal hlam).const_mul cL2
    refine (a1.add a2).congr (Eventually.of_forall fun s => ?_)
    simp only [Pi.add_apply]; ring
  have hval : ∫ s, exponentialPDFReal lam0 s * (cL1 + cL2 * s ^ 2) = cL1 + cL2 * (2 / lam0 ^ 2) :=
      by
    have a1 := (integrable_exponentialPDFReal hlam).const_mul cL1
    have a2 := (integrable_sq_mul_exponentialPDFReal hlam).const_mul cL2
    have e : (fun s => exponentialPDFReal lam0 s * (cL1 + cL2 * s ^ 2)) =
        fun s => cL1 * exponentialPDFReal lam0 s + cL2 * (s ^ 2 * exponentialPDFReal lam0 s) := by
      funext s; ring
    rw [e, integral_add a1 a2, integral_const_mul, integral_const_mul, integral_pdf_eq_one]
    have : ∫ s, s ^ 2 * exponentialPDFReal lam0 s = 2 / lam0 ^ 2 := by
      rw [← integral_pdf_mul_sq]
      congr 1; funext s; ring
    rw [this]; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun s => mul_nonneg (exponentialPDFReal_nonneg' hlam.le s)
      (by positivity)), hval, ← ENNReal.ofReal_mul (by
        have : 0 ≤ cL2 * (2 / lam0 ^ 2) := by positivity
        linarith)]
  refine le_of_eq ?_
  congr 1; ring


theorem exp_neg_39_le : Real.exp (-39) ≤ 2e-17 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : Real.exp 39 = Real.exp 1 ^ 39 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h3 : (2.7 : ℝ) ^ 39 ≤ Real.exp 1 ^ 39 := pow_le_pow_left₀ (by norm_num) h1.le 39
  have h4 : (5e16 : ℝ) ≤ Real.exp 39 := by rw [h2]; exact le_trans (by norm_num) h3
  rw [Real.exp_neg]
  have : (0 : ℝ) < Real.exp 39 := Real.exp_pos _
  rw [inv_le_comm₀ this (by norm_num)]
  refine le_trans ?_ h4
  norm_num

theorem TL_bound {Ys : ℝ} (hY : 39 ≤ Ys) : ∫ x in Set.Iic (uf Ys / 2), gh x ^ 2 / fh x ≤ 0.0003 :=
    by
  refine setIntegral_F_le (by norm_num) ((TL_lintegral hY).trans (ENNReal.ofReal_le_ofReal ?_))
  have hE := exp_neg_39_le
  have hE0 := Real.exp_pos (-39)
  have hSR : SRc ≤ 6e-4 := by
    unfold SRc
    rw [div_le_iff₀ (by norm_num [sg0])]
    norm_num [sg0]
    nlinarith
  have hGm : Gmc ≤ 1e-12 := by
    unfold Gmc
    rw [div_le_iff₀ (by norm_num [sg0])]
    norm_num [sg0]
    nlinarith
  have hS0 := SRc_nonneg
  have hG0 := Gmc_nonneg
  have heE := eE_le
  have heE0 := eE_pos
  have hu := uf_nonpos hY
  have hc1 : cL1 ≤ 2e-5 := by
    unfold cL1
    have : eE ^ 2 ≤ 0.026 ^ 2 := by nlinarith
    nlinarith
  have hc2 : cL2 ≤ 0.0192 := by unfold cL2; linarith
  have hc20 : 0 ≤ cL2 := by unfold cL2; positivity
  have hl : (2 : ℝ) / lam0 ^ 2 ≤ 0.93 := by norm_num [lam0]
  have hprod : cL2 * (2 / lam0 ^ 2) ≤ 0.0192 * 0.93 := by
    have : (0 : ℝ) ≤ 2 / lam0 ^ 2 := by positivity
    nlinarith
  have hsum : cL1 + cL2 * (2 / lam0 ^ 2) ≤ 0.0179 + 2e-5 := by linarith
  have hlen : uf Ys / 2 + eE / 2 ≤ 0.013 := by linarith
  have hlen0 : 0 ≤ uf Ys / 2 + eE / 2 := by
    have : -eE < uf Ys := by
      rw [uf_eq_tf]
      have := tf_pos (show 0 < Ys by linarith)
      have h0 : (0 : ℝ) < sg0 / xi0 := by norm_num [sg0, xi0]
      unfold eE; nlinarith [mul_pos h0 this]
    linarith
  have hpos : 0 ≤ cL1 + cL2 * (2 / lam0 ^ 2) := by
    have : 0 ≤ cL1 := by unfold cL1; positivity
    have : (0 : ℝ) ≤ 2 / lam0 ^ 2 := by positivity
    positivity
  calc (uf Ys / 2 + eE / 2) * (cL1 + cL2 * (2 / lam0 ^ 2)) ≤ 0.013 * (0.0179 + 2e-5) :=
        mul_le_mul hlen hsum hpos (by norm_num)
    _ ≤ 0.0003 := by norm_num

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Half

end

end TailL

section TailR

/-! # The right tail of the Fisher integrand -/


open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Half

open Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore
open Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Conv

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

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Half

end

end TailR

section TailJ

/-! # Explicit bounds for the integrals of `Rg` and `z² Rg` -/


open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Half

open Domains.Biology.ComputationalBiology.ShapeConformationalRatio.GevCore
open Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Conv

/- Constants from `R0_le` and `R0_tail`. -/
def Bc0 : ℝ := 2 * (1 / xi0) ^ 2 * 721 + 2 * (1 + 1 / xi0) ^ 2 * 721
def Kc0 : ℝ := (1 + 2 * (1 / xi0)) ^ 2

theorem R0_le' (t : ℝ) : R0 xi0 t ≤ Bc0 :=
  R0_le (by norm_num [xi0]) (by norm_num [xi0]) t

theorem R0_tail' {t : ℝ} (ht : 1 ≤ t) : R0 xi0 t ≤ Kc0 * t ^ (-(1 / xi0) - 3) :=
  R0_tail (by norm_num [xi0]) ht

theorem Bc0_nonneg : 0 ≤ Bc0 := by unfold Bc0; positivity

/- A bound for `∫ t^k R0` on `(-∞, 1]`. -/
theorem setIntegral_Iic_le {f : ℝ → ℝ} (hf : Integrable f) (hf0 : ∀ t ≤ 0, f t = 0)
    (hfB : ∀ t, t ≤ 1 → f t ≤ Bc0) (_hnn : ∀ t, 0 ≤ f t) : ∫ t in Set.Iic (1 : ℝ), f t ≤ Bc0 := by
  have hind : Integrable ((Set.Ioc (0 : ℝ) 1).indicator (fun _ => Bc0)) :=
    (integrable_indicator_iff measurableSet_Ioc).2 (by simp)
  have h := setIntegral_mono_on (s := Set.Iic (1 : ℝ)) hf.integrableOn hind.integrableOn
    measurableSet_Iic (fun t ht => by
      by_cases h0 : t ≤ 0
      · rw [hf0 t h0, Set.indicator_of_notMem (by simp [h0])]
      · rw [Set.indicator_of_mem (show t ∈ Set.Ioc (0 : ℝ) 1 from ⟨not_le.1 h0, ht⟩)]
        exact hfB t ht)
  refine h.trans (le_of_eq ?_)
  rw [setIntegral_indicator measurableSet_Ioc, setIntegral_const]
  rw [show Set.Iic (1 : ℝ) ∩ Set.Ioc 0 1 = Set.Ioc 0 1 by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]; constructor
    · exact fun h => h.2
    · exact fun h => ⟨h.2, h⟩]
  simp


theorem integral_le_of_tail {f : ℝ → ℝ} (hf : Integrable f) (hf0 : ∀ t ≤ 0, f t = 0)
    (hfB : ∀ t, t ≤ 1 → f t ≤ Bc0) (hnn : ∀ t, 0 ≤ f t) {e : ℝ} (he : e < -1)
    (hfK : ∀ t, 1 ≤ t → f t ≤ Kc0 * t ^ e) : ∫ t, f t ≤ Bc0 + Kc0 * (-1 / (e + 1)) := by
  rw [← integral_add_compl (measurableSet_Iic (a := (1 : ℝ))) hf, Set.compl_Iic]
  refine add_le_add (setIntegral_Iic_le hf hf0 hfB hnn) ?_
  have hint : IntegrableOn (fun t : ℝ => Kc0 * t ^ e) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt he one_pos).const_mul Kc0
  have h := setIntegral_mono_on hf.integrableOn hint measurableSet_Ioi
    (fun t ht => hfK t (le_of_lt ht))
  refine h.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_Ioi_rpow_of_lt he one_pos, Real.one_rpow]

theorem integral_R0_le : ∫ t, R0 xi0 t ≤ Bc0 + Kc0 * (-1 / ((-(1 / xi0) - 3) + 1)) :=
  integral_le_of_tail (integrable_R0 (by norm_num [xi0]) (by norm_num [xi0]))
    (fun t ht => R0_of_nonpos _ ht) (fun t _ => R0_le' t) (fun t => R0_nonneg _ t)
    (by norm_num [xi0]) (fun t ht => R0_tail' ht)

theorem integral_sq_R0_le :
    ∫ t, t ^ 2 * R0 xi0 t ≤ Bc0 + Kc0 * (-1 / ((-(1 / xi0) - 1) + 1)) := by
  refine integral_le_of_tail
    (integrable_sq_mul_R0 (by norm_num [xi0]) (by norm_num [xi0]))
    (fun t ht => by rw [R0_of_nonpos _ ht]; ring) ?_ (fun t => by
      have := R0_nonneg xi0 t; positivity) (by norm_num [xi0]) ?_
  · intro t ht
    by_cases h0 : t ≤ 0
    · rw [R0_of_nonpos _ h0]; simpa using Bc0_nonneg
    · have ht0 := not_le.1 h0
      have h1 : t ^ 2 ≤ 1 := by nlinarith
      calc t ^ 2 * R0 xi0 t ≤ 1 * R0 xi0 t :=
            mul_le_mul_of_nonneg_right h1 (R0_nonneg _ _)
        _ ≤ Bc0 := by rw [one_mul]; exact R0_le' t
  · intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
    have := R0_tail' ht
    calc t ^ 2 * R0 xi0 t ≤ t ^ 2 * (Kc0 * t ^ (-(1 / xi0) - 3)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = Kc0 * t ^ (-(1 / xi0) - 1) := by
          rw [show -(1 / xi0) - 1 = 2 + (-(1 / xi0) - 3) by ring,
            Real.rpow_add ht0, show (t : ℝ) ^ (2 : ℝ) = t ^ 2 by norm_cast]
          ring


theorem alpha_pos : (0 : ℝ) < xi0 / sg0 := by norm_num [xi0, sg0]

theorem integral_Rg_le : ∫ z, Rg xi0 sg0 mu0 z ≤ 3.3e6 := by
  have hα := alpha_pos.ne'
  have e : (fun z => Rg xi0 sg0 mu0 z) = fun z => (1 / sg0) * (xi0 / sg0) ^ 2 *
      R0 xi0 (xi0 / sg0 * z + (1 - xi0 * mu0 / sg0)) := funext fun z => Rg_eq _ _ _ z
  rw [e, integral_const_mul, integral_affine (R0 xi0) hα, abs_of_pos (inv_pos.2 alpha_pos)]
  have h := integral_R0_le
  have hc : 0 ≤ (1 / sg0) * (xi0 / sg0) ^ 2 * (xi0 / sg0)⁻¹ := by
    have := alpha_pos; have : (0 : ℝ) < sg0 := by norm_num [sg0]
    positivity
  calc (1 / sg0) * (xi0 / sg0) ^ 2 * ((xi0 / sg0)⁻¹ * ∫ t, R0 xi0 t)
      = ((1 / sg0) * (xi0 / sg0) ^ 2 * (xi0 / sg0)⁻¹) * ∫ t, R0 xi0 t := by ring
    _ ≤ ((1 / sg0) * (xi0 / sg0) ^ 2 * (xi0 / sg0)⁻¹) *
          (Bc0 + Kc0 * (-1 / ((-(1 / xi0) - 3) + 1))) := mul_le_mul_of_nonneg_left h hc
    _ ≤ 3.3e6 := by norm_num [Bc0, Kc0, xi0, sg0]

theorem integral_sq_Rg_le : ∫ z, z ^ 2 * Rg xi0 sg0 mu0 z ≤ 4e4 := by
  have hα := alpha_pos.ne'
  have hαp := alpha_pos
  set α := xi0 / sg0 with hαdef
  set β := 1 - xi0 * mu0 / sg0 with hβdef
  have e : (fun z => z ^ 2 * Rg xi0 sg0 mu0 z) = fun z => (1 / sg0) * α ^ 2 *
      (fun t => ((t - β) / α) ^ 2 * R0 xi0 t) (α * z + β) := by
    funext z
    rw [Rg_eq]
    simp only
    have : (α * z + β - β) / α = z := by field_simp; ring
    rw [this]; ring
  rw [e, integral_const_mul, integral_affine (fun t => ((t - β) / α) ^ 2 * R0 xi0 t) hα,
    abs_of_pos (inv_pos.2 hαp)]
  have hg : Integrable (fun t => 2 / α ^ 2 * (t ^ 2 * R0 xi0 t + β ^ 2 * R0 xi0 t)) :=
    ((integrable_sq_mul_R0 (by norm_num [xi0]) (by norm_num [xi0])).add
      ((integrable_R0 (by norm_num [xi0]) (by norm_num [xi0])).const_mul (β ^ 2))).const_mul _
  have hf : ∫ t, ((t - β) / α) ^ 2 * R0 xi0 t ≤
      ∫ t, 2 / α ^ 2 * (t ^ 2 * R0 xi0 t + β ^ 2 * R0 xi0 t) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun t => ?_) hg
      (Eventually.of_forall fun t => ?_)
    · exact mul_nonneg (sq_nonneg _) (R0_nonneg _ _)
    · have h0 := R0_nonneg xi0 t
      have : ((t - β) / α) ^ 2 ≤ 2 / α ^ 2 * (t ^ 2 + β ^ 2) := by
        rw [div_pow, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
        nlinarith [sq_nonneg (t + β)]
      calc ((t - β) / α) ^ 2 * R0 xi0 t ≤ 2 / α ^ 2 * (t ^ 2 + β ^ 2) * R0 xi0 t :=
            mul_le_mul_of_nonneg_right this h0
        _ = _ := by ring
  have hsum : ∫ t, 2 / α ^ 2 * (t ^ 2 * R0 xi0 t + β ^ 2 * R0 xi0 t) =
      2 / α ^ 2 * ((∫ t, t ^ 2 * R0 xi0 t) + β ^ 2 * ∫ t, R0 xi0 t) := by
    rw [integral_const_mul, integral_add
      (integrable_sq_mul_R0 (by norm_num [xi0]) (by norm_num [xi0]))
      ((integrable_R0 (by norm_num [xi0]) (by norm_num [xi0])).const_mul (β ^ 2)),
      integral_const_mul]
  have h2 := integral_sq_R0_le
  have h0 := integral_R0_le
  have hc : 0 ≤ (1 / sg0) * α ^ 2 * α⁻¹ := by
    have : (0 : ℝ) < sg0 := by norm_num [sg0]
    positivity
  have hβ2 : 0 ≤ β ^ 2 := sq_nonneg _
  calc (1 / sg0) * α ^ 2 * (α⁻¹ * ∫ t, ((t - β) / α) ^ 2 * R0 xi0 t)
      = ((1 / sg0) * α ^ 2 * α⁻¹) * ∫ t, ((t - β) / α) ^ 2 * R0 xi0 t := by ring
    _ ≤ ((1 / sg0) * α ^ 2 * α⁻¹) *
          (2 / α ^ 2 * ((Bc0 + Kc0 * (-1 / ((-(1 / xi0) - 1) + 1))) +
            β ^ 2 * (Bc0 + Kc0 * (-1 / ((-(1 / xi0) - 3) + 1))))) := by
        refine mul_le_mul_of_nonneg_left (hf.trans ?_) hc
        rw [hsum]
        have : 0 ≤ 2 / α ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_left (add_le_add h2 (mul_le_mul_of_nonneg_left h0 hβ2)) this
    _ ≤ 4e4 := by norm_num [Bc0, Kc0, xi0, sg0, mu0, hαdef, hβdef]


theorem Gc_mono : Monotone Gc := by
  refine monotone_of_deriv_nonneg (fun x => (hasDerivAt_Gc x).differentiableAt) fun x => ?_
  rw [(hasDerivAt_Gc x).deriv]; exact gg_nonneg x

theorem integral_gg_tail_le {X s Yq : ℝ} (hY : 0 < Yq) (hu : uf Yq ≤ 2 * X - s) :
    ∫ x in Set.Ioi X, gg (2 * x - s) ≤ Yq / 2 := by
  rw [(integral_gg_tail X s).2]
  have h1 := Gc_mono hu
  rw [Gc_uf hY] at h1
  have h2 := Real.add_one_le_exp (-Yq)
  linarith

theorem exp_neg_44_le : Real.exp (-44) ≤ 5e-19 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : Real.exp 44 = Real.exp 1 ^ 44 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h3 : (2.7 : ℝ) ^ 44 ≤ Real.exp 1 ^ 44 := pow_le_pow_left₀ (by norm_num) h1.le 44
  have h4 : (2e18 : ℝ) ≤ Real.exp 44 := by rw [h2]; exact le_trans (by norm_num) h3
  rw [Real.exp_neg]
  have : (0 : ℝ) < Real.exp 44 := Real.exp_pos _
  rw [inv_le_comm₀ this (by norm_num)]
  refine le_trans ?_ h4
  norm_num

/- The contribution of large `s` to the right tail. -/
theorem crude_tail_le :
    ∫⁻ s in Set.Ioi (60 : ℝ), ENNReal.ofReal (exponentialPDFReal lam0 s *
      ((4 * (∫ z, z ^ 2 * Rg xi0 sg0 mu0 z) + 4 * s ^ 2 * (∫ z, Rg xi0 sg0 mu0 z) + 2) /
        (1 - 1 / 2) ^ 2)) ≤ ENNReal.ofReal 1e-9 := by
  have hJ0 := integral_Rg_le
  have hJ2 := integral_sq_Rg_le
  have hJ0n : 0 ≤ ∫ z, Rg xi0 sg0 mu0 z :=
    integral_nonneg fun z => Rg_nonneg (by norm_num [sg0]) z
  have hJ2n : 0 ≤ ∫ z, z ^ 2 * Rg xi0 sg0 mu0 z :=
    integral_nonneg fun z => mul_nonneg (sq_nonneg z) (Rg_nonneg (by norm_num [sg0]) z)
  have hlam : (0 : ℝ) < lam0 := by norm_num [lam0]
  set C : ℝ := 640008 + 8 * 5.28e7 / lam0 ^ 2 with hC
  have hpt : ∀ s ∈ Set.Ioi (60 : ℝ), exponentialPDFReal lam0 s *
      ((4 * (∫ z, z ^ 2 * Rg xi0 sg0 mu0 z) + 4 * s ^ 2 * (∫ z, Rg xi0 sg0 mu0 z) + 2) /
        (1 - 1 / 2) ^ 2) ≤ lam0 * C * Real.exp (-(lam0 / 2) * s) := by
    intro s hs
    have hs0 : (0 : ℝ) ≤ s := by have := hs.out; linarith
    have hu : 0 ≤ lam0 * s / 2 := by positivity
    have hq := Real.quadratic_le_exp_of_nonneg hu
    have he1 : 1 ≤ Real.exp (lam0 * s / 2) := by
      have := Real.add_one_le_exp (lam0 * s / 2); linarith
    have hs2 : s ^ 2 ≤ 8 / lam0 ^ 2 * Real.exp (lam0 * s / 2) := by
      have : (lam0 * s / 2) ^ 2 / 2 ≤ Real.exp (lam0 * s / 2) := by nlinarith
      have h' : s ^ 2 = 8 / lam0 ^ 2 * ((lam0 * s / 2) ^ 2 / 2) := by field_simp; ring
      rw [h']
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have hpdf : exponentialPDFReal lam0 s = lam0 * Real.exp (-(lam0 * s)) := by
      rw [exponentialPDFReal_eq, ite_eq_left hs0]
    have hbound : (4 * (∫ z, z ^ 2 * Rg xi0 sg0 mu0 z) + 4 * s ^ 2 * (∫ z, Rg xi0 sg0 mu0 z) + 2) /
        (1 - 1 / 2) ^ 2 ≤ C * Real.exp (lam0 * s / 2) := by
      have h1 : (4 * (∫ z, z ^ 2 * Rg xi0 sg0 mu0 z) + 4 * s ^ 2 * (∫ z, Rg xi0 sg0 mu0 z) + 2) /
          (1 - 1 / 2) ^ 2 ≤ 640008 + 5.28e7 * s ^ 2 := by
        norm_num
        nlinarith [mul_le_mul_of_nonneg_left hJ0 (sq_nonneg s)]
      have h2 : 640008 + 5.28e7 * s ^ 2 ≤ C * Real.exp (lam0 * s / 2) := by
        rw [hC]
        have a1 : (640008 : ℝ) ≤ 640008 * Real.exp (lam0 * s / 2) := by nlinarith
        have a2 : 5.28e7 * s ^ 2 ≤ 8 * 5.28e7 / lam0 ^ 2 * Real.exp (lam0 * s / 2) := by
          have := mul_le_mul_of_nonneg_left hs2 (by norm_num : (0 : ℝ) ≤ 5.28e7)
          calc 5.28e7 * s ^ 2 ≤ 5.28e7 * (8 / lam0 ^ 2 * Real.exp (lam0 * s / 2)) := this
            _ = _ := by ring
        nlinarith
      exact h1.trans h2
    rw [hpdf]
    calc lam0 * Real.exp (-(lam0 * s)) * _ ≤ lam0 * Real.exp (-(lam0 * s)) *
          (C * Real.exp (lam0 * s / 2)) := mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = lam0 * C * Real.exp (-(lam0 / 2) * s) := by
          have : Real.exp (-(lam0 * s)) * Real.exp (lam0 * s / 2) = Real.exp (-(lam0 / 2) * s) := by
            rw [← Real.exp_add]; congr 1; ring
          calc _ = lam0 * C * (Real.exp (-(lam0 * s)) * Real.exp (lam0 * s / 2)) := by ring
            _ = _ := by rw [this]
  have hint : IntegrableOn (fun s => lam0 * C * Real.exp (-(lam0 / 2) * s)) (Set.Ioi 60) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(lam0 / 2) < 0) 60).const_mul _
  calc _ ≤ ∫⁻ s in Set.Ioi (60 : ℝ), ENNReal.ofReal (lam0 * C * Real.exp (-(lam0 / 2) * s)) :=
        setLIntegral_mono' measurableSet_Ioi fun s hs => ENNReal.ofReal_le_ofReal (hpt s hs)
    _ = ENNReal.ofReal (∫ s in Set.Ioi (60 : ℝ), lam0 * C * Real.exp (-(lam0 / 2) * s)) :=
        (ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioi
          fun s _ => by positivity)).symm
    _ ≤ ENNReal.ofReal 1e-9 := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(lam0 / 2) < 0)]
        have h44 := exp_neg_44_le
        have hexp : Real.exp (-(lam0 / 2) * 60) ≤ Real.exp (-44) :=
          Real.exp_le_exp.2 (by norm_num [lam0])
        have hC0 : 0 ≤ C := by rw [hC]; positivity
        have e : lam0 * C * (-Real.exp (-(lam0 / 2) * 60) / -(lam0 / 2)) =
            2 * C * Real.exp (-(lam0 / 2) * 60) := by field_simp
        rw [e]
        have hCle : C ≤ 2e8 := by rw [hC]; norm_num [lam0]
        calc 2 * C * Real.exp (-(lam0 / 2) * 60) ≤ 2 * 2e8 * 5e-19 := by
              have := Real.exp_pos (-(lam0 / 2) * 60)
              have h5 : Real.exp (-(lam0 / 2) * 60) ≤ 5e-19 := hexp.trans h44
              exact mul_le_mul (by linarith) h5 this.le (by norm_num)
          _ ≤ 1e-9 := by norm_num


/- The right tail of the Fisher integrand. -/
theorem TR_lintegral {X Yq : ℝ} (hX : 99 ≤ 2 * X) (hY : 0 < Yq) (hu : uf Yq ≤ 39) :
    ∫⁻ x in Set.Ioi X, ENNReal.ofReal (fam' lam0 xi0 sg0 mu0 (1 / 2) x ^ 2 /
      fam lam0 xi0 sg0 mu0 (1 / 2) x) ≤
      ENNReal.ofReal (Yq / 2 * (8 * (1.32 ^ 2 + 2 * 1.32 * (2.32 / 39) / lam0 +
        (2.32 / 39) ^ 2 * (2 / lam0 ^ 2))) + 1e-9) := by
  have hξ : (0 : ℝ) < xi0 := by norm_num [xi0]
  have hξ1 : xi0 ≤ 1 := by norm_num [xi0]
  have hσ : (0 : ℝ) < sg0 := by norm_num [sg0]
  have hlam : (0 : ℝ) < lam0 := by norm_num [lam0]
  have h1 := tail_lintegral_le (lam := lam0) (μ := mu0) hξ hξ1 hσ hlam (p := 1 / 2)
    (by norm_num) (measurableSet_Ioi (a := X)) 60
    (fun x s => 8 * gg (2 * x - s) * (1.32 + 2.32 * s / 39) ^ 2)
    (fun s hs hs60 x hx => by
      have hx' : X < x := hx
      exact sc_right_le hs (by linarith))
  refine h1.trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by norm_num)]
  refine add_le_add ?_ crude_tail_le
  -- the main part
  have hmeas : Measurable (fun s : ℝ => ENNReal.ofReal (exponentialPDFReal lam0 s *
      (8 * (1.32 + 2.32 * s / 39) ^ 2))) :=
    ((measurable_exponentialPDFReal lam0).mul (by fun_prop)).ennreal_ofReal
  have hpt : ∀ s ∈ Set.Iic (60 : ℝ), ∫⁻ x in Set.Ioi X, ENNReal.ofReal (exponentialPDFReal lam0 s *
      (8 * gg (2 * x - s) * (1.32 + 2.32 * s / 39) ^ 2)) ≤
      ENNReal.ofReal (exponentialPDFReal lam0 s * (8 * (1.32 + 2.32 * s / 39) ^ 2)) *
        ENNReal.ofReal (Yq / 2) := by
    intro s hs60
    by_cases hs0 : 0 ≤ s
    · have hwn := exponentialPDFReal_nonneg' hlam.le s
      have ha : 0 ≤ exponentialPDFReal lam0 s * (8 * (1.32 + 2.32 * s / 39) ^ 2) := by positivity
      have e : ∀ x, ENNReal.ofReal (exponentialPDFReal lam0 s *
          (8 * gg (2 * x - s) * (1.32 + 2.32 * s / 39) ^ 2)) =
          ENNReal.ofReal (exponentialPDFReal lam0 s * (8 * (1.32 + 2.32 * s / 39) ^ 2)) *
            ENNReal.ofReal (gg (2 * x - s)) := by
        intro x
        rw [← ENNReal.ofReal_mul ha]; congr 1; ring
      simp_rw [e]
      rw [lintegral_const_mul _ (by
        have : Measurable (fun x : ℝ => gg (2 * x - s)) :=
          (measurable_of_hasDerivAt hasDerivAt_gg).comp (by fun_prop)
        exact this.ennreal_ofReal)]
      refine mul_le_mul' le_rfl ?_
      obtain ⟨hI, hv⟩ := integral_gg_tail X s
      rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_restrict_of_forall_mem measurableSet_Ioi
        fun x _ => gg_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (integral_gg_tail_le hY ?_)
      have := Set.mem_Iic.1 hs60
      linarith
    · have : exponentialPDFReal lam0 s = 0 := by rw [exponentialPDFReal_eq, ite_eq_right hs0]
      simp [this]
  have hint : Integrable (fun s => exponentialPDFReal lam0 s * (8 * (1.32 + 2.32 * s / 39) ^ 2)) :=
      by
    have a0 := (integrable_exponentialPDFReal hlam).const_mul (8 * 1.32 ^ 2)
    have a1 := (integrable_mul_exponentialPDFReal (r := lam0) hlam).const_mul
      (8 * (2 * 1.32 * (2.32 / 39)))
    have a2 := (integrable_sq_mul_exponentialPDFReal (r := lam0) hlam).const_mul
      (8 * (2.32 / 39) ^ 2)
    refine ((a0.add a1).add a2).congr (Eventually.of_forall fun s => ?_)
    simp only [Pi.add_apply]; ring
  have hval : ∫ s, exponentialPDFReal lam0 s * (8 * (1.32 + 2.32 * s / 39) ^ 2) =
      8 * (1.32 ^ 2 + 2 * 1.32 * (2.32 / 39) / lam0 + (2.32 / 39) ^ 2 * (2 / lam0 ^ 2)) := by
    have a0 := (integrable_exponentialPDFReal hlam).const_mul (8 * 1.32 ^ 2)
    have a1 := (integrable_mul_exponentialPDFReal (r := lam0) hlam).const_mul
      (8 * (2 * 1.32 * (2.32 / 39)))
    have a2 := (integrable_sq_mul_exponentialPDFReal (r := lam0) hlam).const_mul
      (8 * (2.32 / 39) ^ 2)
    have e : (fun s => exponentialPDFReal lam0 s * (8 * (1.32 + 2.32 * s / 39) ^ 2)) =
        fun s => (8 * 1.32 ^ 2) * exponentialPDFReal lam0 s +
          (8 * (2 * 1.32 * (2.32 / 39))) * (s * exponentialPDFReal lam0 s) +
          (8 * (2.32 / 39) ^ 2) * (s ^ 2 * exponentialPDFReal lam0 s) := by
      funext s; ring
    have a01 : Integrable (fun s => 8 * 1.32 ^ 2 * exponentialPDFReal lam0 s +
        8 * (2 * 1.32 * (2.32 / 39)) * (s * exponentialPDFReal lam0 s)) := a0.add a1
    rw [e, integral_add a01 a2, integral_add a0 a1, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_pdf_eq_one]
    have h1 : ∫ s, s * exponentialPDFReal lam0 s = 1 / lam0 := by
      rw [← integral_pdf_mul_s]; congr 1; funext s; ring
    have h2 : ∫ s, s ^ 2 * exponentialPDFReal lam0 s = 2 / lam0 ^ 2 := by
      rw [← integral_pdf_mul_sq]; congr 1; funext s; ring
    rw [h1, h2]; field_simp
  calc ∫⁻ s in Set.Iic (60 : ℝ), ∫⁻ x in Set.Ioi X, ENNReal.ofReal (exponentialPDFReal lam0 s *
        (8 * gg (2 * x - s) * (1.32 + 2.32 * s / 39) ^ 2))
      ≤ ∫⁻ s in Set.Iic (60 : ℝ), ENNReal.ofReal (exponentialPDFReal lam0 s *
          (8 * (1.32 + 2.32 * s / 39) ^ 2)) * ENNReal.ofReal (Yq / 2) :=
        setLIntegral_mono' measurableSet_Iic hpt
    _ ≤ ∫⁻ s, ENNReal.ofReal (exponentialPDFReal lam0 s *
          (8 * (1.32 + 2.32 * s / 39) ^ 2)) * ENNReal.ofReal (Yq / 2) :=
        setLIntegral_le_lintegral _ _
    _ = (∫⁻ s, ENNReal.ofReal (exponentialPDFReal lam0 s * (8 * (1.32 + 2.32 * s / 39) ^ 2))) *
          ENNReal.ofReal (Yq / 2) := lintegral_mul_const _ hmeas
    _ = ENNReal.ofReal (∫ s, exponentialPDFReal lam0 s * (8 * (1.32 + 2.32 * s / 39) ^ 2)) *
          ENNReal.ofReal (Yq / 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun s =>
          mul_nonneg (exponentialPDFReal_nonneg' hlam.le s) (by positivity))]
    _ = ENNReal.ofReal (Yq / 2 * (8 * (1.32 ^ 2 + 2 * 1.32 * (2.32 / 39) / lam0 +
          (2.32 / 39) ^ 2 * (2 / lam0 ^ 2)))) := by
        rw [hval, ← ENNReal.ofReal_mul (by positivity), mul_comm]


theorem TR_bound {X Yq : ℝ} (hX : 99 ≤ 2 * X) (hY : 0 < Yq) (hYq : Yq ≤ 3e-4)
    (hu : uf Yq ≤ 39) : ∫ x in Set.Ioi X, gh x ^ 2 / fh x ≤ 0.0025 := by
  refine setIntegral_F_le (by norm_num) ((TR_lintegral hX hY hu).trans
    (ENNReal.ofReal_le_ofReal ?_))
  have hc : 0 ≤ 8 * (1.32 ^ 2 + 2 * 1.32 * (2.32 / 39) / lam0 +
      (2.32 / 39) ^ 2 * (2 / lam0 ^ 2)) := by norm_num [lam0]
  calc Yq / 2 * (8 * (1.32 ^ 2 + 2 * 1.32 * (2.32 / 39) / lam0 +
        (2.32 / 39) ^ 2 * (2 / lam0 ^ 2))) + 1e-9
      ≤ 3e-4 / 2 * (8 * (1.32 ^ 2 + 2 * 1.32 * (2.32 / 39) / lam0 +
        (2.32 / 39) ^ 2 * (2 / lam0 ^ 2))) + 1e-9 := by
        have := mul_le_mul_of_nonneg_right (by linarith : Yq / 2 ≤ 3e-4 / 2) hc
        linarith
    _ ≤ 0.0025 := by norm_num [lam0]

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Half

end

end TailJ

section FinalCert

/-! # `2.145 ≤ I(1/2) ≤ 2.155` -/


open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Num

open Pv Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Half
    WantedExt.Biology.ShapeConformationalRatioWanted

/- The node used to bound the right tail. -/
def lq : ℤ := -830000000

/- Checks on the end nodes and on the node `lq` (see `certCheck_sound`). -/
def endsOK (l1 lend : ℤ) : Bool :=
  decide (39 * Sc ≤ (mkNode l1).y.lo) &&
  decide (99 * Sc ≤ (Pv.sub (Pv.mul cK (mkNode lend).t) cEdge).lo) &&
  decide ((mkNode lq).y.hi * 10000 ≤ 3 * Sc) &&
  decide ((Pv.mul cK (mkNode lq).t).hi ≤ 39 * Sc + cEdge.lo)

/- The whole certificate check. -/
def certCheck : Bool :=
  match runCert ((ckL0 : ℤ) - 2 ^ 31) ckBurnL ckBurnN ckLs ckLc ckBs ckBc ckSt with
  | some s => s.ok && decide (21455 * Sc ≤ s.lo * 10000) && decide (s.up * 10000 ≤ 21500 * Sc) &&
      endsOK (stOfWords (ckSt.take 7)).la s.la
  | none => false

theorem info_lower_of {a b : ℝ} (hab : a ≤ b) {L : ℝ}
    (hL : L ≤ ∫ x in (a / 2)..(b / 2), gh x ^ 2 / fh x) : L ≤ information (1 / 2) := by
  refine hL.trans ?_
  have h0 : a / 2 ≤ b / 2 := by linarith
  rw [intervalIntegral.integral_of_le h0, information_half]
  exact setIntegral_le_integral integrable_F
    (Eventually.of_forall fun x => div_nonneg (sq_nonneg _) (fh_nonneg x))

theorem info_upper_of {a b : ℝ} (hab : a ≤ b) {U TL TR : ℝ}
    (hU : ∫ x in (a / 2)..(b / 2), gh x ^ 2 / fh x ≤ U)
    (hTL : ∫ x in Set.Iic (a / 2), gh x ^ 2 / fh x ≤ TL)
    (hTR : ∫ x in Set.Ioi (b / 2), gh x ^ 2 / fh x ≤ TR) :
    information (1 / 2) ≤ TL + U + TR := by
  have h0 : a / 2 ≤ b / 2 := by linarith
  have hsplit : ∫ x, gh x ^ 2 / fh x =
      (∫ x in Set.Iic (a / 2), gh x ^ 2 / fh x) + (∫ x in (a / 2)..(b / 2), gh x ^ 2 / fh x) +
        ∫ x in Set.Ioi (b / 2), gh x ^ 2 / fh x := by
    rw [intervalIntegral.integral_of_le h0]
    have u1 := setIntegral_union (μ := volume) (f := fun x => gh x ^ 2 / fh x)
      (Set.Iic_disjoint_Ioc le_rfl : Disjoint (Set.Iic (a / 2)) (Set.Ioc (a / 2) (b / 2)))
      measurableSet_Ioc integrable_F.integrableOn integrable_F.integrableOn
    rw [Set.Iic_union_Ioc_eq_Iic h0] at u1
    have u2 := setIntegral_union (μ := volume) (f := fun x => gh x ^ 2 / fh x)
      (Set.Iic_disjoint_Ioi le_rfl : Disjoint (Set.Iic (b / 2)) (Set.Ioi (b / 2)))
      measurableSet_Ioi integrable_F.integrableOn integrable_F.integrableOn
    rw [Set.Iic_union_Ioi, Measure.restrict_univ] at u2
    rw [u2, u1]
  rw [information_half, hsplit]
  linarith

theorem nat_add_le_of_le_sub {c a b : ℕ} (h : c ≤ a - b) (hc : 0 < c) : c + b ≤ a := by
  omega

theorem certCheck_sound (h : certCheck = true) :
    2.145 ≤ information (1 / 2) ∧ information (1 / 2) ≤ 2.155 := by
  unfold certCheck at h
  cases hc : runCert ((ckL0 : ℤ) - 2 ^ 31) ckBurnL ckBurnN ckLs ckLc ckBs ckBc ckSt with
  | none => rw [hc] at h; simp at h
  | some s =>
    rw [hc] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, endsOK] at h
    obtain ⟨⟨⟨hsok, hlo⟩, hup⟩, ⟨⟨⟨hs39, he99⟩, hy3⟩, hu39⟩⟩ := h
    obtain ⟨Ws, hWs, ⟨hA, hB, hWle, hlo', hup'⟩, hok⟩ := runCert_sound _ _ _ _ _ _ _ _ s hc
    have hS : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
    set l1 := (stOfWords (ckSt.take 7)).la with hl1
    -- the start of the numerical range
    have hY1 : 39 ≤ Yl l1 := by
      have hn := mkNode_sound l1
      have h1 : (39 : ℝ) ≤ ((mkNode l1).y.lo : ℝ) / Sc := by
        rw [le_div_iff₀ hS]; exact_mod_cast hs39
      exact h1.trans hn.1.1
    -- the end of the numerical range
    have hWe : 99 ≤ Wl s.la := by
      have hn := mkNode_sound s.la
      have h2 := nat_add_le_of_le_sub he99 (by unfold Sc; positivity)
      have h3 : (99 : ℝ) * Sc + (cEdge.hi : ℝ) ≤ ((Pv.mul cK (mkNode s.la).t).lo : ℝ) := by
        exact_mod_cast h2
      have h4 : ((Pv.mul cK (mkNode s.la).t).lo : ℝ) / Sc ≤ sg0 / xi0 * tf (Yl s.la) :=
        (mem_mul memK hn.2.1).1
      have h5 := memEdge.2
      have h3' : (99 : ℝ) + (cEdge.hi : ℝ) / Sc ≤ ((Pv.mul cK (mkNode s.la).t).lo : ℝ) / Sc := by
        rw [← sub_nonneg]
        have e : ((Pv.mul cK (mkNode s.la).t).lo : ℝ) / Sc - (99 + (cEdge.hi : ℝ) / Sc) =
            (((Pv.mul cK (mkNode s.la).t).lo : ℝ) - 99 * Sc - cEdge.hi) / Sc := by
          field_simp; ring
        rw [e]; exact div_nonneg (by linarith) hS.le
      unfold Wl; rw [uf_eq_tf]
      linarith
    -- the node for the right tail
    have hq := mkNode_sound lq
    have hYq0 : 0 < Yl lq := Yl_pos lq
    have hYq : Yl lq ≤ 3e-4 := by
      have h1 : ((mkNode lq).y.hi : ℝ) * 10000 ≤ 3 * Sc := by exact_mod_cast hy3
      have h2 : ((mkNode lq).y.hi : ℝ) / Sc ≤ 3e-4 := by
        rw [div_le_iff₀ hS]; linarith
      exact hq.1.2.trans h2
    have hYu : uf (Yl lq) ≤ 39 := by
      have h1 : ((Pv.mul cK (mkNode lq).t).hi : ℝ) ≤ 39 * Sc + (cEdge.lo : ℝ) := by
        exact_mod_cast hu39
      have h2 : ((Pv.mul cK (mkNode lq).t).hi : ℝ) / Sc ≤ 39 + (cEdge.lo : ℝ) / Sc := by
        rw [div_le_iff₀ hS]
        have : (39 + (cEdge.lo : ℝ) / Sc) * Sc = 39 * Sc + cEdge.lo := by field_simp
        rw [this]; exact h1
      have h4 : sg0 / xi0 * tf (Yl lq) ≤ ((Pv.mul cK (mkNode lq).t).hi : ℝ) / Sc :=
        (mem_mul memK hq.2.1).2
      have h5 := memEdge.1
      rw [uf_eq_tf]
      linarith
    have hTL := TL_bound hY1
    have hTR := TR_bound (X := Wl s.la / 2) (by linarith) hYq0 hYq hYu
    have hWs2 : Ws / 2 = uf (Yl l1) / 2 := by rw [hWs]; rfl
    rw [hWs2] at hlo' hup'
    have hlo2 : (2.1455 : ℝ) ≤ (s.lo : ℝ) / Sc := by
      have : (21455 : ℝ) * Sc ≤ (s.lo : ℝ) * 10000 := by exact_mod_cast hlo
      rw [le_div_iff₀ hS]; linarith
    have hup2 : (s.up : ℝ) / Sc ≤ 2.15 := by
      have : (s.up : ℝ) * 10000 ≤ 21500 * Sc := by exact_mod_cast hup
      rw [div_le_iff₀ hS]; linarith
    have hWle' : uf (Yl l1) ≤ Wl s.la := by
      have : Wl l1 ≤ Wl s.la := hWs ▸ hWle
      exact this
    constructor
    · have := info_lower_of hWle' hlo'
      linarith
    · have := info_upper_of hWle' hup' hTL hTR
      linarith


set_option maxRecDepth 100000 in
theorem certCheck_true : certCheck = true := by decide +kernel

theorem information_half_bounds :
    2.145 ≤ information (1 / 2) ∧ information (1 / 2) ≤ 2.155 :=
  certCheck_sound certCheck_true

end Domains.Biology.ComputationalBiology.ShapeConformationalRatio.Num

end

end FinalCert

section InformationBound

/-! # Fisher-information bounds for SHAPE conformational ratios -/


@[expose] public section

namespace WantedExt.Biology.ShapeConformationalRatioWanted

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Probability.Statistics.FisherInformation
open Domains.Biology.ComputationalBiology.ShapeConformationalRatio

/-- Fisher-information limit for estimating a conformational ratio from independent SHAPE
reactivities at positions with different pairing statuses. A single observation is the
weighted sum of independent unpaired and center-paired variables, whose empirical laws are
exponential (rate 1.46797) and GEV (shape 0.762581, scale 0.0492536, location 0.0395857).
With `k` positions unpaired in structure A and `ℓ` in structure B, information is
`k * I(p) + ℓ * I(1-p)`. Local unbiasedness, finite second moment and differentiation under
the integral sign are made explicit in `RegularEstimator`; the Cramér–Rao prerequisite is
already proved, as used by `cramerRao_sample`.

The numerical report `I(1/2) ≈ 2.15` is expressed as an enclosure of radius 0.005
(rounding to two decimal places), not an exact identity. The source evaluates `I(1/2)` by
numerical integration; the enclosure is derived here by a certified interval computation.
The exact equal-mixture bound is `1 / (n * I(1/2))`; the enclosure gives the conservative
constant 2.155. The source's literal `1 / (2.15 * n)` bound is included under the additional
one-sided certificate `I(1/2) ≤ 2.15`, which the rounded report alone does not imply. The
general bound with `max I(p) I(1-p)` records inverse-linear scaling in the number `n = k + ℓ`
of differing positions, with the conformational ratio fixed.

Source: T. Greenwood and C. E. Heitsch, "Deconvolving RNA Base Pairing Signals",
Section 5, equation (7), Lemma 4, and Introduction, Conclusion 2 (version 2),
https://arxiv.org/abs/1801.03055v2. -/
public theorem shape_conformational_ratio_information_bound :
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X₁ X₂ : Ω → ℝ) (p : ℝ), p ∈ Set.Ioo (0 : ℝ) 1 →
      HasLaw X₁ (lawOf volume (fun _ : ℝ => unpairedDensity) 0) P →
      HasLaw X₂ (lawOf volume (fun _ : ℝ => pairedDensity) 0) P →
      IndepFun X₁ X₂ P →
      HasLaw (fun ω => p * X₁ ω + (1 - p) * X₂ ω)
        (lawOf volume shapeDensity p) P) ∧
    (∀ p : ℝ, p ∈ Set.Ioo (0 : ℝ) 1 →
      information p = ∫ x : ℝ,
        deriv (fun q => Real.log (shapeDensity q x)) p ^ 2 * shapeDensity p x) ∧
    |information (1 / 2) - 2.15| ≤ 0.005 ∧
    (∀ (k ℓ : ℕ) (p : ℝ), p ∈ Set.Ioo (0 : ℝ) 1 →
      fisherInformation (sampleReference k ℓ) (sampleDensity k ℓ) p =
        (k : ℝ) * information p + (ℓ : ℝ) * information (1 - p)) ∧
    (∀ (k ℓ : ℕ) (p : ℝ) (T : Sample k ℓ → ℝ),
      0 < k + ℓ → p ∈ Set.Ioo (0 : ℝ) 1 → RegularEstimator k ℓ p T →
      let V := variance T (lawOf (sampleReference k ℓ) (sampleDensity k ℓ) p)
      V = (∫ x, (T x - p) ^ 2 * sampleDensity k ℓ p x ∂sampleReference k ℓ) ∧
      1 / ((k : ℝ) * information p + (ℓ : ℝ) * information (1 - p)) ≤ V ∧
      1 / ((k + ℓ : ℕ) * max (information p) (information (1 - p))) ≤ V ∧
      (p = 1 / 2 →
        1 / ((k + ℓ : ℕ) * information (1 / 2)) ≤ V ∧
        1 / (2.155 * (k + ℓ : ℕ)) ≤ V ∧
        (information (1 / 2) ≤ 2.15 → 1 / (2.15 * (k + ℓ : ℕ)) ≤ V))) := by
  have hb := Num.information_half_bounds
  refine ⟨fun Ω _ P _ X₁ X₂ p hp h₁ h₂ hi => shape_hasLaw hp h₁ h₂ hi,
    fun p _ => information_eq p, ?_, fun k ℓ p hp => fisherInformation_sample hp,
    fun k ℓ p T _ hp hreg => estimator_bounds hp hreg hb.2⟩
  rw [abs_le]
  constructor <;> linarith [hb.1, hb.2]

end WantedExt.Biology.ShapeConformationalRatioWanted

end

end InformationBound
