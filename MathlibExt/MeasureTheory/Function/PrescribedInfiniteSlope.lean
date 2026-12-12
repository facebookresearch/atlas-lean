/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Infinite slopes on a prescribed null set

Cover the null set by open sets so small that their weighted indicators have summable
integrals. The primitive of the resulting density has large secant slopes near every point
of the null set, on both sides. Monotone functions are differentiable almost everywhere,
which also gives the converse.
-/

public section

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace MeasureTheory

private lemma exists_integrable_local_lower_bounds {A : Set ℝ} (hA : volume A = 0) :
    ∃ g : ℝ → ℝ, Integrable g ∧ (∀ x, 0 ≤ g x) ∧ ∀ n : ℕ, ∃ U : Set ℝ,
      A ⊆ U ∧ IsOpen U ∧ ∀ᵐ x, x ∈ U → (n : ℝ) ≤ g x := by
  let c (n : ℕ) : ℝ≥0∞ := n + 1
  let e (n : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ n / c n
  have hc (n : ℕ) : c n ≠ 0 := by simp [c]
  have hc' (n : ℕ) : c n ≠ ∞ := by simp [c]
  have he (n : ℕ) : volume A < e n := by
    rw [hA]; exact ENNReal.div_pos (pow_ne_zero _ (by norm_num)) (hc' _)
  choose U hAU hU hvol using fun n ↦ A.exists_isOpen_lt_of_lt (e n) (he n)
  let u (n : ℕ) := (U n).indicator (fun _ ↦ c n)
  let G (x : ℝ) := ∑' n, u n x
  have hm (n : ℕ) : Measurable (u n) := measurable_const.indicator (hU n).measurableSet
  have hG : Measurable G := Measurable.tsum hm
  have hI : ∫⁻ x, G x ≠ ∞ := by
    change (∫⁻ x, ∑' n, u n x) ≠ ∞
    rw [lintegral_tsum (fun n ↦ (hm n).aemeasurable)]
    apply ne_top_of_le_ne_top (show (2 : ℝ≥0∞) ≠ ∞ by norm_num)
    rw [← ENNReal.tsum_geometric_two]
    apply tsum_le_tsum
    intro n
    change (∫⁻ x, (U n).indicator (fun _ ↦ c n) x) ≤ _
    rw [lintegral_indicator_const (hU n).measurableSet]
    exact (mul_le_mul_of_nonneg_left (hvol n).le bot_le).trans_eq
      (ENNReal.mul_div_cancel (hc n) (hc' n))
  refine ⟨fun x ↦ (G x).toReal, integrable_toReal_of_lintegral_ne_top hG.aemeasurable hI,
    fun _ ↦ ENNReal.toReal_nonneg, fun n ↦ ⟨U n, hAU n, hU n, ?_⟩⟩
  filter_upwards [ae_lt_top hG hI] with x hx hxU
  have hval : u n x = c n := indicator_of_mem hxU _
  have hle : c n ≤ G x := hval ▸ le_tsum (fun i ↦ u i x) n
  have H := ENNReal.toReal_mono hx.ne hle
  simp only [c, ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top,
    ENNReal.toReal_natCast, ENNReal.toReal_one] at H
  linarith

/-- **Null sets admit infinite slopes of strictly increasing, locally absolutely continuous maps.**
For a subset $A$ of the real line, its Lebesgue outer measure is zero if and only if some
strictly increasing real function $F$, absolutely continuous on every compact interval, has
$(F(y)-F(x))/(y-x)\to+\infty$ as $y\to x$, $y\ne x$, for every $x\in A$. The assertion is
about all points of $A$ and does not specify the slopes at points outside $A$.

Source: the construction on the unit interval is posed as an exercise in Richard F. Bass,
*Real Analysis for Graduate Students*, version 5.0, §14.6, Exercise 14.13, p. 139,
https://bass.math.uconn.edu/. The hint on p. 440 uses small open covers and primitives of
indicators. The proof here uses weighted indicators, allows arbitrary null sets on the line,
and adds a constant density for strict increase. The converse follows from almost-everywhere
differentiability of monotone functions. -/
theorem volume_eq_zero_iff_exists_strictMono_infinite_slope (A : Set ℝ) :
    volume A = 0 ↔ ∃ F : ℝ → ℝ, StrictMono F ∧ (∀ a b, AbsolutelyContinuousOnInterval F a b) ∧
      ∀ x ∈ A, Tendsto (slope F x) (𝓝[≠] x) atTop := by
  constructor
  · intro hA
    obtain ⟨g, hg, hg0, hcover⟩ := exists_integrable_local_lower_bounds hA
    let f (x : ℝ) := 1 + g x
    have hi (a b : ℝ) : IntervalIntegrable f volume a b :=
      intervalIntegrable_const.add hg.intervalIntegrable
    let F (x : ℝ) := ∫ t in (0 : ℝ)..x, f t
    have hinc (a b : ℝ) : F b - F a = ∫ t in a..b, f t :=
      intervalIntegral.integral_interval_sub_left (hi 0 b) (hi 0 a)
    have hs : StrictMono F := by
      intro a b hab
      have hle := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ ↦ (1 : ℝ))
        hab.le intervalIntegrable_const (hi a b) (fun t _ ↦ le_add_of_nonneg_right (hg0 t))
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, ← hinc] at hle
      linarith
    refine ⟨F, hs, fun a b ↦ ?_, fun x hx ↦ tendsto_atTop.mpr fun M ↦ ?_⟩
    · have hac := (hi a b).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
      have hconst : LipschitzOnWith 0 (fun _ : ℝ ↦ F a) (uIcc a b) :=
        (LipschitzWith.const _).lipschitzOnWith
      apply (hconst.absolutelyContinuousOnInterval.add hac).congr
      intro y _
      exact intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a y)
    · obtain ⟨n, hn⟩ := exists_nat_ge M
      obtain ⟨U, hAU, ho, hu⟩ := hcover n
      obtain ⟨l, r, hxlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds (hAU hx))
      have hb {a b : ℝ} (hab : a < b) (ha : a ∈ Ioo l r) (hb : b ∈ Ioo l r) :
          (n : ℝ) ≤ slope F a b := by
        have hle : (fun _ : ℝ ↦ (n : ℝ)) ≤ᵐ[volume.restrict (Icc a b)] f := by
          filter_upwards [ae_restrict_of_ae hu, ae_restrict_mem measurableSet_Icc] with t ht ht'
          have htU : t ∈ U := hsub ⟨ha.1.trans_le ht'.1, ht'.2.trans_lt hb.2⟩
          dsimp [f]; linarith [ht htU]
        have H := intervalIntegral.integral_mono_ae_restrict hab.le intervalIntegrable_const
          (hi a b) hle
        rw [intervalIntegral.integral_const, smul_eq_mul, ← hinc] at H
        rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hab), mul_comm]; exact H
      have hev : ∀ᶠ y in 𝓝[≠] x, y ∈ Ioo l r := nhdsWithin_le_nhds (Ioo_mem_nhds hxlr.1 hxlr.2)
      filter_upwards [hev, self_mem_nhdsWithin] with y hy hyx
      rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hyx) with h | h
      · rw [slope_comm]; exact hn.trans (hb h hy hxlr)
      · exact hn.trans (hb h hxlr hy)
  · rintro ⟨F, hs, _, hA⟩
    apply measure_mono_null (t := {x | ¬DifferentiableAt ℝ F x}) _
      (ae_iff.mp hs.monotone.ae_differentiableAt)
    intro x hx hd
    exact hd.hasDerivAt.tendsto_slope.not_tendsto (disjoint_nhds_atTop _) (hA x hx)

end MeasureTheory
