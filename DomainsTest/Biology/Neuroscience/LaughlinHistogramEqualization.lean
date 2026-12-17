/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.LaughlinHistogramEqualization
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tests for Laughlin histogram equalization

The examples in `DomainsTest.Biology.Neuroscience.LaughlinHistogramEqualization` exercise an
affine optimal response and a quadratic nonoptimal response to a uniform stimulus on `(0, 1)`.
The same quadratic response is optimal for the nonuniform stimulus density `p(s) = 2 * s`
on `(0, 1)`, whose CDF is `s ^ 2`. All responses have output range `(0, 2)`.
The private lemmas `DomainsTest.Biology.Neuroscience.LaughlinHistogramEqualization.unit_cdf` and
`DomainsTest.Biology.Neuroscience.LaughlinHistogramEqualization.unit_probability` compute the CDF
and normalization of the uniform stimulus.
The private lemmas
`DomainsTest.Biology.Neuroscience.LaughlinHistogramEqualization.linear_integral`,
`DomainsTest.Biology.Neuroscience.LaughlinHistogramEqualization.linear_cdf`, and
`DomainsTest.Biology.Neuroscience.LaughlinHistogramEqualization.linear_probability` compute the
integral, CDF, and normalization of the nonuniform stimulus.

Sources: S. Laughlin, "A simple coding procedure enhances a neuron's information capacity,"
Zeitschrift für Naturforschung C 36(9–10) (1981), 910–912,
https://doi.org/10.1515/znc-1981-9-1040; P. Dayan and L. F. Abbott, Theoretical Neuroscience,
MIT Press, 2001, Ch. 4, §4.2, https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/.
-/

namespace DomainsTest.Biology.Neuroscience.LaughlinHistogramEqualization

open MeasureTheory WantedExt.Biology.LaughlinHistogramEqualizationWanted

private lemma unit_cdf (s : ℝ) (hs : s ∈ Set.Ioo 0 1) :
    cdf (fun _ => 1) (Set.Ioo 0 1) s = s := by
  have hset : Set.Iic s ∩ Set.Ioo 0 1 = Set.Ioc 0 s := by
    ext x
    constructor
    · rintro ⟨hxs, hx0, hx1⟩
      exact ⟨hx0, hxs⟩
    · rintro ⟨hx0, hxs⟩
      exact ⟨hxs, hx0, hxs.trans_lt hs.2⟩
  rw [cdf, hset, integral_const]
  simp only [Measure.restrict_apply_univ, Measure.real, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hs.1.le, smul_eq_mul, mul_one]

private lemma unit_probability : ∫ _ in Set.Ioo (0 : ℝ) 1, (1 : ℝ) = 1 := by
  rw [integral_const]
  norm_num [Measure.real, Real.volume_Ioo]

example :
    (∀ y ∈ Set.Ioo (0 : ℝ) 2,
      pushDensity (fun _ => 1) (fun s => 2 * s) (fun y => y / 2) y = 1 / 2) ∧
    IntegrableOn (pushDensity (fun _ => 1) (fun s => 2 * s) (fun y => y / 2))
      (Set.Ioo 0 2) ∧
    (∫ y in Set.Ioo (0 : ℝ) 2,
      pushDensity (fun _ => 1) (fun s => 2 * s) (fun y => y / 2) y) = 1 ∧
    Measure.map (fun s : ℝ => 2 * s) (stimulusMeasure (fun _ => 1) (Set.Ioo 0 1)) =
      uniformMeasure 2 ∧
    diffEntropyExt (pushDensity (fun _ => 1) (fun s => 2 * s) (fun y => y / 2)) 2 =
      (Real.log 2 : EReal) := by
  have hd : ∀ s : ℝ, deriv (fun s : ℝ => 2 * s) s = 2 := by
    intro s
    simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul (2 : ℝ)).deriv
  have h := laughlin_histogram_equalization (Set.Ioo 0 1) isOpen_Ioo
    (Set.ordConnected_Ioo) (Set.nonempty_Ioo.mpr (by norm_num))
    (fun _ => 1) continuousOn_const (fun _ _ => by norm_num)
    (integrableOn_const (by simp [Real.volume_Ioo])) unit_probability 2 (by norm_num)
    (fun s => 2 * s) (fun y => y / 2)
    ((contDiff_const.mul contDiff_id).contDiffOn)
    (by intro a ha b hb hab; dsimp; linarith)
    (by intro s hs; constructor <;> linarith [hs.1, hs.2])
    (by intro y hy; refine ⟨y / 2, ?_, ?_⟩
        · constructor <;> linarith [hy.1, hy.2]
        · ring)
    (by intro s hs; rw [hd]; norm_num)
    (by intro y hy; constructor <;> linarith [hy.1, hy.2])
    (by intro s hs; ring)
    (by intro y hy; ring)
  have he : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 2 * s = 2 * cdf (fun _ => 1) (Set.Ioo 0 1) s := by
    intro s hs
    rw [unit_cdf s hs]
  obtain ⟨hc, hp, hj, hi, hn, hm, hb, heq, hu⟩ := h
  exact ⟨(hu he).1, hi, hn, (hu he).2, heq.mpr he⟩

example :
    diffEntropyExt
      (pushDensity (fun _ => 1) (fun s => 2 * s ^ 2) (fun y => Real.sqrt (y / 2))) 2 <
      (Real.log 2 : EReal) := by
  have hd : ∀ s : ℝ, deriv (fun s : ℝ => 2 * s ^ 2) s = 4 * s := by
    intro s
    convert ((hasDerivAt_pow 2 s).const_mul (2 : ℝ)).deriv using 1
    ring
  have hmap : ∀ y ∈ Set.Ioo (0 : ℝ) 2, Real.sqrt (y / 2) ∈ Set.Ioo 0 1 := by
    intro y hy
    have hy0 : 0 < y / 2 := by linarith [hy.1]
    have hy1 : y / 2 < 1 := by linarith [hy.2]
    exact ⟨Real.sqrt_pos.mpr hy0,
      (Real.sqrt_lt hy0.le (by norm_num : (0 : ℝ) ≤ 1)).mpr (by simpa using hy1)⟩
  have hright : ∀ y ∈ Set.Ioo (0 : ℝ) 2, 2 * Real.sqrt (y / 2) ^ 2 = y := by
    intro y hy
    rw [Real.sq_sqrt (by linarith [hy.1])]
    ring
  have hleft : ∀ s ∈ Set.Ioo (0 : ℝ) 1, Real.sqrt (2 * s ^ 2 / 2) = s := by
    intro s hs
    rw [show 2 * s ^ 2 / 2 = s ^ 2 by ring, Real.sqrt_sq hs.1.le]
  have h := laughlin_histogram_equalization (Set.Ioo 0 1) isOpen_Ioo
    Set.ordConnected_Ioo (Set.nonempty_Ioo.mpr (by norm_num))
    (fun _ => 1) continuousOn_const (fun _ _ => by norm_num)
    (integrableOn_const (by simp [Real.volume_Ioo])) unit_probability 2 (by norm_num)
    (fun s => 2 * s ^ 2) (fun y => Real.sqrt (y / 2))
    ((contDiff_const.mul (contDiff_id.pow 2)).contDiffOn)
    (by intro a ha b hb hab; dsimp; nlinarith [ha.1, hb.1])
    (by intro s hs; constructor <;> nlinarith [hs.1, hs.2])
    (by intro y hy; exact ⟨Real.sqrt (y / 2), hmap y hy, hright y hy⟩)
    (by intro s hs; rw [hd]; linarith [hs.1])
    hmap hleft hright
  obtain ⟨hc, hp, hj, hi, hn, hm, hb, heq, hu⟩ := h
  apply lt_of_le_of_ne hb
  intro he
  have hg := heq.mp he
  have hg_half := hg (1 / 2) (by norm_num)
  rw [unit_cdf (1 / 2) (by norm_num)] at hg_half
  norm_num at hg_half

private lemma linear_integral (s : ℝ) (hs : 0 ≤ s) :
    ∫ x in Set.Ioc 0 s, 2 * x = s ^ 2 := by
  rw [← intervalIntegral.integral_of_le hs]
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
    intro x hx
    simpa using hasDerivAt_pow 2 x
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul continuous_id).intervalIntegrable 0 s)

private lemma linear_cdf (s : ℝ) (hs : s ∈ Set.Ioo 0 1) :
    cdf (fun x => 2 * x) (Set.Ioo 0 1) s = s ^ 2 := by
  have hset : Set.Iic s ∩ Set.Ioo 0 1 = Set.Ioc 0 s := by
    ext x
    constructor
    · rintro ⟨hxs, hx0, hx1⟩
      exact ⟨hx0, hxs⟩
    · rintro ⟨hx0, hxs⟩
      exact ⟨hxs, hx0, hxs.trans_lt hs.2⟩
  rw [cdf, hset]
  exact linear_integral s hs.1.le

private lemma linear_probability : ∫ x in Set.Ioo (0 : ℝ) 1, 2 * x = 1 := by
  rw [← integral_Ioc_eq_integral_Ioo]
  simpa using linear_integral 1 (by norm_num)

example :
    diffEntropyExt
      (pushDensity (fun s => 2 * s) (fun s => 2 * s ^ 2)
        (fun y => Real.sqrt (y / 2))) 2 = (Real.log 2 : EReal) ∧
    (∀ y ∈ Set.Ioo (0 : ℝ) 2,
      pushDensity (fun s => 2 * s) (fun s => 2 * s ^ 2)
        (fun y => Real.sqrt (y / 2)) y = 1 / 2) ∧
    Measure.map (fun s : ℝ => 2 * s ^ 2)
      (stimulusMeasure (fun s => 2 * s) (Set.Ioo 0 1)) = uniformMeasure 2 := by
  have hd : ∀ s : ℝ, deriv (fun s : ℝ => 2 * s ^ 2) s = 4 * s := by
    intro s
    convert ((hasDerivAt_pow 2 s).const_mul (2 : ℝ)).deriv using 1
    ring
  have hmap : ∀ y ∈ Set.Ioo (0 : ℝ) 2, Real.sqrt (y / 2) ∈ Set.Ioo 0 1 := by
    intro y hy
    have hy0 : 0 < y / 2 := by linarith [hy.1]
    have hy1 : y / 2 < 1 := by linarith [hy.2]
    exact ⟨Real.sqrt_pos.mpr hy0,
      (Real.sqrt_lt hy0.le (by norm_num : (0 : ℝ) ≤ 1)).mpr (by simpa using hy1)⟩
  have hright : ∀ y ∈ Set.Ioo (0 : ℝ) 2, 2 * Real.sqrt (y / 2) ^ 2 = y := by
    intro y hy
    rw [Real.sq_sqrt (by linarith [hy.1])]
    ring
  have hleft : ∀ s ∈ Set.Ioo (0 : ℝ) 1, Real.sqrt (2 * s ^ 2 / 2) = s := by
    intro s hs
    have he : 2 * s ^ 2 / 2 = s ^ 2 := by ring
    rw [he, Real.sqrt_sq hs.1.le]
  have h := laughlin_histogram_equalization (Set.Ioo 0 1) isOpen_Ioo
    Set.ordConnected_Ioo (Set.nonempty_Ioo.mpr (by norm_num))
    (fun s => 2 * s) (continuous_const.mul continuous_id).continuousOn
    (by intro s hs; linarith [hs.1])
    ((continuous_const.mul continuous_id).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
    linear_probability 2 (by norm_num)
    (fun s => 2 * s ^ 2) (fun y => Real.sqrt (y / 2))
    ((contDiff_const.mul (contDiff_id.pow 2)).contDiffOn)
    (by intro a ha b hb hab; dsimp; nlinarith [ha.1, hb.1])
    (by intro s hs; constructor <;> nlinarith [hs.1, hs.2])
    (by intro y hy; exact ⟨Real.sqrt (y / 2), hmap y hy, hright y hy⟩)
    (by intro s hs; rw [hd]; linarith [hs.1])
    hmap hleft hright
  have he : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      2 * s ^ 2 = 2 * cdf (fun s => 2 * s) (Set.Ioo 0 1) s := by
    intro s hs
    rw [linear_cdf s hs]
  obtain ⟨hc, hp, hj, hi, hn, hm, hb, heq, hu⟩ := h
  exact ⟨heq.mpr he, hu he⟩

end DomainsTest.Biology.Neuroscience.LaughlinHistogramEqualization
