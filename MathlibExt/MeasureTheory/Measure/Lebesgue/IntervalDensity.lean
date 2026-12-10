/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Density along centered open intervals

Work with the real ratio of the Lebesgue measure inside $(x-t,x+t)$ to its length, as in
Sheldon Axler, *Measure, Integration & Real Analysis*, §4B, 4.22–4.24, pp. 112–113
(https://measure.axler.net/).
-/

@[expose] public section

open Set MeasureTheory Filter Metric
open scoped Topology

namespace Real

/-- **Density measured by centered intervals.** For $E\subseteq\mathbb R$, the assertion that
$E$ has density $d\in\mathbb R$ at $x$ means that $|E\cap(x-t,x+t)|/(2t)$ tends to $d$ as
$t$ tends to zero through positive numbers, where the numerator is Lebesgue outer measure.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §4B, Definition 4.22, p.
112 (https://measure.axler.net/). -/
def HasIntervalDensity (E : Set ℝ) (x d : ℝ) : Prop :=
  Tendsto (fun t ↦ volume.real (E ∩ Ioo (x - t) (x + t)) / (2 * t)) (𝓝[>] 0) (𝓝 d)

private lemma volume_real_Icc_inter_Ioo (a b c d : ℝ) :
    volume.real (Icc a b ∩ Ioo c d) = max (min b d - max a c) 0 := by
  have h := measure_congr (ae_eq_set_inter (s := Icc a b) (μ := volume) .rfl
    (Ioo_ae_eq_Icc (a := c) (b := d)))
  rw [measureReal_def, h, ← measureReal_def, Icc_inter_Icc, Real.volume_real_Icc]

/-- **Density of a closed interval, including its endpoints.** If $a<b$, the density of $[a,b]$
at $x$ is one for $a<x<b$, one half at $a$ or $b$, and zero outside $[a,b]$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §4B, Example 4.23, p.
112 (https://measure.axler.net/); Axler treats the unit interval, and the version for arbitrary
nondegenerate endpoints is derived here. -/
theorem hasIntervalDensity_Icc {a b : ℝ} (hab : a < b) (x : ℝ) :
    HasIntervalDensity (Icc a b) x
      (if x ∈ Ioo a b then 1 else if x = a ∨ x = b then 1 / 2 else 0) := by
  apply tendsto_const_nhds.congr'
  simp_rw [volume_real_Icc_inter_Ioo]
  rcases lt_trichotomy x a with h | rfl | h
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds (sub_pos.mpr h))]
      with t ht ht'
    have h0 : 0 < t := ht
    simp [mem_Ioo, not_lt_of_ge h.le, h.ne, (h.trans hab).ne, min_eq_right (by linarith : x+t ≤ b),
      max_eq_left (by linarith : x-t ≤ a), max_eq_right (by linarith : x+t-a ≤ 0)]
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds (sub_pos.mpr hab))]
      with t ht ht'
    have h0 : 0 < t := ht
    simp [min_eq_right (by linarith : x+t ≤ b), max_eq_left (by linarith : x-t ≤ x),
      max_eq_left h0.le, mem_Ioo]
    field_simp
  · rcases lt_trichotomy x b with h' | rfl | h'
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          (eventually_lt_nhds (lt_min (sub_pos.mpr h) (sub_pos.mpr h')))] with t ht ht'
      have h0 : 0 < t := ht
      obtain ⟨ht₁, ht₂⟩ := lt_min_iff.mp ht'
      simp [mem_Ioo, h, h', min_eq_right (by linarith : x+t ≤ b),
        max_eq_right (by linarith : a ≤ x-t), show x+t-(x-t) = 2*t by ring,
        max_eq_left (show 0 ≤ 2*t by positivity), h0.ne']
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds (sub_pos.mpr h))]
        with t ht ht'
      have h0 : 0 < t := ht
      simp [mem_Ioo, min_eq_left (by linarith : x ≤ x+t), max_eq_right (by linarith : a ≤ x-t),
        max_eq_left h0.le]
      field_simp
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds (sub_pos.mpr h'))]
        with t ht ht'
      have h0 : 0 < t := ht
      simp [mem_Ioo, not_lt_of_ge h'.le, h.ne', h'.ne', min_eq_left (by linarith : b ≤ x+t),
        max_eq_right (by linarith : a ≤ x-t), max_eq_right (by linarith : b-(x-t) ≤ 0)]

/-- **Density one on a measurable set and zero off it.** For a Lebesgue measurable subset
$E\subseteq\mathbb R$, almost every $x$ has the following density for $E$: one if $x\in E$,
zero if $x\notin E$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §4B, result 4.24, p. 113
(https://measure.axler.net/). -/
theorem ae_hasIntervalDensity_indicator {E : Set ℝ} (hE : NullMeasurableSet E volume) :
    ∀ᵐ x, HasIntervalDensity E x (E.indicator (fun _ ↦ (1 : ℝ)) x) := by
  obtain ⟨B, _, hm, heq⟩ := hE.exists_measurable_subset_ae_eq
  let g := B.indicator (fun _ ↦ (1 : ℝ))
  have hg : LocallyIntegrable g volume := (locallyIntegrable_const _).indicator hm
  have h := IsUnifLocDoublingMeasure.ae_tendsto_average volume hg 1
  filter_upwards [h, heq] with x hx hxB
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), x ∈ closedBall x (1 * t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using mem_closedBall_self (x := x) (le_of_lt ht)
  have hxg : E.indicator (fun _ ↦ (1 : ℝ)) x = g x := by
    by_cases hxE : x ∈ E <;> simp_all [g, Set.indicator]
  rw [hxg]
  refine (hx (fun _ : ℝ ↦ x) id tendsto_id hmem).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hEb : volume (E ∩ Ioo (x-t) (x+t)) = volume (B ∩ Ioo (x-t) (x+t)) :=
    measure_congr (ae_eq_set_inter heq.symm .rfl)
  change (⨍ y in closedBall x t, g y) = _
  rw [setAverage_eq, Real.volume_real_closedBall (le_of_lt ht), smul_eq_mul, Real.closedBall_eq_Icc,
    integral_Icc_eq_integral_Ioo, integral_indicator hm, Measure.restrict_restrict hm,
    setIntegral_const, smul_eq_mul, mul_one, measureReal_def, measureReal_def, hEb, div_eq_inv_mul]

end Real
