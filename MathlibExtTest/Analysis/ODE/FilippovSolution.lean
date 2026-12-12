/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.FilippovSolution
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory Metric Set
open MathlibExt.Analysis.ODE.FilippovSolution

namespace MathlibExtTest.Analysis.ODE.FilippovSolution

/-- The switching field `x ↦ -1` for `x < 0` and `x ↦ 1` for `x ≥ 0` on the line. -/
noncomputable def switch (x : ℝ) : ℝ := if x < 0 then -1 else 1

/-- At the discontinuity of the switching field, the Filippov set is the whole segment between
the two one-sided values: both `-1` and `1` survive the removal of any null set, and the convex
hull joins them. -/
theorem Icc_subset_filippovSet_switch : Icc (-1 : ℝ) 1 ⊆ filippovSet switch 0 := by
  intro v hv
  rw [mem_filippovSet_iff]
  intro δ hδ N hN
  have hpos : ∃ a ∈ Ioo (0 : ℝ) δ, a ∉ N := by
    by_contra h
    push Not at h
    have := measure_mono_null (fun a ha => h a ha) hN
    simp [Real.volume_Ioo] at this
    linarith
  have hneg : ∃ a ∈ Ioo (-δ) 0, a ∉ N := by
    by_contra h
    push Not at h
    have := measure_mono_null (fun a ha => h a ha) hN
    simp [Real.volume_Ioo] at this
    linarith
  obtain ⟨a, ha, haN⟩ := hpos
  obtain ⟨b, hb, hbN⟩ := hneg
  have h1 : (1 : ℝ) ∈ switch '' (ball 0 δ \ N) :=
    ⟨a, ⟨by rw [Real.ball_eq_Ioo]; constructor <;> linarith [ha.1, ha.2], haN⟩, by
      simp [switch, not_lt.mpr ha.1.le]⟩
  have h2 : (-1 : ℝ) ∈ switch '' (ball 0 δ \ N) :=
    ⟨b, ⟨by rw [Real.ball_eq_Ioo]; constructor <;> linarith [hb.1, hb.2], hbN⟩, by
      simp [switch, hb.2]⟩
  have hsub : ({-1, 1} : Set ℝ) ⊆ switch '' (ball 0 δ \ N) :=
    Set.insert_subset h2 (Set.singleton_subset_iff.2 h1)
  have hv' : v ∈ convexHull ℝ ({-1, 1} : Set ℝ) := by
    rw [convexHull_pair, segment_eq_Icc (by norm_num)]
    exact hv
  exact subset_closure (convexHull_mono hsub hv')

theorem switch_eq_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) : switch x = 1 := by
  simp [switch, not_lt.mpr hx]

/-- The Filippov set is local: at the point `1`, where the switching field is continuous, it is
the single value there, although the field takes the value `-1` elsewhere. In particular it is
not the closed convex hull of all values of the field. -/
theorem filippovSet_switch_one : filippovSet switch 1 = {1} := by
  refine Subset.antisymm ?_ ?_
  · intro v hv
    rw [mem_filippovSet_iff] at hv
    have h := hv (1 / 2) (by norm_num) ∅ (by simp)
    have hsub : switch '' (ball (1 : ℝ) (1 / 2) \ ∅) ⊆ {1} := by
      rintro _ ⟨x, hx, rfl⟩
      rw [sdiff_empty, Real.ball_eq_Ioo] at hx
      exact switch_eq_one_of_nonneg (by linarith [hx.1])
    have h' := closure_mono (convexHull_mono hsub) h
    rwa [convexHull_singleton, closure_singleton] at h'
  · rw [Set.singleton_subset_iff]
    have hev : switch =ᶠ[nhds (1 : ℝ)] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
        fun x hx => switch_eq_one_of_nonneg (le_of_lt hx)
    have hc : ContinuousAt switch 1 := continuousAt_const.congr hev.symm
    have := mem_filippovSet_of_continuousAt hc
    rwa [switch_eq_one_of_nonneg zero_le_one] at this

/-- The Filippov set ignores null sets: for the indicator of `{0}`, whose value at `0` is `1`
while it is `0` everywhere else, the set at `0` is `{0}`, not the segment `[0, 1]` that the
closed convex hull of the values on the ball would give. -/
theorem filippovSet_indicator_zero :
    filippovSet (Set.indicator ({0} : Set ℝ) fun _ => (1 : ℝ)) 0 = {0} := by
  refine Subset.antisymm ?_ ?_
  · intro v hv
    rw [mem_filippovSet_iff] at hv
    have h := hv 1 one_pos {0} (by simp)
    have hsub : (Set.indicator ({0} : Set ℝ) fun _ => (1 : ℝ)) '' (ball (0 : ℝ) 1 \ {0}) ⊆
        {0} := by
      rintro _ ⟨x, hx, rfl⟩
      simp [Set.indicator, hx.2]
    have h' := closure_mono (convexHull_mono hsub) h
    rwa [convexHull_singleton, closure_singleton] at h'
  · rw [Set.singleton_subset_iff]
    have hclos : (0 : ℝ) ∈ closure ({0}ᶜ : Set ℝ) := by
      rw [(dense_compl_singleton (0 : ℝ)).closure_eq]
      trivial
    exact mem_filippovSet_of_eqOn_open (G := fun _ => (0 : ℝ)) isOpen_compl_singleton hclos
      (fun x hx => by simpa [Set.indicator] using hx) continuousAt_const

/-- The constant field has the constant as its only Filippov value. -/
example (c : ℝ) : filippovSet (fun _ : ℝ => c) 3 = {c} := filippovSet_const c 3

/-- Exponential growth `u t = exp t` is a Filippov solution of `u' = u` (a classical solution of
a continuous field). -/
example : IsFilippovSolution (fun x : ℝ => x) Real.exp :=
  IsFilippovSolution.of_hasDerivAt continuous_id fun t => Real.hasDerivAt_exp t

end MathlibExtTest.Analysis.ODE.FilippovSolution
