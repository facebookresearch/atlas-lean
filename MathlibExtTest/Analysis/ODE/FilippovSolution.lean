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

/-- The constant field has the constant as its only Filippov value, and a straight line is a
Filippov solution of it. -/
example (c : ℝ) : filippovSet (fun _ : ℝ => c) 3 = {c} := filippovSet_const c 3

/-- Exponential growth `u t = exp t` is a Filippov solution of `u' = u` (a classical solution of
a continuous field). -/
example : IsFilippovSolution (fun x : ℝ => x) Real.exp :=
  IsFilippovSolution.of_hasDerivAt continuous_id Real.contDiff_exp
    fun t => Real.hasDerivAt_exp t

end MathlibExtTest.Analysis.ODE.FilippovSolution
