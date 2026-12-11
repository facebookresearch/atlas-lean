/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Continuous functions are not complete for the `L²` norm

The map sending a continuous function on $[0,1]$ to its class in $L^2([0,1])$ is injective, so
the $L^2$ inner product makes $C([0,1])$ an inner product space, isometric to the range of this
map. That range is dense in $L^2$, but it misses the indicator of $[0,1/2]$, which agrees almost
everywhere with $1$ on $[0,1/2)$ and with $0$ on $(1/2,1]$. So the range is not closed, hence not
complete, and $C([0,1])$ is not a Hilbert space for the $L^2$ inner product.
-/

public section

open MeasureTheory Set Topology

namespace ContinuousL2Incomplete

local notation "I" => unitInterval

/-- Nonempty relatively open subsets of `[0, 1]` have positive Lebesgue measure. -/
private instance : (volume : Measure I).IsOpenPosMeasure where
  open_pos U hU hne := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
    set a := max ((x : ℝ) - ε) 0
    set b := min ((x : ℝ) + ε) 1
    have hab : a < b := by
      have hx0 : (0 : ℝ) ≤ x := x.2.1
      have hx1 : (x : ℝ) ≤ 1 := x.2.2
      simp only [a, b, max_lt_iff, lt_min_iff]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    have hsub : ((↑) : I → ℝ) ⁻¹' Ioo a b ⊆ U := fun y hy ↦ hball (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have h1 := hy.1; have h2 := hy.2
      simp only [a, b, max_lt_iff, lt_min_iff] at h1 h2
      constructor <;> linarith [h1.1, h2.1])
    have himage : ((↑) : I → ℝ) '' (((↑) : I → ℝ) ⁻¹' Ioo a b) = Ioo a b := by
      rw [Subtype.image_preimage_coe, inter_eq_right]
      intro y hy
      exact ⟨(le_max_right _ _).trans hy.1.le, hy.2.le.trans (min_le_right _ _)⟩
    have hpos : volume (((↑) : I → ℝ) ⁻¹' Ioo a b) ≠ 0 := by
      rw [unitInterval.volume_def, Measure.comap_apply _ Subtype.val_injective
        (fun s hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image' hs)
        _ (measurableSet_Ioo.preimage measurable_subtype_coe), himage, Real.volume_Ioo]
      simpa using hab
    exact (pos_iff_ne_zero.mpr hpos).trans_le (measure_mono hsub) |>.ne'

/-- **Continuous functions on $[0,1]$ are not complete for the $L^2$ norm.** The map
$C([0,1])\to L^2([0,1])$ sending a function to its class is injective, and its range is not
complete. Hence $C([0,1])$ with $\langle f,g\rangle=\int_0^1f\,g$ is not a Hilbert space.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 19.1, p. 215, https://bass.math.uconn.edu/. The answer and its proof are derived
here. -/
theorem injective_and_not_isComplete :
    Function.Injective (ContinuousMap.toLp (E := ℝ) 2 (volume : Measure I) ℝ) ∧
      ¬ IsComplete (range (ContinuousMap.toLp (E := ℝ) 2 (volume : Measure I) ℝ)) := by
  refine ⟨ContinuousMap.toLp_injective _, fun hc ↦ ?_⟩
  set T := ContinuousMap.toLp (E := ℝ) 2 (volume : Measure I) ℝ
  -- a closed dense range would be everything
  have hfact : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
  have huniv : range T = univ := by
    have hd := ContinuousMap.toLp_denseRange ℝ (volume : Measure I) (p := 2) ℝ (by norm_num)
    exact hd.closure_range ▸ hc.isClosed.closure_eq.symm
  -- the indicator of `[0, 1/2]` is not continuous almost everywhere
  set S : Set I := {x | (x : ℝ) ≤ 1 / 2}
  have hS : MeasurableSet S := measurableSet_le measurable_subtype_coe measurable_const
  set χ : Lp ℝ 2 (volume : Measure I) :=
    indicatorConstLp 2 hS (measure_ne_top _ _) (1 : ℝ)
  obtain ⟨f, hf⟩ : χ ∈ range T := huniv ▸ mem_univ χ
  have hae : (f : I → ℝ) =ᵐ[volume] S.indicator fun _ ↦ (1 : ℝ) :=
    (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (volume : Measure I) f).symm.trans
      (hf ▸ indicatorConstLp_coeFn)
  set U₁ : Set I := {x | (x : ℝ) < 1 / 2}
  set U₂ : Set I := {x | 1 / 2 < (x : ℝ)}
  have hU₁ : IsOpen U₁ := isOpen_lt continuous_subtype_val continuous_const
  have hU₂ : IsOpen U₂ := isOpen_lt continuous_const continuous_subtype_val
  have h1 : EqOn f (fun _ ↦ (1 : ℝ)) U₁ := by
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure I)) ?_ hU₁ f.continuous.continuousOn
      continuousOn_const
    rw [Filter.EventuallyEq, ae_restrict_iff' hU₁.measurableSet]
    filter_upwards [hae] with x hx hxU
    rw [hx, indicator_of_mem (show x ∈ S from (show (x : ℝ) ≤ 1 / 2 from le_of_lt hxU))]
  have h2 : EqOn f (fun _ ↦ (0 : ℝ)) U₂ := by
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure I)) ?_ hU₂ f.continuous.continuousOn
      continuousOn_const
    rw [Filter.EventuallyEq, ae_restrict_iff' hU₂.measurableSet]
    filter_upwards [hae] with x hx hxU
    rw [hx, indicator_of_notMem (show x ∉ S from (show ¬ (x : ℝ) ≤ 1 / 2 from not_le.mpr hxU))]
  -- both pieces accumulate at `1/2`, contradicting continuity there
  set p : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp₁ : p ∈ closure U₁ := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨⟨max (1 / 2 - ε / 2) 0, le_max_right _ _, max_le (by linarith) zero_le_one⟩, ?_, ?_⟩
    · change max (1 / 2 - ε / 2) 0 < 1 / 2
      exact max_lt (by linarith) (by norm_num)
    · rw [Subtype.dist_eq, Real.dist_eq]
      change |1 / 2 - max (1 / 2 - ε / 2) 0| < ε
      have hm₁ := le_max_left (1 / 2 - ε / 2) 0
      have hm₂ : max (1 / 2 - ε / 2) 0 ≤ 1 / 2 := max_le (by linarith) (by norm_num)
      rw [abs_lt]; constructor <;> linarith
  have hp₂ : p ∈ closure U₂ := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨⟨min (1 / 2 + ε / 2) 1, le_min (by linarith) zero_le_one, min_le_right _ _⟩, ?_, ?_⟩
    · change 1 / 2 < min (1 / 2 + ε / 2) 1
      exact lt_min (by linarith) (by norm_num)
    · rw [Subtype.dist_eq, Real.dist_eq]
      change |1 / 2 - min (1 / 2 + ε / 2) 1| < ε
      have hm₁ := min_le_left (1 / 2 + ε / 2) 1
      have hm₂ : 1 / 2 ≤ min (1 / 2 + ε / 2) 1 := le_min (by linarith) (by norm_num)
      rw [abs_lt]; constructor <;> linarith
  have e1 := h1.closure f.continuous continuous_const hp₁
  have e2 := h2.closure f.continuous continuous_const hp₂
  simp only at e1 e2
  rw [e1] at e2
  exact one_ne_zero e2

end ContinuousL2Incomplete
