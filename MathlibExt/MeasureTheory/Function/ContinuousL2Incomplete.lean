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
import MathlibExt.Analysis.FunctionalAnalysis.ClosedL2SubspaceOfContinuousFiniteDim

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
open MathlibExt.Analysis.FunctionalAnalysis.ClosedL2SubspaceOfContinuousFiniteDimWanted

namespace ContinuousL2Incomplete

local notation "I" => unitInterval

/-- **Continuous functions on $[0,1]$ are not complete for the $L^2$ norm.** The map
$C([0,1])\to L^2([0,1])$ sending a function to its class is injective, and its range is not
complete. Hence $C([0,1])$, real or complex, with $\langle f,g\rangle=\int_0^1f\,\bar g$ is not a
Hilbert space.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 19.1, p. 214, https://bass.math.uconn.edu/. The answer and its proof are derived
here. -/
theorem injective_and_not_isComplete (𝕜 : Type*) [RCLike 𝕜] :
    Function.Injective (ContinuousMap.toLp (E := 𝕜) 2 (volume : Measure I) 𝕜) ∧
      ¬ IsComplete (range (ContinuousMap.toLp (E := 𝕜) 2 (volume : Measure I) 𝕜)) := by
  have := isOpenPosMeasure_volume_Icc
  refine ⟨ContinuousMap.toLp_injective _, fun hc ↦ ?_⟩
  set T := ContinuousMap.toLp (E := 𝕜) 2 (volume : Measure I) 𝕜
  -- a closed dense range would be everything
  have hfact : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
  have huniv : range T = univ := by
    have hd := ContinuousMap.toLp_denseRange 𝕜 (volume : Measure I) (p := 2) 𝕜 (by norm_num)
    exact hd.closure_range ▸ hc.isClosed.closure_eq.symm
  -- the indicator of `[0, 1/2]` is not continuous almost everywhere
  set S : Set I := {x | (x : ℝ) ≤ 1 / 2}
  have hS : MeasurableSet S := measurableSet_le measurable_subtype_coe measurable_const
  set χ : Lp 𝕜 2 (volume : Measure I) :=
    indicatorConstLp 2 hS (measure_ne_top _ _) (1 : 𝕜)
  obtain ⟨f, hf⟩ : χ ∈ range T := huniv ▸ mem_univ χ
  have hae : (f : I → 𝕜) =ᵐ[volume] S.indicator fun _ ↦ (1 : 𝕜) :=
    (ContinuousMap.coeFn_toLp (𝕜 := 𝕜) (p := 2) (volume : Measure I) f).symm.trans
      (hf ▸ indicatorConstLp_coeFn)
  set U₁ : Set I := {x | (x : ℝ) < 1 / 2}
  set U₂ : Set I := {x | 1 / 2 < (x : ℝ)}
  have hU₁ : IsOpen U₁ := isOpen_lt continuous_subtype_val continuous_const
  have hU₂ : IsOpen U₂ := isOpen_lt continuous_const continuous_subtype_val
  have h1 : EqOn f (fun _ ↦ (1 : 𝕜)) U₁ := by
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure I)) ?_ hU₁ f.continuous.continuousOn
      continuousOn_const
    rw [Filter.EventuallyEq, ae_restrict_iff' hU₁.measurableSet]
    filter_upwards [hae] with x hx hxU
    rw [hx, indicator_of_mem (show x ∈ S from (show (x : ℝ) ≤ 1 / 2 from le_of_lt hxU))]
  have h2 : EqOn f (fun _ ↦ (0 : 𝕜)) U₂ := by
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure I)) ?_ hU₂ f.continuous.continuousOn
      continuousOn_const
    rw [Filter.EventuallyEq, ae_restrict_iff' hU₂.measurableSet]
    filter_upwards [hae] with x hx hxU
    rw [hx, indicator_of_notMem (show x ∉ S from (show ¬ (x : ℝ) ≤ 1 / 2 from not_le.mpr hxU))]
  -- both pieces accumulate at `1/2`, contradicting continuity there
  set p : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp₁ : p ∈ closure U₁ := by
    change p ∈ closure (Iio p)
    rw [closure_Iio' (show (Iio p).Nonempty from ⟨0, by change (0 : ℝ) < 1 / 2; norm_num⟩)]
    exact le_rfl
  have hp₂ : p ∈ closure U₂ := by
    change p ∈ closure (Ioi p)
    rw [closure_Ioi' (show (Ioi p).Nonempty from ⟨1, by change (1 / 2 : ℝ) < 1; norm_num⟩)]
    exact le_rfl
  have e1 := h1.closure f.continuous continuous_const hp₁
  have e2 := h2.closure f.continuous continuous_const hp₂
  simp only at e1 e2
  rw [e1] at e2
  exact one_ne_zero e2

end ContinuousL2Incomplete
