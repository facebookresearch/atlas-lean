/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Calculus.DSlope

/-!
# Holomorphic roots of nonvanishing functions

A continuous root branch supplied by simple connectedness is holomorphic wherever the original
holomorphic function is nonzero.
-/

open Filter Metric Set
open scoped Topology

namespace MathlibExt.Analysis.Complex.HolomorphicRoot

@[expose] public section

/-- A continuous square root of a holomorphic function is holomorphic away from zeros. -/
private lemma hasDerivAt_sqrt {U : Set ℂ} (hUo : IsOpen U) {G s : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G U) (hs : ContinuousOn s U)
    (hsq : ∀ z ∈ U, s z ^ 2 = G z) {x : ℂ} (hx : x ∈ U) (hsx : s x ≠ 0) :
    HasDerivAt s (deriv G x / (2 * s x)) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hGdiff : DifferentiableAt ℂ G x := hG.differentiableAt (hUo.mem_nhds hx)
  have hGslope : Tendsto (slope G x) (𝓝[≠] x) (𝓝 (deriv G x)) :=
    hasDerivAt_iff_tendsto_slope.mp hGdiff.hasDerivAt
  have hscont : ContinuousAt s x := hs.continuousAt (hUo.mem_nhds hx)
  have hsum : Tendsto (fun y => s y + s x) (𝓝[≠] x) (𝓝 (2 * s x)) := by
    have h1 : Tendsto (fun y => s y + s x) (𝓝 x) (𝓝 (s x + s x)) :=
      hscont.add continuousAt_const
    have h2 : s x + s x = 2 * s x := by ring
    rw [h2] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hne : (2 : ℂ) * s x ≠ 0 := mul_ne_zero (by norm_num) hsx
  have hev : ∀ᶠ y in 𝓝[≠] x, s y + s x ≠ 0 := hsum.eventually_ne hne
  have hdiv : Tendsto (fun y => slope G x y / (s y + s x)) (𝓝[≠] x)
      (𝓝 (deriv G x / (2 * s x))) :=
    hGslope.div hsum hne
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := ({x}ᶜ : Set ℂ)),
    mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hx), hev] with y hyx hyU hysum
  have hyx' : y ≠ x := hyx
  have hGy : G y - G x = (s y - s x) * (s y + s x) := by
    rw [← hsq y hyU, ← hsq x hx]
    ring
  rw [slope_def_field, slope_def_field, hGy]
  have hyx0 : y - x ≠ 0 := sub_ne_zero.mpr hyx'
  field_simp

/-- On a simply connected open set, a nonvanishing holomorphic function has a holomorphic square
root.

Source: derived here from `Complex.exists_continuousOn_pow_eq` and differentiation of the square
identity. -/
theorem exists_holomorphic_sqrt {U : Set ℂ} (hUo : IsOpen U)
    (hUc : IsSimplyConnected U) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G U)
    (hG0 : ∀ z ∈ U, G z ≠ 0) :
    ∃ s : ℂ → ℂ, DifferentiableOn ℂ s U ∧ ∀ z ∈ U, s z ^ 2 = G z := by
  have hcont : ContinuousOn G U := hG.continuousOn
  have hU0 : (0 : ℂ) ∉ G '' U := by
    rintro ⟨z, hzU, hGz⟩
    exact hG0 z hzU hGz
  obtain ⟨s, hsc, hsq⟩ :=
    Complex.exists_continuousOn_pow_eq hUc hUo hcont hU0 (by norm_num : 2 ≠ 0)
  refine ⟨s, fun z hz => ?_, fun z hz => hsq z⟩
  have hsz : s z ≠ 0 := by
    intro h0
    have h1 := hsq z
    rw [h0] at h1
    simp only [zero_pow (by norm_num : 2 ≠ 0)] at h1
    exact hG0 z hz h1.symm
  have hder : HasDerivAt s (deriv G z / (2 * s z)) z :=
    hasDerivAt_sqrt hUo hG hsc (fun w _ => hsq w) hz hsz
  exact hder.differentiableAt.differentiableWithinAt

end

end MathlibExt.Analysis.Complex.HolomorphicRoot
