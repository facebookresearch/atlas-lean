/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.OpenRectangleLeibniz
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open OpenRectangleLeibniz Set BoxIntegral Function

private abbrev J := Ioo (0 : ℝ) 1
private abbrev U := Ioo (-1 : ℝ) 1
private noncomputable def wave (x : ℝ) := Real.sin x⁻¹
private noncomputable def kernel (x y : ℝ) := y * wave x
private abbrev B : Box (Fin 1) := ⟨0, 1, fun _ => zero_lt_one⟩

private lemma cw : ContinuousOn wave J := Real.continuous_sin.comp_continuousOn
  (continuousOn_id.inv₀ (fun _ hx => hx.1.ne'))

private lemma cp : ContinuousOn (fun p : ℝ × ℝ => wave p.1) (J ×ˢ U) :=
  cw.comp continuous_fst.continuousOn (fun _ h => h.1)

private lemma cf : ContinuousOn kernel.uncurry (J ×ˢ U) := continuous_snd.continuousOn.mul cp
private lemma bp (x : ℝ) (_ : x ∈ J) (y : ℝ) (_ : y ∈ U) : |wave x| ≤ 1 := Real.abs_sin_le_one _
private lemma bf (x : ℝ) (hx : x ∈ J) (y : ℝ) (hy : y ∈ U) : |kernel x y| ≤ 1 := by
  rw [kernel, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)).trans (bp x hx y hy)
private lemma hd (x : ℝ) (_ : x ∈ J) (y : ℝ) (_ : y ∈ U) : HasDerivAt (kernel x) (wave x) y := by
  change HasDerivAt (fun t : ℝ => t * wave x) (wave x) y
  simpa using (hasDerivAt_id' y).mul_const (wave x)

-- Bounded oscillation at the missing spatial endpoint does not obstruct the derivative formula.
example : HasDerivAt (fun y => ∫ x in (0 : ℝ)..1, kernel x y) (∫ x in (0 : ℝ)..1, wave x) 0 :=
  (contDiffOn_intervalIntegral (p := fun x _ => wave x) zero_lt_one cf cp bf bp hd).2
    0 (by norm_num [U])

-- The derivative slice has an actual tagged integral, not just a totalized integral value.
example : HasIntegral B IntegrationParams.Riemann (fun z => J.indicator wave (z 0))
    BoxAdditiveMap.volume (∫ x in (0 : ℝ)..1, wave x) :=
  hasIntegral_open_slice zero_lt_one cw (fun x hx => bp x hx 0 (by norm_num [U]))

-- At y=0 the section vanishes, but the derivative is the integral of the oscillating slice.
private noncomputable def T (y : ℝ) := BoxIntegral.integral B IntegrationParams.Riemann
  (fun z => J.indicator (fun x => kernel x y) (z 0)) BoxAdditiveMap.volume

example : T 0 = 0 ∧ HasDerivAt T (∫ x in (0 : ℝ)..1, wave x) 0 := by
  obtain ⟨-, h⟩ := tagged_leibniz (p := fun x _ => wave x) zero_lt_one cf cp bf bp hd
  obtain ⟨-, -, hD⟩ := h 0 (by norm_num [U])
  have hI := hasIntegral_open_slice zero_lt_one cw (fun x hx => bp x hx 0 (by norm_num [U]))
  refine ⟨?_, ?_⟩
  · simp [T, kernel]
  · rw [← hI.integral_eq]; exact hD
