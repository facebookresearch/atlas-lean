/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.EarthScience.MilneEddingtonResidualIntensity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the Milne–Eddington residual intensity

The private definitions
`PhyslibExtTest.EarthScience.MilneEddingtonResidualIntensity.intensity`,
`PhyslibExtTest.EarthScience.MilneEddingtonResidualIntensity.line`,
`PhyslibExtTest.EarthScience.MilneEddingtonResidualIntensity.continuum`, and
`PhyslibExtTest.EarthScience.MilneEddingtonResidualIntensity.residualFlux` describe affine
solutions and their angular flux ratio.
`PhyslibExtTest.EarthScience.MilneEddingtonResidualIntensity.intensity_derivative` and
`PhyslibExtTest.EarthScience.MilneEddingtonResidualIntensity.intensity_decay` verify the
transfer and decay hypotheses used by
`PhyslibExtTest.EarthScience.MilneEddingtonResidualIntensity.model`.

`PhyslibExtTest.EarthScience.MilneEddingtonResidualIntensity.positive_gradient_absorption`
and the examples use `PhyslibExt.Physics.milneEddington_residualIntensity` through that model
to test an interior direction, strict absorption, zero opacity with positive gradient,
zero gradient with positive opacity, monotonicity, and the strong-opacity limit.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace PhyslibExtTest.EarthScience.MilneEddingtonResidualIntensity

private noncomputable def intensity (a c μ t : ℝ) : ℝ := a + c * (t + μ)

private noncomputable def line (a b β : ℝ) : ℝ → ℝ → ℝ := intensity a (b / (1 + β))

private noncomputable def continuum (a b : ℝ) : ℝ → ℝ → ℝ := intensity a b

private noncomputable def residualFlux (a b β : ℝ) : ℝ :=
  (2 * Real.pi * ∫ μ in (0 : ℝ)..1, line a b β μ 0 * μ) /
    (2 * Real.pi * ∫ μ in (0 : ℝ)..1, continuum a b μ 0 * μ)

private theorem intensity_derivative (a c μ t : ℝ) :
    HasDerivAt (intensity a c μ) c t := by
  change HasDerivAt (fun x : ℝ => a + c * (x + μ)) c t
  simpa only [mul_one, id_eq] using
    (((hasDerivAt_id t).add_const μ).const_mul c).const_add a

private theorem intensity_decay (a c μ : ℝ) (hμ : 0 < μ) :
    Tendsto (fun t => Real.exp (-t / μ) * intensity a c μ t) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t / μ) atTop atTop := by
    simpa only [div_eq_mul_inv, id_eq] using tendsto_id.atTop_mul_const (inv_pos.mpr hμ)
  have he : Tendsto (fun t : ℝ => Real.exp (-t / μ)) atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def] using Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hq : Tendsto (fun t : ℝ => (t / μ) * Real.exp (-t / μ)) atTop (𝓝 0) := by
    simpa only [pow_one, neg_div, Function.comp_def] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht
  have h := (he.const_mul a).add ((hq.add he).const_mul (c * μ))
  have hEq : (fun t : ℝ => Real.exp (-t / μ) * intensity a c μ t) =
      (fun t : ℝ => a * Real.exp (-t / μ) +
        c * μ * ((t / μ) * Real.exp (-t / μ) + Real.exp (-t / μ))) := by
    funext t
    dsimp [intensity]
    field_simp [ne_of_gt hμ]
  rw [hEq]
  simpa only [mul_zero, add_zero] using h

private theorem model (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    (∀ β ∈ Ici (0 : ℝ), ∀ μ ∈ Ioc (0 : ℝ) 1,
      line a b β μ 0 / continuum a b μ 0 =
        (a + b * μ / (1 + β)) / (a + b * μ)) ∧
    (∀ β ∈ Ici (0 : ℝ),
      residualFlux a b β = (a + (2 / 3) * b / (1 + β)) / (a + (2 / 3) * b) ∧
      (β = 0 ∨ b = 0 → residualFlux a b β = 1)) ∧
    AntitoneOn (residualFlux a b) (Ici 0) ∧
    Tendsto (residualFlux a b) atTop (𝓝 (a / (a + (2 / 3) * b))) := by
  have hDiff : ∀ c μ : ℝ, DifferentiableOn ℝ (intensity a c μ) (Ici 0) :=
    fun c μ t _ => (intensity_derivative a c μ t).differentiableAt.differentiableWithinAt
  have hODE : ∀ c μ t : ℝ, t ∈ Ici (0 : ℝ) →
      μ * derivWithin (intensity a c μ) (Ici 0) t =
        intensity a c μ t - (a + c * t) := by
    intro c μ t ht
    rw [(intensity_derivative a c μ t).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici 0 t ht)]
    dsimp [intensity]
    ring
  have h := PhyslibExt.Physics.milneEddington_residualIntensity a b ha hb
    (fun t => a + b * t) (fun _ _ => rfl) (line a b) (continuum a b)
    (fun β _ μ _ => hDiff (b / (1 + β)) μ) (fun μ _ => hDiff b μ)
    (fun β _ μ _ t ht => by
      simpa only [line, div_mul_eq_mul_div, mul_div_assoc] using
        hODE (b / (1 + β)) μ t ht)
    (fun μ _ t ht => hODE b μ t ht)
    (fun β _ μ hμ => intensity_decay a (b / (1 + β)) μ hμ.1)
    (fun μ hμ => intensity_decay a b μ hμ.1)
  exact ⟨fun β hβ μ hμ => (h.1 β hβ μ hμ).2.2,
    fun β hβ => ⟨(h.2.2.2.1 β hβ).2.2.1, (h.2.2.2.1 β hβ).2.2.2.2.2⟩,
    h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- `PhyslibExtTest.EarthScience.MilneEddingtonResidualIntensity.positive_gradient_absorption`
tests the interior-direction intensity ratio and strict flux absorption at `a = b = β = 1`. -/
public theorem positive_gradient_absorption :
    let Iν : ℝ → ℝ → ℝ → ℝ := fun β μ t => 1 + (1 / (1 + β)) * (t + μ)
    let Ic : ℝ → ℝ → ℝ := fun μ t => 1 + 1 * (t + μ)
    let R : ℝ → ℝ := fun β =>
      (2 * Real.pi * ∫ μ in (0 : ℝ)..1, Iν β μ 0 * μ) /
        (2 * Real.pi * ∫ μ in (0 : ℝ)..1, Ic μ 0 * μ)
    Iν 1 (1 / 2) 0 / Ic (1 / 2) 0 = 5 / 6 ∧ R 1 = 4 / 5 ∧ R 1 < 1 := by
  change line 1 1 1 (1 / 2) 0 / continuum 1 1 (1 / 2) 0 = 5 / 6 ∧
    residualFlux 1 1 1 = 4 / 5 ∧ residualFlux 1 1 1 < 1
  have h := model 1 1 (by norm_num) (by norm_num)
  have hi := h.1 1 (by norm_num) (1 / 2) (by constructor <;> norm_num)
  have hf := (h.2.1 1 (by norm_num)).1
  norm_num at hi hf
  exact ⟨hi, hf, by rw [hf]; norm_num⟩

example : residualFlux 1 1 0 = 1 := by
  exact ((model 1 1 (by norm_num) (by norm_num)).2.1 0 (by norm_num)).2 (Or.inl rfl)

example : residualFlux 1 0 2 = 1 := by
  exact ((model 1 0 (by norm_num) (by norm_num)).2.1 2 (by norm_num)).2 (Or.inr rfl)

example : residualFlux 1 1 2 ≤ residualFlux 1 1 1 := by
  exact (model 1 1 (by norm_num) (by norm_num)).2.2.1
    (by norm_num) (by norm_num) (by norm_num)

example : Tendsto (residualFlux 1 1) atTop (𝓝 (3 / 5)) := by
  have h := (model 1 1 (by norm_num) (by norm_num)).2.2.2
  norm_num at h
  exact h

end PhyslibExtTest.EarthScience.MilneEddingtonResidualIntensity
