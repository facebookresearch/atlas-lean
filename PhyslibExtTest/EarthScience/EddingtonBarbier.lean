/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import PhyslibExt.EarthScience.EddingtonBarbier

/-!
# Eddington–Barbier relation checks

Concrete consumers of `PhyslibExt.Physics.eddington_barbier`: the affine source
`S t = 2 + 2 * t` in direction `μ = 1 / 2` with intensity `I t = 3 + 2 * t`, giving
emergent intensity `3`, direction intensities `I₀ ν = 2 + 2 * ν`, flux `10 * π / 3`,
and limb-darkening quotient `(2 + 2 * ν) / 4`.

## i. Overview

These are elaboration and non-vacuity checks, not new results. The instance is
non-degenerate: nonzero slope `b = 2`, interior direction `μ = 1 / 2`, and nonzero
`a + b = 4`, so the intensity, flux, and limb-darkening cases are all exercised.

## ii. Key results

The private `PhyslibExtTest.EarthScience.EddingtonBarbier.concrete_instance` supplies
the hypotheses and conclusions used by the concrete checks.

## iii. Table of contents

- A. Concrete checks

## iv. References

- `PhyslibExt.EarthScience.EddingtonBarbier`
-/

namespace PhyslibExtTest.EarthScience.EddingtonBarbier

open Filter MeasureTheory Set
open scoped Topology

/-- `PhyslibExtTest.EarthScience.EddingtonBarbier.concrete_instance` applies the
Eddington–Barbier relation at `S t = 2 + 2 * t`, `I t = 3 + 2 * t`,
`μ = 1 / 2`: the affine source satisfies the transfer equation with
`μ * I' = 1 = I - S`, and the weighted intensity vanishes at infinity. -/
private theorem concrete_instance :
    let I₀ : ℝ → ℝ := fun ν => ∫ t in Ici (0 : ℝ), ((2 : ℝ) + 2 * t) * Real.exp (-t / ν) / ν
    IntegrableOn (fun t => ((2 : ℝ) + 2 * t) * Real.exp (-t / (1 / 2)) / (1 / 2)) (Ici 0)
      ∧ (fun t : ℝ => (3 : ℝ) + 2 * t) 0 = I₀ (1 / 2) ∧
      ∀ (a b : ℝ) (_hLinear : ∀ t ∈ Ici (0 : ℝ), ((2 : ℝ) + 2 * t) = a + b * t),
        (((fun t : ℝ => (3 : ℝ) + 2 * t) 0 = a + b * (1 / 2)
          ∧ (fun t : ℝ => (3 : ℝ) + 2 * t) 0 = (2 : ℝ) + 2 * (1 / 2)) ∧
        (∀ ν ∈ Ioc (0 : ℝ) 1, I₀ ν = a + b * ν ∧ I₀ ν = (2 : ℝ) + 2 * ν) ∧
        IntervalIntegrable (fun ν => I₀ ν * ν) volume 0 1 ∧
        (let F : ℝ := 2 * Real.pi * ∫ ν in (0 : ℝ)..1, I₀ ν * ν
         F = Real.pi * (a + 2 * b / 3) ∧ F = Real.pi * ((2 : ℝ) + 2 * (2 / 3))) ∧
        (a + b ≠ 0 → ∀ ν ∈ Ioc (0 : ℝ) 1, I₀ ν / I₀ 1 = (a + b * ν) / (a + b))) := by
  refine PhyslibExt.Physics.eddington_barbier (fun t : ℝ => 2 + 2 * t)
    (fun t : ℝ => 3 + 2 * t) (1 / 2 : ℝ) ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨by norm_num, by norm_num⟩
  · have h : Continuous fun t : ℝ => 2 + 2 * t := by fun_prop
    exact h.continuousOn
  · refine ⟨2, fun t ht => ?_⟩
    have ht0 : (0 : ℝ) ≤ t := ht
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 + 2 * t)]
    rw [mul_add, mul_one]
  · exact ((differentiable_const 3).add
      ((differentiable_const 2).mul differentiable_id)).differentiableOn
  · intro t ht
    have hdiff : DifferentiableWithinAt ℝ (fun x : ℝ => x) (Ici 0) t :=
      differentiableWithinAt_id
    have e1 : derivWithin (fun t : ℝ => 3 + 2 * t) (Ici 0) t
        = derivWithin (fun y : ℝ => 2 * y) (Ici 0) t :=
      derivWithin_const_add 3
    have e2 : derivWithin (fun y : ℝ => 2 * y) (Ici 0) t
        = 2 * derivWithin (fun x : ℝ => x) (Ici 0) t :=
      derivWithin_const_mul 2 hdiff
    have e3 : derivWithin (fun x : ℝ => x) (Ici 0) t = 1 :=
      derivWithin_id' t (Ici 0) (uniqueDiffOn_Ici 0 t ht)
    have hderiv : derivWithin (fun t : ℝ => 3 + 2 * t) (Ici 0) t = 2 := by
      rw [e1, e2, e3]; ring
    rw [hderiv]
    change (1 / 2 : ℝ) * 2 = ((3 : ℝ) + 2 * t) - ((2 : ℝ) + 2 * t)
    ring
  · have h2t : Filter.Tendsto (fun t : ℝ => 2 * t) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_id
    have hA := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h2t
    have hB := Real.tendsto_exp_neg_atTop_nhds_zero.comp h2t
    have h := (hB.const_mul 3).add hA
    have h0 : Filter.Tendsto
        (fun t : ℝ => 3 * Real.exp (-(2 * t)) + ((2 * t) ^ 1 * Real.exp (-(2 * t))))
        Filter.atTop (𝓝 0) := by
      simpa using h
    exact Filter.Tendsto.congr (fun t => by
      have hexp : (-(2 * t) : ℝ) = -t / (1 / 2) := by ring
      rw [hexp, pow_one]
      ring) h0

/-- Integrability of the weighted source at `μ = 1 / 2`. -/
example : IntegrableOn
    (fun t => ((2 : ℝ) + 2 * t) * Real.exp (-t / (1 / 2)) / (1 / 2)) (Ici 0) := by
  obtain ⟨hint, -, -⟩ := concrete_instance
  exact hint

/-- Emergent intensity: `I 0 = 3`. -/
example : (fun t : ℝ => (3 : ℝ) + 2 * t) 0 = 3 := by
  obtain ⟨-, -, hlin⟩ := concrete_instance
  obtain ⟨⟨hval, -⟩, -, -, -, -⟩ := hlin 2 2 (fun t _ => rfl)
  exact hval.trans (by norm_num)

/-- Emergent intensity equals the source at `μ`: `I 0 = S (1 / 2)`. -/
example : (fun t : ℝ => (3 : ℝ) + 2 * t) 0 = (fun t : ℝ => (2 : ℝ) + 2 * t) (1 / 2) := by
  obtain ⟨-, -, hlin⟩ := concrete_instance
  obtain ⟨⟨-, hIS⟩, -, -, -, -⟩ := hlin 2 2 (fun t _ => rfl)
  exact hIS

/-- Direction intensity at `ν = 1 / 2`: `I₀ (1 / 2) = 3`. -/
example : (∫ t in Ici (0 : ℝ), ((2 : ℝ) + 2 * t) * Real.exp (-t / (1 / 2)) / (1 / 2)) = 3 := by
  obtain ⟨-, -, hlin⟩ := concrete_instance
  obtain ⟨-, hdir, -, -, -⟩ := hlin 2 2 (fun t _ => rfl)
  have hμ : ((1 : ℝ) / 2) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hval, -⟩ := hdir (1 / 2) hμ
  exact hval.trans (by norm_num)

/-- Direction intensity at the surface normal `ν = 1`: `I₀ 1 = 4`. -/
example : (∫ t in Ici (0 : ℝ), ((2 : ℝ) + 2 * t) * Real.exp (-t / 1) / 1) = 4 := by
  obtain ⟨-, -, hlin⟩ := concrete_instance
  obtain ⟨-, hdir, -, -, -⟩ := hlin 2 2 (fun t _ => rfl)
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_refl 1⟩
  obtain ⟨hval, -⟩ := hdir 1 h1
  exact hval.trans (by norm_num)

/-- Source evaluation at `ν = 1 / 2`: `I₀ (1 / 2) = S (1 / 2)`. -/
example : (∫ t in Ici (0 : ℝ), ((2 : ℝ) + 2 * t) * Real.exp (-t / (1 / 2)) / (1 / 2))
    = (2 : ℝ) + 2 * (1 / 2) := by
  obtain ⟨-, -, hlin⟩ := concrete_instance
  obtain ⟨-, hdir, -, -, -⟩ := hlin 2 2 (fun t _ => rfl)
  have hμ : ((1 : ℝ) / 2) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact (hdir (1 / 2) hμ).2

/-- The direction-weighted intensity is interval-integrable on `[0, 1]`. -/
example : IntervalIntegrable
    (fun ν => (∫ t in Ici (0 : ℝ), ((2 : ℝ) + 2 * t) * Real.exp (-t / ν) / ν) * ν)
    volume 0 1 := by
  obtain ⟨-, -, hlin⟩ := concrete_instance
  obtain ⟨-, -, hInt, -, -⟩ := hlin 2 2 (fun t _ => rfl)
  exact hInt

/-- Emergent flux: `F = 10 * π / 3`. -/
example : 2 * Real.pi * (∫ ν in (0 : ℝ)..1,
      (∫ t in Ici (0 : ℝ), ((2 : ℝ) + 2 * t) * Real.exp (-t / ν) / ν) * ν)
    = 10 * Real.pi / 3 := by
  obtain ⟨-, -, hlin⟩ := concrete_instance
  obtain ⟨-, -, -, hF, -⟩ := hlin 2 2 (fun t _ => rfl)
  obtain ⟨hF1, -⟩ := hF
  exact hF1.trans (by ring)

/-- Flux equals `π * S (2 / 3)`. -/
example : 2 * Real.pi * (∫ ν in (0 : ℝ)..1,
      (∫ t in Ici (0 : ℝ), ((2 : ℝ) + 2 * t) * Real.exp (-t / ν) / ν) * ν)
    = Real.pi * ((2 : ℝ) + 2 * (2 / 3)) := by
  obtain ⟨-, -, hlin⟩ := concrete_instance
  obtain ⟨-, -, -, hF, -⟩ := hlin 2 2 (fun t _ => rfl)
  obtain ⟨-, hF2⟩ := hF
  exact hF2

/-- Limb darkening at `ν = 1 / 2`: the quotient is `3 / 4`. -/
example : (∫ t in Ici (0 : ℝ), ((2 : ℝ) + 2 * t) * Real.exp (-t / (1 / 2)) / (1 / 2))
      / (∫ t in Ici (0 : ℝ), ((2 : ℝ) + 2 * t) * Real.exp (-t / 1) / 1) = 3 / 4 := by
  obtain ⟨-, -, hlin⟩ := concrete_instance
  obtain ⟨-, -, -, -, hlimb⟩ := hlin 2 2 (fun t _ => rfl)
  have hμ : ((1 : ℝ) / 2) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h4 : ((2 : ℝ) + 2) ≠ 0 := by norm_num
  have hq := hlimb h4 (1 / 2) hμ
  exact hq.trans (by norm_num)

end PhyslibExtTest.EarthScience.EddingtonBarbier
