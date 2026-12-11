/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.MechanismDesign.SeparateSalesComonotonic
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Tactic

/-!
# Tests for separate sales under comonotonic values

* In the monopoly environment, the sure allocation of the good gives the value as utility.
* Values uniform on `[0, 1]` have the density `1`, which is continuous and positive; the
  distribution function is `F(θ) = θ`, the quantile is the identity, and the virtual valuation
  `2θ - 1` crosses zero at `1/2`.
* With two goods of uniform values, the theorem applies: under the comonotonic distribution, the
  law of `(V, V)` for `V` uniform, it has the uniform marginals, and no mechanism of the joint
  environment earns more than `R*`. Posting the price `1/2` earns `1/4` for each good, so
  `R* ≥ 1/2`.
-/

open MeasureTheory Set
open Domains.Economics.MechanismDesign.RobustScreening
open Domains.Economics.MechanismDesign.SeparateSalesComonotonic
open MathlibExt.GameTheory.MechanismDesign

namespace DomainsTest.Economics.MechanismDesign.SeparateSalesComonotonic

/-! ### The monopoly environment -/

-- The sure allocation of the good.
noncomputable def sureGood : ProbabilityMeasure GoodAlloc :=
  ⟨Measure.dirac getGood, inferInstance⟩

example (θ : Icc (0 : ℝ) 1) :
    (monopolyEnvironment 1).expectedUtility sureGood θ = (θ : ℝ) := by
  rw [expectedUtility_monopolyEnvironment]
  simp [probGood, sureGood, measureReal_def]

/-! ### Uniform values -/

-- The uniform distribution of a value on `[0, 1]`.
noncomputable def uniformValue : ProbabilityMeasure (Icc (0 : ℝ) 1) := ⟨volume, inferInstance⟩

theorem map_uniformValue :
    (uniformValue : Measure (Icc (0 : ℝ) 1)).map Subtype.val =
      (volume.restrict (Icc 0 1)).withDensity fun _ => ENNReal.ofReal 1 := by
  rw [ENNReal.ofReal_one]
  exact unitInterval.measurePreserving_coe.map_eq.trans withDensity_one.symm

theorem cumulative_one (θ : ℝ) : cumulative (fun _ => 1) θ = θ := by
  simp [cumulative]

theorem integral_one : ∫ _ in (0 : ℝ)..1, (1 : ℝ) = 1 := by
  simp

theorem virtualValue_one (θ : ℝ) :
    SingleParameter.virtualValue (fun _ => 1) 0 1 integral_one θ = 2 * θ - 1 := by
  rw [virtualValue_eq, cumulative_one]
  ring

theorem virtualValue_one_crossing (θ : ℝ) :
    (θ < 1 / 2 → SingleParameter.virtualValue (fun _ => 1) 0 1 integral_one θ < 0) ∧
      (1 / 2 < θ → 0 < SingleParameter.virtualValue (fun _ => 1) 0 1 integral_one θ) := by
  rw [virtualValue_one]
  constructor <;> intro h <;> linarith

-- The quantile of the uniform distribution is the identity on `[0, 1]`.
example {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : quantile 1 (fun _ => 1) z = z := by
  have h := quantile_cumulative (π := uniformValue) continuousOn_const (fun _ _ => one_pos)
    map_uniformValue hz
  rwa [cumulative_one] at h

-- Posting the price `1/2` earns `1/4`.
example : 1 / 4 ≤ (monopolyEnvironment 1).optimalRevenue uniformValue := by
  have h := mul_measureReal_le_optimalRevenue 1 (1 / 2) uniformValue
  have hset : (uniformValue : Measure (Icc (0 : ℝ) 1)).real {θ | 1 / 2 ≤ (θ : ℝ)} = 1 / 2 := by
    have himg : Subtype.val '' {θ : Icc (0 : ℝ) 1 | 1 / 2 ≤ (θ : ℝ)} = Icc (1 / 2) 1 := by
      ext x
      simp only [mem_image, mem_ofPred_eq, Subtype.exists, mem_Icc, exists_and_left,
        exists_prop, exists_eq_right_right]
      constructor
      · rintro ⟨h1, -, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by linarith, h2⟩
    simp only [measureReal_def, uniformValue, ProbabilityMeasure.coe_mk, unitInterval.volume_apply,
      himg, Real.volume_Icc]
    norm_num
  rw [hset] at h
  linarith

/-! ### Two goods with uniform values -/

-- Under the comonotonic distribution of two uniform values, no mechanism of the joint environment
-- earns more than `R*`.
example : ∃ μ : ProbabilityMeasure (Fin 2 → Icc (0 : ℝ) 1),
    μ ∈ marginalSet (fun _ => uniformValue) ∧
      ∀ x t, IsJointMechanism (fun _ : Fin 2 => monopolyEnvironment 1) x t →
        ∫ θ, t θ ∂(μ : Measure (Fin 2 → Icc (0 : ℝ) 1)) ≤
          separateOptimalRevenue (fun _ : Fin 2 => monopolyEnvironment 1)
            (fun _ => uniformValue) := by
  have h := comonotonic_mem_marginalSet_and_integral_le_separateOptimalRevenue
    (G := Fin 2) (θb := fun _ => 1) (π := fun _ => uniformValue) (f := fun _ _ => 1)
    (fun _ => continuousOn_const) (fun _ _ _ => one_pos) (fun _ => map_uniformValue)
    (fun _ => integral_one) (fun _ => ⟨1 / 2, fun θ _ => virtualValue_one_crossing θ⟩)
  obtain ⟨⟨μ, hμ⟩, hall⟩ := h
  exact ⟨μ, hall μ hμ⟩

end DomainsTest.Economics.MechanismDesign.SeparateSalesComonotonic
