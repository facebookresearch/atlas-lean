/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.KnowledgeSpillovers
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for growth with copying from leaders

The model with adjustment cost `C(x) = (x² - 1/4)/2` (so `δ = 1/2`), `ρ = 1/2`, `γ = 1`,
`β = 13/21` and `α = 1` has the steady-state equilibrium `x = 3/5`, `ε = 13/21`, `z_m = 1/2` and
`h(z) = z⁻²` on `[1/2, 1]`, whose only median is `2/3`; its growth function is increasing where
`C < 1`, and its lower end of the support tends to `1` as the spillover vanishes.
-/

@[expose] public noncomputable section

open Set Filter Topology Domains.Economics.KnowledgeSpillovers

namespace DomainsTest.Economics.KnowledgeSpillovers

-- The adjustment cost `C(x) = (x² - 1/4)/2`, with `C(1/2) = 0`, `C' = x` and `C'' = 1`.
def costC (x : ℝ) : ℝ := (x ^ 2 - 1 / 4) / 2

-- `C'(x) = x`.
theorem hasDerivAt_costC (x : ℝ) : HasDerivAt costC x x :=
  (((hasDerivAt_pow 2 x).sub_const (1 / 4 : ℝ)).div_const 2).congr_deriv (by norm_num)

-- `C' = id`.
theorem deriv_costC : deriv costC = fun x => x :=
  funext fun x => (hasDerivAt_costC x).deriv

/-- The model with `C(x) = (x² - 1/4)/2`, `δ = 1/2`, `ρ = 1/2`, `γ = 1`, `β = 13/21`, `α = 1`. -/
def sampleModel : Model where
  C := costC
  δ := 1 / 2
  ρ := 1 / 2
  γ := 1
  β := 13 / 21
  α := fun _ => 1
  differentiableOn_C := fun x _ => (hasDerivAt_costC x).differentiableAt.differentiableWithinAt
  differentiableOn_deriv_C := by
    rw [deriv_costC]
    exact differentiableOn_id
  deriv_C_pos := fun x hx => by rw [deriv_costC]; exact hx
  deriv_deriv_C_pos := fun x _ => by rw [deriv_costC, deriv_id'']; exact one_pos
  δ_pos := by norm_num
  δ_lt_one := by norm_num
  C_one_sub_δ := by norm_num [costC]
  ρ_pos := by norm_num
  ρ_lt_one := by norm_num
  γ_pos := by norm_num
  β_pos := by norm_num
  α_pos := fun _ _ => one_pos
  continuousOn_α := continuousOn_const
  bddAbove_α := ⟨1, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩

/-- The equilibrium density `h(z) = z⁻²` on `[1/2, 1]`, in the form of the definition. -/
def sampleDensity (z : ℝ) : ℝ :=
  if 1 / 2 ≤ z then 13 / 21 * z ^ (-1 - (13 / 21 : ℝ) / (13 / 21)) / (13 / 21 * 1) else 0

private lemma sampleDensity_eq {z : ℝ} (hz : 1 / 2 ≤ z) : sampleDensity z = z ^ (-2 : ℝ) := by
  simp only [sampleDensity, hz, ↓reduceIte]
  norm_num

private lemma integral_sampleDensity {w : ℝ} (hw : 1 / 2 ≤ w) (hw1 : w ≤ 1) :
    ∫ z in w..1, sampleDensity z = 1 / w - 1 := by
  have hw0 : 0 < w := by linarith
  rw [intervalIntegral.integral_congr (g := fun z : ℝ => z ^ (-2 : ℝ)) fun z hz => by
    rw [uIcc_of_le hw1] at hz
    exact sampleDensity_eq (hw.trans hz.1)]
  have h0 : (0 : ℝ) ∉ uIcc w 1 := by
    rw [uIcc_of_le hw1]
    exact fun h => by linarith [h.1]
  rw [integral_rpow (Or.inr ⟨by norm_num, h0⟩)]
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.one_rpow, Real.rpow_neg_one]
  field_simp
  ring

/-- `(3/5, 1/2, 13/21, h)` is a steady-state equilibrium of `sampleModel`. -/
theorem sample_isEquilibrium :
    sampleModel.IsEquilibrium (3 / 5) (1 / 2) (13 / 21) sampleDensity where
  one_sub_δ_lt := by norm_num [sampleModel]
  C_lt_one := by norm_num [sampleModel, costC]
  zm_nonneg := by norm_num
  zm_le_one := by norm_num
  ε_nonneg := by norm_num
  ε_lt_one := by norm_num
  one_sub_ε := by
    simp only [Model.growthFunction, sampleModel, deriv_costC, costC]
    norm_num
  density_eq := fun z hz => by
    simp only [sampleDensity, hz.1, ↓reduceIte, sampleModel]
  density_zero := fun z hz => by
    simp only [sampleDensity, not_le.mpr hz.2, ↓reduceIte]
  integral_density := by
    rw [integral_sampleDensity le_rfl (by norm_num)]
    norm_num

-- The only median of the equilibrium distribution is `2/3`.
example : ∀ z, IsPercentile (1 / 2) sampleDensity (1 / 2) z ↔ z = 2 / 3 := by
  have hiff := (sample_isEquilibrium.percentile_strictMono (by norm_num)).2.1 (1 / 2)
    ⟨by norm_num, by norm_num⟩
  have hmed : IsPercentile (1 / 2) sampleDensity (1 / 2) (2 / 3) := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    rw [integral_sampleDensity (by norm_num) (by norm_num)]
    norm_num
  intro z
  rw [hiff z, ← (hiff (2 / 3)).1 hmed]

-- The lower end of the support is the `0`-th percentile, and the equation (21) holds.
example : (1 / 2 : ℝ) = percentile sampleModel.α ((13 / 21) / sampleModel.β) 0 ∧
    (13 / 21) / sampleModel.β *
      ∫ z in (1 / 2 : ℝ)..1, z ^ (-1 - (13 / 21) / sampleModel.β) / sampleModel.α z = 1 :=
  ⟨(sample_isEquilibrium.percentile_strictMono (by norm_num)).2.2.1,
    (sample_isEquilibrium.percentile_strictMono (by norm_num)).1⟩

-- The growth function of `sampleModel` is strictly increasing on `(1/2, 3/2)`.
example : StrictMonoOn sampleModel.growthFunction (Ioo (1 / 2) (3 / 2)) := by
  refine sampleModel.strictMonoOn_growthFunction (by norm_num [sampleModel]) ordConnected_Ioo ?_
  intro x hx
  refine ⟨by linarith [hx.1], ?_, ?_⟩
  · show costC x < 1
    simp only [costC]
    nlinarith [hx.1, hx.2]
  · simp only [sampleModel]
    norm_num

-- As the spillover vanishes, the lower end of the support tends to `1`.
example : Tendsto (fun β => percentile sampleModel.α ((13 / 21) / β) 0) (𝓝[>] 0) (𝓝 1) :=
  tendsto_percentile_zero sampleModel (by norm_num) (by norm_num)

end DomainsTest.Economics.KnowledgeSpillovers
