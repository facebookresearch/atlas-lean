/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.KrugmanCorePeriphery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tests for Krugman's core–periphery model

For expenditure share `0 < μ < 1`, elasticity `σ > 1`, iceberg cost `T > 1` and migration speed
`γ > 0`, through the specification:

* the utility of one unit of each good is `1`;
* the skilled populations of the two regions add up to the skilled labour `μ`;
* at the even split of the skilled workers, wages `1`, incomes `1/2` and price indices `G` with
  `G ^ (1 - σ) = (1 + T ^ (1 - σ)) / 2` form an instantaneous equilibrium, so the even split is a
  share at which real wages are equal;
* at a corner share, `0` or `1`, every instantaneous equilibrium is a steady state, as migration
  vanishes there;
* there is no instantaneous equilibrium at the share `2`, which lies outside `[0, 1]`.

For the general data `modelData`, outside those parameter ranges:

* for any `μ` and `γ`, any `σ ≠ 1` and any `T > 0`, the even split is a share at which real wages
  are equal, by the same symmetric instantaneous equilibrium;
* with migration speed `γ = 0`, every instantaneous equilibrium is a steady state.
-/

open WantedExt.Economics.KrugmanCorePeripheryWanted Domains.Economics.KrugmanCorePeriphery

namespace DomainsTest.Economics.KrugmanCorePeriphery

variable (μ σ T γ : ℝ) (hμ : μ ∈ Set.Ioo 0 1) (hσ : 1 < σ) (hT : 1 < T) (hγ : 0 < γ)

-- The utility of one unit of each good is `1`.
example : (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).1.utility 1 1 = 1 := by
  rw [(krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).2.1 1 1 zero_le_one zero_le_one,
    Real.one_rpow, Real.one_rpow, mul_one]

-- The skilled populations of the two regions add up to the skilled labour `μ`.
example (lam : ℝ) (hlam : lam ∈ Set.Icc 0 1) :
    ((krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).1.skilledPopulation lam).1 +
      ((krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).1.skilledPopulation lam).2 = μ := by
  obtain ⟨-, -, hN, hSP, -⟩ := (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).2
  rw [hSP lam hlam, hN.2.2.1]
  ring

-- At the even split, wages `1`, incomes `1/2` and price indices `G` with
-- `G ^ (1 - σ) = (1 + T ^ (1 - σ)) / 2` form an instantaneous equilibrium with equal real wages.
example : (1 / 2 : ℝ) ∈ (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).1.equalWageShares := by
  obtain ⟨-, -, -, -, -, -, hinst, -, -, -, hset⟩ :=
    (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).2
  have ha0 : 0 < (1 + T ^ (1 - σ)) / 2 := by positivity
  have hs : (1 - σ) ≠ 0 := by linarith
  set a : ℝ := (1 + T ^ (1 - σ)) / 2 with ha
  set G : ℝ := a ^ (1 / (1 - σ)) with hG
  have hG0 : 0 < G := Real.rpow_pos_of_pos ha0 _
  have hG1 : G ^ (1 - σ) = a := by
    rw [hG, ← Real.rpow_mul ha0.le, one_div_mul_cancel hs, Real.rpow_one]
  have hG2 : G ^ (σ - 1) = a⁻¹ := by
    rw [hG, ← Real.rpow_mul ha0.le,
      show 1 / (1 - σ) * (σ - 1) = -1 by field_simp; ring, Real.rpow_neg_one]
  rw [hset]
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨1 / 2, 1 / 2, G, G, 1, 1⟩, ?_, rfl⟩
  rw [hinst]
  simp only [Real.one_rpow, mul_one, hG1, hG2]
  refine ⟨⟨by norm_num, by norm_num⟩, one_pos, one_pos, hG0, hG0, by ring, by ring,
    by rw [ha]; ring, by rw [ha]; ring, ?_, ?_⟩ <;> field_simp <;> ring

-- At a corner share, every instantaneous equilibrium is a steady state.
example (lam : ℝ) (hlam : lam = 0 ∨ lam = 1) (e : InstantaneousData)
    (he : (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).1.IsInstantaneous lam e) :
    (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).1.IsSteadyState lam e := by
  obtain ⟨-, -, -, -, -, -, -, -, hmig, hss, -⟩ :=
    (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).2
  rw [hss]
  refine ⟨he, ?_⟩
  rw [hmig lam e he]
  rcases hlam with rfl | rfl <;> ring

-- There is no instantaneous equilibrium at the share `2`.
example (e : InstantaneousData) :
    ¬ (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).1.IsInstantaneous 2 e := by
  obtain ⟨-, -, -, -, -, -, hinst, -⟩ := (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).2
  rw [hinst]
  rintro ⟨⟨-, h⟩, -⟩
  norm_num at h

-- For any `μ` and `γ`, any `σ ≠ 1` and any `T > 0`, the even split is a share at which real wages
-- are equal: wages `1`, incomes `1/2` and price indices `G` with
-- `G ^ (1 - σ) = (1 + T ^ (1 - σ)) / 2` form an instantaneous equilibrium of the general data.
example (σ T : ℝ) (hσ : σ ≠ 1) (hT : 0 < T) :
    (1 / 2 : ℝ) ∈ (modelData μ σ T γ).equalWageShares := by
  have ha0 : 0 < (1 + T ^ (1 - σ)) / 2 := by positivity
  have hs : (1 - σ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
  set a : ℝ := (1 + T ^ (1 - σ)) / 2 with ha
  set G : ℝ := a ^ (1 / (1 - σ)) with hG
  have hG0 : 0 < G := Real.rpow_pos_of_pos ha0 _
  have hG1 : G ^ (1 - σ) = a := by
    rw [hG, ← Real.rpow_mul ha0.le, one_div_mul_cancel hs, Real.rpow_one]
  have hG2 : G ^ (σ - 1) = a⁻¹ := by
    rw [hG, ← Real.rpow_mul ha0.le,
      show 1 / (1 - σ) * (σ - 1) = -1 by field_simp; ring, Real.rpow_neg_one]
  dsimp only [modelData]
  rw [Set.mem_ofPred_eq]
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨1 / 2, 1 / 2, G, G, 1, 1⟩, ?_, rfl⟩
  simp only [Real.one_rpow, mul_one, hG1, hG2]
  refine ⟨⟨by norm_num, by norm_num⟩, one_pos, one_pos, hG0, hG0, by ring, by ring,
    by rw [ha]; ring, by rw [ha]; ring, ?_, ?_⟩ <;> field_simp <;> ring

-- With migration speed `γ = 0`, every instantaneous equilibrium of the general data is a steady
-- state.
example (σ T lam : ℝ) (e : InstantaneousData) (he : (modelData μ σ T 0).IsInstantaneous lam e) :
    (modelData μ σ T 0).IsSteadyState lam e := by
  dsimp only [modelData] at he ⊢
  exact ⟨he, by ring⟩

end DomainsTest.Economics.KrugmanCorePeriphery
