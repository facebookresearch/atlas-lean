/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Krugman's core–periphery model

Krugman's core–periphery model of new economic geography has two regions and two sectors. An
agricultural sector makes a homogeneous good from unskilled labour, which cannot move and is split
evenly between the regions; a manufacturing sector makes differentiated varieties under increasing
returns from skilled labour, which moves towards the region that pays the higher real wage.
Shipping a manufactured good to the other region costs a fixed fraction of it (an iceberg cost).
For a given share of the skilled workers in the first region, an instantaneous equilibrium solves
six equations for the regions' incomes, price indices and skilled wages, and a steady state is an
instantaneous equilibrium at which no one migrates. `krugmanCorePeripheryModel` gives these data,
in Robert-Nicoud's normalization, with their specification.

## Main definitions

* `krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ`: the model's data for the expenditure share
  `μ`, the elasticity of substitution `σ`, the iceberg cost `T` and the migration speed `γ`, with
  their specification.

## References

* [F. Robert-Nicoud, *The structure of simple 'New Economic Geography' models (or, On identical
  twins)* (§§2.1–2.5, (1), (2), (11), (12), (14) and (15))][robertnicoud2005structure]
-/

@[expose] public section

open MeasureTheory
open scoped Interval

namespace WantedExt.Economics.KrugmanCorePeripheryWanted

-- The variables of an instantaneous equilibrium: the two regions' incomes, price indices and
-- skilled wages. It has no docstring, and so no page of its own: the docstring of
-- `krugmanCorePeripheryModel` states it.
@[nolint docBlame]
structure InstantaneousData where
  income₁ : ℝ
  income₂ : ℝ
  priceIndex₁ : ℝ
  priceIndex₂ : ℝ
  wage₁ : ℝ
  wage₂ : ℝ

-- The fields of `InstantaneousData` have no docstrings either, for the same reason.
attribute [nolint docBlame] InstantaneousData.income₁ InstantaneousData.income₂
  InstantaneousData.priceIndex₁ InstantaneousData.priceIndex₂ InstantaneousData.wage₁
  InstantaneousData.wage₂

-- The data of the model: its functional forms, normalizations, populations, equilibrium
-- conditions, migration and steady states. The docstring of `krugmanCorePeripheryModel`
-- states them.
@[nolint docBlame]
structure ModelData where
  utility : ℝ → ℝ → ℝ
  compositeConsumption : ℝ → (ℝ → ℝ) → ℝ
  marginalLabor : ℝ
  fixedLabor : ℝ
  skilledLabor : ℝ
  unskilledLabor : ℝ
  varietyMass : ℝ
  skilledPopulation : ℝ → ℝ × ℝ
  unskilledPopulation : ℝ × ℝ
  agriculturalOutput : ℝ → ℝ
  agriculturalWage : ℝ × ℝ
  agriculturalPrice : ℝ × ℝ
  agriculturalTradeCost : ℝ
  manufacturingCost : ℝ → ℝ → ℝ
  IsInstantaneous : ℝ → InstantaneousData → Prop
  realWage : ℝ → ℝ → ℝ
  migration : ℝ → InstantaneousData → ℝ
  IsSteadyState : ℝ → InstantaneousData → Prop
  equalWageShares : Set ℝ

-- The fields of `ModelData` have no docstrings either, for the same reason.
attribute [nolint docBlame] ModelData.utility ModelData.compositeConsumption
  ModelData.marginalLabor ModelData.fixedLabor ModelData.skilledLabor ModelData.unskilledLabor
  ModelData.varietyMass ModelData.skilledPopulation ModelData.unskilledPopulation
  ModelData.agriculturalOutput ModelData.agriculturalWage ModelData.agriculturalPrice
  ModelData.agriculturalTradeCost ModelData.manufacturingCost ModelData.IsInstantaneous
  ModelData.realWage ModelData.migration ModelData.IsSteadyState ModelData.equalWageShares

/-- **Krugman's core–periphery model.** For `0 < μ < 1`, `1 < σ`, iceberg cost
`T > 1` and migration speed `γ > 0`, the definition specifies a two-region reduced-form
model. Agricultural output equals labor input `l` for `l ≥ 0`; agricultural wages
and prices are `(1, 1)` and the agricultural trade factor is `1`.
Manufacturing has cost `w * (F + r * x)`, where
`r = 1 - 1 / σ` and `F = μ / σ`. Skilled labor is `L = μ` and unskilled labor is
`L_U = 1 - μ`. Their ratio is `L_U / L = (1 - μ) / μ`; regional populations are
`(μ * lam, μ * (1 - lam))` and `(L_U / 2, L_U / 2)` for `lam ∈ [0, 1]`.
The normalized mass of varieties is `nʷ = 1`.

For nonnegative `C_A, C_M`, utility is `C_A ^ (1 - μ) * C_M ^ μ`.
For `n ≥ 0` and nonnegative consumption `c` on `[0, n]` whose powered profile
is interval-integrable with respect to Lebesgue measure, composite consumption is
`(∫ i in 0..n, c i ^ (1 - 1 / σ)) ^ (1 / (1 - 1 / σ))`.
Powered-profile integrability is a formal domain convention. For `n ≥ 0`,
Mathlib's interval integral uses `(0, n]`; Lebesgue-null endpoints do not change
integrability or the integral. All powers are real powers. These functions are
specified only on these domains; manufacturing cost is specified for `w > 0`, `x ≥ 0`.

An instantaneous equilibrium at a share `lam ∈ [0, 1]` consists of incomes `Y₁, Y₂`,
positive price indices `G₁, G₂` and positive skilled wages `w₁, w₂` satisfying
all six equations
`Y₁ = μ * lam * w₁ + (1 - μ) / 2`,
`Y₂ = μ * (1 - lam) * w₂ + (1 - μ) / 2`,
`G₁ ^ (1 - σ) = lam * w₁ ^ (1 - σ) + (1 - lam) * (T * w₂) ^ (1 - σ)`,
`G₂ ^ (1 - σ) = lam * (T * w₁) ^ (1 - σ) + (1 - lam) * w₂ ^ (1 - σ)`,
`w₁ ^ σ = Y₁ * G₁ ^ (σ - 1) + T ^ (1 - σ) * Y₂ * G₂ ^ (σ - 1)`,
`w₂ ^ σ = T ^ (1 - σ) * Y₁ * G₁ ^ (σ - 1) + Y₂ * G₂ ^ (σ - 1)`.
These equations define instantaneous equilibrium; the definition neither selects
a solution nor derives the equations from firms’ decisions.

Real wages are `v = w * G ^ (-μ)` for `w, G > 0`; migration at an instantaneous
equilibrium is `γ * lam * (1 - lam) * (v₁ - v₂)`. A steady state is exactly an
instantaneous equilibrium with zero migration. The set `𝓛₀` denotes exactly the
shares in `[0, 1]` at which there exists an instantaneous equilibrium with `v₁ = v₂`.

Intended source: F. Robert-Nicoud, "The structure of simple ‘New Economic Geography’ models
(or, On identical twins)", Journal of Economic Geography 5(2):201–234 (2005),
https://doi.org/10.1093/jnlecg/lbh037, published version, Sections 2.1–2.5,
equations (1), (2), (11), (12), (14) and (15). -/
noncomputable def krugmanCorePeripheryModel (μ σ T γ : ℝ)
    (hμ : μ ∈ Set.Ioo 0 1) (hσ : 1 < σ) (hT : 1 < T) (hγ : 0 < γ) :
    { data : ModelData //
      (∀ C_A C_M : ℝ, 0 ≤ C_A → 0 ≤ C_M →
        data.utility C_A C_M = C_A ^ (1 - μ) * C_M ^ μ) ∧
      (∀ (n : ℝ) (c : ℝ → ℝ), 0 ≤ n →
        (∀ i ∈ Set.Icc 0 n, 0 ≤ c i) →
        IntervalIntegrable (fun i => c i ^ (1 - 1 / σ)) volume 0 n →
        data.compositeConsumption n c =
          (∫ i in (0 : ℝ)..n, c i ^ (1 - 1 / σ)) ^ (1 / (1 - 1 / σ))) ∧
      (data.marginalLabor = 1 - 1 / σ ∧ data.fixedLabor = μ / σ ∧
        data.skilledLabor = μ ∧ data.unskilledLabor = 1 - μ ∧
        data.unskilledLabor / data.skilledLabor = (1 - μ) / μ ∧
        data.varietyMass = 1) ∧
      (∀ lam ∈ Set.Icc 0 1,
        data.skilledPopulation lam = (data.skilledLabor * lam,
          data.skilledLabor * (1 - lam))) ∧
      (data.unskilledPopulation = (data.unskilledLabor / 2, data.unskilledLabor / 2) ∧
        (∀ l : ℝ, 0 ≤ l → data.agriculturalOutput l = l) ∧
        data.agriculturalWage = (1, 1) ∧ data.agriculturalPrice = (1, 1) ∧
        data.agriculturalTradeCost = 1) ∧
      (∀ w x : ℝ, 0 < w → 0 ≤ x →
        data.manufacturingCost w x = w * (data.fixedLabor + data.marginalLabor * x)) ∧
      (∀ (lam : ℝ) (e : InstantaneousData), data.IsInstantaneous lam e ↔
        lam ∈ Set.Icc 0 1 ∧
        0 < e.wage₁ ∧ 0 < e.wage₂ ∧ 0 < e.priceIndex₁ ∧ 0 < e.priceIndex₂ ∧
        e.income₁ = μ * lam * e.wage₁ + (1 - μ) / 2 ∧
        e.income₂ = μ * (1 - lam) * e.wage₂ + (1 - μ) / 2 ∧
        e.priceIndex₁ ^ (1 - σ) =
          lam * e.wage₁ ^ (1 - σ) + (1 - lam) * (T * e.wage₂) ^ (1 - σ) ∧
        e.priceIndex₂ ^ (1 - σ) =
          lam * (T * e.wage₁) ^ (1 - σ) + (1 - lam) * e.wage₂ ^ (1 - σ) ∧
        e.wage₁ ^ σ = e.income₁ * e.priceIndex₁ ^ (σ - 1) +
          T ^ (1 - σ) * e.income₂ * e.priceIndex₂ ^ (σ - 1) ∧
        e.wage₂ ^ σ = T ^ (1 - σ) * e.income₁ * e.priceIndex₁ ^ (σ - 1) +
          e.income₂ * e.priceIndex₂ ^ (σ - 1)) ∧
      (∀ w G : ℝ, 0 < w → 0 < G → data.realWage w G = w * G ^ (-μ)) ∧
      (∀ (lam : ℝ) (e : InstantaneousData), data.IsInstantaneous lam e →
        data.migration lam e = γ * lam * (1 - lam) *
          (data.realWage e.wage₁ e.priceIndex₁ - data.realWage e.wage₂ e.priceIndex₂)) ∧
      (∀ (lam : ℝ) (e : InstantaneousData), data.IsSteadyState lam e ↔
        data.IsInstantaneous lam e ∧ data.migration lam e = 0) ∧
      (data.equalWageShares = {lam : ℝ | lam ∈ Set.Icc 0 1 ∧
        ∃ e : InstantaneousData, data.IsInstantaneous lam e ∧
          data.realWage e.wage₁ e.priceIndex₁ = data.realWage e.wage₂ e.priceIndex₂}) } :=
  let inst : ℝ → InstantaneousData → Prop := fun lam e =>
    lam ∈ Set.Icc 0 1 ∧
    0 < e.wage₁ ∧ 0 < e.wage₂ ∧ 0 < e.priceIndex₁ ∧ 0 < e.priceIndex₂ ∧
    e.income₁ = μ * lam * e.wage₁ + (1 - μ) / 2 ∧
    e.income₂ = μ * (1 - lam) * e.wage₂ + (1 - μ) / 2 ∧
    e.priceIndex₁ ^ (1 - σ) =
      lam * e.wage₁ ^ (1 - σ) + (1 - lam) * (T * e.wage₂) ^ (1 - σ) ∧
    e.priceIndex₂ ^ (1 - σ) =
      lam * (T * e.wage₁) ^ (1 - σ) + (1 - lam) * e.wage₂ ^ (1 - σ) ∧
    e.wage₁ ^ σ = e.income₁ * e.priceIndex₁ ^ (σ - 1) +
      T ^ (1 - σ) * e.income₂ * e.priceIndex₂ ^ (σ - 1) ∧
    e.wage₂ ^ σ = T ^ (1 - σ) * e.income₁ * e.priceIndex₁ ^ (σ - 1) +
      e.income₂ * e.priceIndex₂ ^ (σ - 1)
  let realWage : ℝ → ℝ → ℝ := fun w G => w * G ^ (-μ)
  let migration : ℝ → InstantaneousData → ℝ := fun lam e =>
    γ * lam * (1 - lam) * (realWage e.wage₁ e.priceIndex₁ - realWage e.wage₂ e.priceIndex₂)
  ⟨{ utility := fun C_A C_M => C_A ^ (1 - μ) * C_M ^ μ
     compositeConsumption := fun n c =>
       (∫ i in (0 : ℝ)..n, c i ^ (1 - 1 / σ)) ^ (1 / (1 - 1 / σ))
     marginalLabor := 1 - 1 / σ
     fixedLabor := μ / σ
     skilledLabor := μ
     unskilledLabor := 1 - μ
     varietyMass := 1
     skilledPopulation := fun lam => (μ * lam, μ * (1 - lam))
     unskilledPopulation := ((1 - μ) / 2, (1 - μ) / 2)
     agriculturalOutput := fun l => l
     agriculturalWage := (1, 1)
     agriculturalPrice := (1, 1)
     agriculturalTradeCost := 1
     manufacturingCost := fun w x => w * (μ / σ + (1 - 1 / σ) * x)
     IsInstantaneous := inst
     realWage := realWage
     migration := migration
     IsSteadyState := fun lam e => inst lam e ∧ migration lam e = 0
     equalWageShares := {lam : ℝ | lam ∈ Set.Icc 0 1 ∧
       ∃ e : InstantaneousData, inst lam e ∧
         realWage e.wage₁ e.priceIndex₁ = realWage e.wage₂ e.priceIndex₂} },
    by
      -- The statement keeps the parameter ranges, though the definition itself does not need
      -- them.
      have _ := hμ
      have _ := hσ
      have _ := hT
      have _ := hγ
      exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun _ _ => rfl, ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl⟩, fun _ _ _ _ => rfl,
        fun _ _ => Iff.rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => Iff.rfl, rfl⟩⟩

end WantedExt.Economics.KrugmanCorePeripheryWanted
