/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section

namespace MathlibExt.Economics.TwoLocationPlanningWanted

/-- `hireProb μ = 1 - Real.exp (-μ)`. For `μ ≥ 0` this is the probability that a firm at
a location with `μ` effective applications per firm hires, in Kircher (2009), equation
(3). The formula is defined on all reals. -/
noncomputable def hireProb (μ : ℝ) : ℝ :=
  1 - Real.exp (-μ)

/-- `offerProbHigh μ₂ = (1 - Real.exp (-μ₂)) / μ₂`, using totalised real division. For
`μ₂ > 0` this is the high-application offer probability in Kircher (2009), equation (4).
At zero this function returns 0; the paper defines the probability there to be 1. -/
noncomputable def offerProbHigh (μ₂ : ℝ) : ℝ :=
  (1 - Real.exp (-μ₂)) / μ₂

/-- `marginalMatch μ = 1 - Real.exp (-μ) - μ * Real.exp (-μ)`. For `μ ≥ 0` this is the
probability that an additional firm at a location with queue length `μ` creates a match
net of the one it takes from other firms there, in Kircher (2009), just after equation
(8), p. 874. The formula is defined on all reals. -/
noncomputable def marginalMatch (μ : ℝ) : ℝ :=
  1 - Real.exp (-μ) - μ * Real.exp (-μ)

/-- The `r`-dependent quantities of the two-location planning problem: the effective queue
lengths and the planner's output, each as a function of the fraction `r` of firms at
location 2. -/
structure TwoLocationPlanningData where
  /-- `μ₂(r)`: the effective queue length (high applications per firm) at location 2. -/
  queueHigh : ℝ → ℝ
  /-- `μ₁(r)`: the effective queue length at location 1. -/
  queueLow : ℝ → ℝ
  /-- The planner's output as a function of `r`: total hires when a fraction `r` of
  firms sits at location 2. -/
  planOutput : ℝ → ℝ

/-- **The two-location planning problem with two applications.** Fix real numbers `v > 0`,
`g₁ ≥ 0` and `g₂ > 0` with `g₁ + g₂ ≤ 1`. The two-location planning data
(`TwoLocationPlanningData`) consist of three functions `queueHigh, queueLow, planOutput :
ℝ → ℝ`. For every fraction `0 < r < 1` of firms at location 2, the high queue is
`queueHigh r = g₂ / (v * r)`. Put `p₂ = (1 - Real.exp (-queueHigh r)) / queueHigh r`
(`offerProbHigh`). The low queue is `queueLow r = (g₁ + g₂ - g₂ * p₂) / (v * (1 - r))`,
and output is
`planOutput r = (1 - r) * v * (1 - Real.exp (-queueLow r)) +
r * v * (1 - Real.exp (-queueHigh r))`.
The definition imposes no conditions at other values of `r`.

Source: P. Kircher, "Efficiency of simultaneous search", _Journal of Political Economy_
117(5):861–913, 2009, `https://doi.org/10.1086/644791` (version read: the typeset journal
article): equations (2)–(5) and the objective in (7), restricted here to interior splits. -/
def_wanted twoLocationPlanning (v g₁ g₂ : ℝ) (hv : 0 < v) (hg₁ : 0 ≤ g₁) (hg₂ : 0 < g₂)
    (hpop : g₁ + g₂ ≤ 1) :
    { data : TwoLocationPlanningData //
      (∀ r ∈ Set.Ioo 0 1, data.queueHigh r = g₂ / (v * r)) ∧
      (∀ r ∈ Set.Ioo 0 1,
        data.queueLow r =
          (g₁ + g₂ - g₂ * offerProbHigh (data.queueHigh r)) / (v * (1 - r))) ∧
      (∀ r ∈ Set.Ioo 0 1,
        data.planOutput r =
          (1 - r) * v * (1 - Real.exp (-data.queueLow r)) +
            r * v * (1 - Real.exp (-data.queueHigh r))) }

end MathlibExt.Economics.TwoLocationPlanningWanted
