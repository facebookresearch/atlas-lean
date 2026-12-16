/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Order.Interval.Set.Basic

/-!
# The two-location planning problem of simultaneous search

In Kircher's model of simultaneous search, each worker sends one or two job applications and a
firm hires among its applicants who have no better offer. For a given measure `v` of firms and
given fractions `g₁` and `g₂` of workers who send one and two applications, with `g₂ > 0`,
Kircher shows that a planner needs only two locations: single applications and the lower of two
applications go to location 1, the higher one to location 2. When a fraction `r` of the firms is
at location 2, the effective queue lengths at the two locations and the planner's output, the
number of matches, are then explicit functions of `r`.
`Domains.Economics.Labor.TwoLocationPlanning.planningData` gives these functions for any real
parameters, and `twoLocationPlanning` gives them with their specification for the parameters of
the source.

## Main definitions

* `hireProb`, `offerProbHigh` and `marginalMatch`: a firm's hiring probability, the offer
  probability of an effective application at the high location, and the net matches of one more
  firm, as functions of the effective queue length.
* `Domains.Economics.Labor.TwoLocationPlanning.planningData v g₁ g₂`: the queue lengths and the
  output as functions of `r`, for any real `v`, `g₁` and `g₂`.
* `twoLocationPlanning v g₁ g₂ hv hg₁ hg₂ hpop`: the same data with their specification, for
  `v > 0`, `g₁ ≥ 0`, `g₂ > 0` and `g₁ + g₂ ≤ 1`.

## References

* [P. Kircher, *Efficiency of simultaneous search* (§III, (2)–(4) and (7),
  pp. 870–873)][kircher2009efficiency]
-/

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

end MathlibExt.Economics.TwoLocationPlanningWanted

namespace Domains.Economics.Labor.TwoLocationPlanning

open MathlibExt.Economics.TwoLocationPlanningWanted

/-- **Data of the two-location planning problem.** Let $v$, $g_1$ and $g_2$ be real numbers: the
measure of firms and the fractions of workers who send one and two applications. When a fraction
$r$ of the firms is at location $2$ and the rest at location $1$, the effective queue length at
location $2$ is $\mu_2(r) = g_2/(v r)$. Put $p_2(r) = (1 - e^{-\mu_2(r)})/\mu_2(r)$; for $v > 0$,
$g_2 > 0$ and $0 < r < 1$, this is the probability that an effective application at location $2$
yields a match. The effective queue length at location $1$ is
$\mu_1(r) = (g_1 + g_2 - g_2\, p_2(r))/(v(1 - r))$, and the planner's output is
$M(r) = (1 - r)\, v\, (1 - e^{-\mu_1(r)}) + r\, v\, (1 - e^{-\mu_2(r)})$. A quotient with
denominator $0$ is read as $0$.

Source: [P. Kircher, *Efficiency of simultaneous search* (§III.B, (7) and the formulas after it,
p. 873; (2)–(4), pp. 870–871)][kircher2009efficiency], stated there for $v > 0$, a search
intensity $(g_0, g_1, g_2)$ in the unit simplex with $g_2 > 0$ and $0 \le r \le 1$, where
$p_2 = 1$ when $\mu_2 = 0$; here the parameters are any real numbers, and $p_2 = 0$ when
$\mu_2 = 0$. -/
noncomputable def planningData (v g₁ g₂ : ℝ) : TwoLocationPlanningData where
  queueHigh r := g₂ / (v * r)
  queueLow r := (g₁ + g₂ - g₂ * offerProbHigh (g₂ / (v * r))) / (v * (1 - r))
  planOutput r :=
    (1 - r) * v * (1 - Real.exp (-((g₁ + g₂ - g₂ * offerProbHigh (g₂ / (v * r))) /
      (v * (1 - r))))) + r * v * (1 - Real.exp (-(g₂ / (v * r))))

end Domains.Economics.Labor.TwoLocationPlanning

namespace MathlibExt.Economics.TwoLocationPlanningWanted

-- `hv`, `hg₁`, `hg₂` and `hpop` belong to the statement; `planningData` needs none of them.
set_option linter.unusedVariables false in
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
@[nolint unusedArguments]
noncomputable def twoLocationPlanning (v g₁ g₂ : ℝ) (hv : 0 < v) (hg₁ : 0 ≤ g₁) (hg₂ : 0 < g₂)
    (hpop : g₁ + g₂ ≤ 1) :
    { data : TwoLocationPlanningData //
      (∀ r ∈ Set.Ioo 0 1, data.queueHigh r = g₂ / (v * r)) ∧
      (∀ r ∈ Set.Ioo 0 1,
        data.queueLow r =
          (g₁ + g₂ - g₂ * offerProbHigh (data.queueHigh r)) / (v * (1 - r))) ∧
      (∀ r ∈ Set.Ioo 0 1,
        data.planOutput r =
          (1 - r) * v * (1 - Real.exp (-data.queueLow r)) +
            r * v * (1 - Real.exp (-data.queueHigh r))) } :=
  ⟨Domains.Economics.Labor.TwoLocationPlanning.planningData v g₁ g₂,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end MathlibExt.Economics.TwoLocationPlanningWanted
