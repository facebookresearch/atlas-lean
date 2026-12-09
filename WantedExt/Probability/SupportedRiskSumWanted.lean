/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.ProbabilityMassFunction.Marginal

/-!
# Supported risk sum and missing arm mass
-/

open scoped BigOperators

namespace WantedExt.Probability.SupportedRiskSum

open Classical in
/-- A finite observed joint law determines the supported risk sum and missing arm mass
for each treatment arm. The law is on `(S × Bool) × Bool`, with strata first, treatment
second, and response third; `false` denotes zero and `true` denotes one.

The first marginal gives `a x t = pₓₜ₀ + pₓₜ₁` by `PMF.toReal_map_fst_apply`.
The weight `w x = a x false + a x true` is the population stratum mass. The first
component sums `w x * (pₓₜ₁ / a x t)` over strata with positive arm mass. The second
component sums `w x` over strata with zero arm mass and is missing population mass,
not a risk estimate. The supported risk sum is not divided by one minus the missing
arm mass. No overlap or causal-identification assumption is required.

Sources: S. Khan, M. Saveski and J. Ugander,
[*Off-policy Evaluation Beyond Overlap*](https://proceedings.mlr.press/v235/khan24b.html),
ICML 2024, §§3–4, equation (1) and the boundedness assumptions surrounding equation (2),
specialized to a fixed treatment arm, binary response and finite strata;
P. Ding, [*A First Course in Causal Inference*](https://arxiv.org/pdf/2305.18793v1),
Chapter 10, Theorem 10.1 and the following discrete-covariate formulas for population
weights under overlap. -/
public def_wanted supportedRiskSumAndMissingArmMass {S : Type*} [Fintype S]
    (p : PMF ((S × Bool) × Bool)) :
    let a := fun (x : S) (t : Bool) => ((p.map Prod.fst) (x, t)).toReal
    let w := fun (x : S) => a x false + a x true
    {KM : Bool → ℝ × ℝ //
      ∀ t : Bool,
        (KM t).1 = ∑ x ∈ Finset.univ.filter (fun x => 0 < a x t),
          w x * ((p ((x, t), true)).toReal / a x t) ∧
        (KM t).2 = ∑ x ∈ Finset.univ.filter (fun x => a x t = 0), w x}

end WantedExt.Probability.SupportedRiskSum
