/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Causality.OneArmRiskBounds
public import MathlibExt.Probability.ProbabilityMassFunction.Marginal

/-!
# Supported risk sum and missing arm mass

This pairs the two observed-table quantities used by `one_arm_risk_bounds`. Both projections
reduce to the existing definitions, so bounds proved about those quantities apply directly.
-/

open scoped BigOperators

namespace WantedExt.Probability.SupportedRiskSum

open MathlibExt.Probability.Causality.OneArmRiskBounds

open Classical in
/-- **Supported strata contribute weighted risk; unsupported strata contribute population mass.**

Let $p_{xty}$ be the observed joint mass for stratum $x$ in a finite set, binary treatment $t$,
and binary response $y$. The indices $0$ and $1$ correspond to `false` and `true`.
The arm mass is $a_{xt}=p_{xt0}+p_{xt1}$ by `PMF.toReal_map_fst_apply`.
The population weight of stratum $x$ is $w_x=a_{x0}+a_{x1}$.

For each arm $t$, the first component sums $w_x p_{xt1}/a_{xt}$ over strata with $a_{xt}>0$.
The second sums $w_x$ over strata with $a_{xt}=0$: it is missing mass, not a risk estimate.
The first sum is not divided by the supported population mass. Neither component requires overlap
or a causal-identification assumption.

Source: S. Khan, M. Saveski and J. Ugander,
[*Off-policy Evaluation Beyond Overlap*](https://proceedings.mlr.press/v235/khan24b.html),
ICML 2024, §§3–4, equation (1) and the boundedness assumptions around equation (2), for the
support split, specialized here to a fixed arm, binary response and finite strata.

Source: P. Ding, *A First Course in Causal Inference*, Chapman & Hall/CRC Texts in Statistical
Science, CRC Press, 2024; [arXiv:2305.18793v1](https://arxiv.org/pdf/2305.18793v1), Chapter 10,
Theorem 10.1 and equation (10.7), for the population weights under overlap. -/
@[expose] public noncomputable def supportedRiskSumAndMissingArmMass {S : Type*} [Fintype S]
    (p : PMF ((S × Bool) × Bool)) :
    let a := fun (x : S) (t : Bool) => ((p.map Prod.fst) (x, t)).toReal
    let w := fun (x : S) => a x false + a x true
    {KM : Bool → ℝ × ℝ //
      ∀ t : Bool,
        (KM t).1 = ∑ x ∈ Finset.univ.filter (fun x => 0 < a x t),
          w x * ((p ((x, t), true)).toReal / a x t) ∧
        (KM t).2 = ∑ x ∈ Finset.univ.filter (fun x => a x t = 0), w x} :=
  ⟨fun t ↦ (supportedRiskSum p t, missingArmMass p t), fun _ ↦ ⟨rfl, rfl⟩⟩

end WantedExt.Probability.SupportedRiskSum
