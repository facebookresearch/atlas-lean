/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SubtypeFreeCausalEffect

/-!
# Identification of the subtype-free average causal effect

The subtype-free average causal effect is identified under consistency/SUTVA, per-exposure weak
ignorability of each potential disease status given baseline covariates, positivity, and subtype
monotonicity for both mutually exclusive subtypes.
-/

@[expose] public section

namespace WantedExt.Biology.SubtypeFreeCausalEffectWanted

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.PropensityScoreWanted
open Domains.Biology.Epidemiology.SubtypeFreeCausalEffect

/-- **Identification of the subtype-free average causal effect under subtype monotonicity.**

`Y a ω : DiseaseStatus` is the potential disease status at exposure `a`: `diseaseFree` means no
disease, and `subtype k` means disease of subtype `k`. The two subtypes are therefore
mutually exclusive.
`A` is observed binary exposure, `X` is the baseline covariate, and `observedStatus A Y` enforces
consistency/SUTVA. The measurable function `e` is a version of `Pr(A = true | X = x)`.
Conditional independence of `Y a` and `A` given `X`, separately for each exposure `a`, is weak
ignorability; `0 < e x < 1` is positivity.

Assume S-monotonicity for both subtypes: exposure cannot prevent either subtype. Then the
subtype-free average causal effect for target subtype `k` equals

`(E_X[Pr(Y = k | A = 1, X)] - E_X[Pr(Y = k | A = 0, X)]) /
  (1 - E_X[Pr(Y = !k | A = 1, X)])`,

and equals the analogous IPTW expression obtained by replacing each standardized subtype risk with
`E[1{A = a} 1{Y = j} / Pr(A = a | X)]`.

For `k = true`, these are Proposition 1, equations (6) and (7), of A. Sasson, M. Wang, S. Ogino
and D. Nevo, "The subtype-free average causal effect for heterogeneous disease etiology",
Biometrics 81(1) (2025), ujaf016, https://doi.org/10.1093/biomtc/ujaf016. The formula for
`k = false` is the analogous result in Web Appendix A. The source does not prove the null-stratum
case; when that stratum has probability zero, the displayed numerators and denominators vanish
under S-monotonicity, and the equalities extend by Lean's zero-division convention. -/
public theorem_wanted subtypeFreeAverageCausalEffect_eq_standardized_and_iptw
    {Ω χ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace χ] [StandardBorelSpace χ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Bool) (X : Ω → χ) (Y : Bool → Ω → DiseaseStatus)
    (hA : Measurable A) (hX : Measurable X) (hY : ∀ a, Measurable (Y a))
    (e : χ → ℝ) (he : Measurable e)
    (hpropensity : e =ᵐ[μ.map X] treatmentProbability μ A X true)
    (hignorability : ∀ a, Y a ⟂ᵢ[X, hX; μ] A)
    (hoverlap : ∀ x, 0 < e x ∧ e x < 1)
    (hmono : ∀ k, SMonotone Y k) (k : Bool) :
    (subtypeFreeAverageCausalEffect μ Y k =
      (standardizedSubtypeRisk μ A X Y true k -
          standardizedSubtypeRisk μ A X Y false k) /
        (1 - standardizedSubtypeRisk μ A X Y true (!k))) ∧
    subtypeFreeAverageCausalEffect μ Y k =
      (iptwSubtypeRisk μ A X Y e true k - iptwSubtypeRisk μ A X Y e false k) /
        (1 - iptwSubtypeRisk μ A X Y e true (!k))

end WantedExt.Biology.SubtypeFreeCausalEffectWanted
