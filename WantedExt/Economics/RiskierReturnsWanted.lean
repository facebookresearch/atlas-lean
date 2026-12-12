/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.TailExponent
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

namespace WantedExt.Economics.RiskierReturnsWanted

open MeasureTheory

/-- **Riskier returns lower the tail exponent.** Let `a : ℝ → ℝ` be convex on `I`
(`ConvexOn ℝ I a`, so `I` is convex) with `0 < a x` for `x ∈ I`, and let `P` and `P'`
be probability laws on `ℝ` supported on `I` (`∀ᵐ x ∂P, x ∈ I`). Put `α = a(r)` and
`α' = a(r')`, with means `∫ x, a x ∂P`, `∫ x, a x ∂P'` and moment functions
`φ(s) = ∫ x, (a x) ^ s ∂P`, `φ'(s) = ∫ x, (a x) ^ s ∂P'` (integrals with `Real.rpow`).
Suppose both laws satisfy the tail-exponent hypotheses (mean below one, some mass
above one) with positive roots `μ` and `μ'` (`φ(μ) = 1`, `φ'(μ') = 1`, with the
relevant functions integrable), and suppose the `P'` law is riskier than `P` in the
convex order (`∫ x, g x ∂P ≤ ∫ x, g x ∂P'` for every `g` convex on `I` with both
integrals existing). If `1 ≤ μ` then `μ' ≤ μ`. Measurability of `I` and `a` is the
source's standard condition for the expectations to exist; the same mean is a
consequence of the convex order via linear functions; positivity of `α` and `α'`
follows from `a` positive on `I`. Finite support with `momentFn` is the special case
where `P` and `P'` are empirical measures.

Source: J. Benhabib, A. Bisin and S. Zhu, "The distribution of wealth and fiscal
policy in economies with finitely lived agents", Econometrica 79(1):123–157, 2011,
https://doi.org/10.3982/ECTA8416 (version read: the typeset journal article):
Section 4.1, Proposition 1, and its proof in Appendix B, for i.i.d. returns with
`α(r)` convex. The source states the comparison under second-order stochastic
dominance; this page states it for the convex order, a riskier return with the same
mean, which is the comparison the argument uses. -/
theorem_wanted riskierReturns_tailExponent_le
    (I : Set ℝ) (a : ℝ → ℝ)
    (ha_convex : ConvexOn ℝ I a)
    (ha_pos : ∀ x ∈ I, 0 < a x)
    (ha_meas : Measurable a)
    (hI_meas : MeasurableSet I)
    (P P' : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hP_support : ∀ᵐ x ∂P, x ∈ I)
    (hP'_support : ∀ᵐ x ∂P', x ∈ I)
    (ha_int : Integrable a P)
    (ha_int' : Integrable a P')
    (hexp : ∫ x, a x ∂P < 1)
    (hexp' : ∫ x, a x ∂P' < 1)
    (hgt : P {x | 1 < a x} > 0)
    (hgt' : P' {x | 1 < a x} > 0)
    (h_riskier : ∀ g : ℝ → ℝ, ConvexOn ℝ I g →
      Integrable g P → Integrable g P' →
      ∫ x, g x ∂P ≤ ∫ x, g x ∂P')
    (μ μ' : ℝ)
    (hμ0 : 0 < μ)
    (hμ_int : Integrable (fun x => Real.rpow (a x) μ) P)
    (hμ : ∫ x, Real.rpow (a x) μ ∂P = 1)
    (hμ'0 : 0 < μ')
    (hμ'_int : Integrable (fun x => Real.rpow (a x) μ') P')
    (hμ' : ∫ x, Real.rpow (a x) μ' ∂P' = 1)
    (hμ1 : 1 ≤ μ) :
    μ' ≤ μ

end WantedExt.Economics.RiskierReturnsWanted
