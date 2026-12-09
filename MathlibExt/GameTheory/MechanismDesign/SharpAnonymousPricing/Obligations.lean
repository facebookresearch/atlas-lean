/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Assembly

@[expose] public section

/-! # Named open obligations for Case I.1 at the capped lex-maximizer

These are statements, not assumptions of any proved theorem. Together with `maximizer_seller`
they would deliver `lemma11`'s hypotheses (or the `Σ = 1` hypothesis of Lemma 12,
`JQAux.inv_sqrt_three_lt_of_receipt_le_one`) at the maximizer.

* `ObligationBeta`: if the endpoint masses sum to less than `1`, anonymous revenue reaches `1`
  at some `β > 1` and stays strictly below `1` above it.
* `ObligationAtom`: at the maximizer no seller at `β` has zero intercept (an atom at `β`); the
  intended proof raises its intercept by the one-sided estimate with jump `β G(β) Q > 0`.
* `ObligationDerivative`: at the maximizer, if every seller at `β` has positive intercept, the
  right derivative of anonymous revenue at `β` exists on `Ici β` and is `0`; the intended proof is
  the explicit rational formula on `[β, ∞)`, `bullet2` for a kinked seller, and a chord lower bound
  below `β` contradicting feasibility otherwise. -/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
open MathlibExt.GameTheory.MechanismDesign.JQCompact (IsLexMax)

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

variable {n : ℕ}

/-- `ObligationBeta r a r₀` asserts that for every `x` with `IsLexMax r a r₀ x` and `∑ j,
famCurves r a r₀ x j 0 < 1`, there exists `β > 1` with `apCurve (famCurves r a r₀ x) β = 1` and
`apCurve (famCurves r a r₀ x) p < 1` for all `p > β`. -/
def ObligationBeta (r : Fin n → ℝ → ℝ) (a : Fin n → ℝ) (r₀ : ℝ) : Prop :=
  ∀ x, IsLexMax r a r₀ x → ∑ j, famCurves r a r₀ x j 0 < 1 →
    ∃ β > 1, apCurve (famCurves r a r₀ x) β = 1 ∧ ∀ p > β, apCurve (famCurves r a r₀ x) p < 1

/-- `ObligationAtom r a r₀` asserts that for every `x` with `JQCompact.IsLexMax r a r₀ x`, `∑ j,
famCurves r a r₀ x j 0 < 1`, and `β > 1` with `apCurve (famCurves r a r₀ x) β = 1` and `apCurve
(famCurves r a r₀ x) p < 1` for `p > β`, every buyer `k` with `0 < sellQuantile (hullChop (r k)
(a k) (x k).1 (x k).2) β` has `0 < hullChop (r k) (a k) (x k).1 (x k).2 0`. -/
def ObligationAtom (r : Fin n → ℝ → ℝ) (a : Fin n → ℝ) (r₀ : ℝ) : Prop :=
  ∀ x, IsLexMax r a r₀ x → ∑ j, famCurves r a r₀ x j 0 < 1 →
    ∀ β > 1, apCurve (famCurves r a r₀ x) β = 1 →
    (∀ p > β, apCurve (famCurves r a r₀ x) p < 1) → ∀ k : Fin n,
      0 < sellQuantile (hullChop (r k) (a k) (x k).1 (x k).2) β →
        0 < hullChop (r k) (a k) (x k).1 (x k).2 0

/-- `ObligationDerivative r a r₀` asserts that for every `x` with `JQCompact.IsLexMax r a r₀ x`,
`∑ j, famCurves r a r₀ x j 0 < 1`, and `β > 1` with `apCurve (famCurves r a r₀ x) β = 1`,
`apCurve (famCurves r a r₀ x) p < 1` for `p > β`, and positive intercepts for all active sellers
at `β`, `apCurve (famCurves r a r₀ x)` has right derivative `0` at `β`. -/
def ObligationDerivative (r : Fin n → ℝ → ℝ) (a : Fin n → ℝ) (r₀ : ℝ) : Prop :=
  ∀ x, IsLexMax r a r₀ x → ∑ j, famCurves r a r₀ x j 0 < 1 →
    ∀ β > 1, apCurve (famCurves r a r₀ x) β = 1 →
    (∀ p > β, apCurve (famCurves r a r₀ x) p < 1) →
    (∀ k : Fin n, 0 < sellQuantile (hullChop (r k) (a k) (x k).1 (x k).2) β →
      0 < hullChop (r k) (a k) (x k).1 (x k).2 0) →
    HasDerivWithinAt (apCurve (famCurves r a r₀ x)) 0 (Ici β) β

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
