/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.HockeyStickDivergence
public import MathlibExt.Probability.TotalVariationDistance

@[expose] public section

namespace InformationTheory

open MathlibExt.InformationTheory.HockeyStickDivergence
open MathlibExt.Probability.TotalVariationDistance
open scoped ENNReal NNReal

/-- **Hockey-stick divergence.** For probability mass functions `p` and `q` on a countable
alphabet and a finite nonnegative factor `c`, the divergence is the sum of
`max (p(x) - c * q(x)) 0`, lies in `[0, 1]`, is antitone in the factor, and vanishes
exactly when `p(x) ≤ c * q(x)` at every atom. At factor one it equals the supremum total
variation distance of the induced probability measures.

The measurable-singleton hypothesis expresses the discrete measurable structure:
on a countable alphabet every subset is then measurable. Atom masses are finite
`ℝ≥0∞` values; the sum formula uses their real values. The existing `hockeyStick`
definition is reused, and factors below one and zero masses are included.

Sources: C. Dwork and A. Roth, *The Algorithmic Foundations of Differential Privacy*,
Foundations and Trends in Theoretical Computer Science 9 (2014); P. Kairouz, S. Oh and
P. Viswanath, *The Composition Theorem for Differential Privacy*, IEEE Transactions on
Information Theory 63(6) (2017). -/
private theorem_wanted hockeyStickDivergence {X : Type*} [Countable X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (p q : PMF X) (c : ℝ≥0) :
    hockeyStick p q c = (∑' x, max ((p x).toReal - (c : ℝ) * (q x).toReal) 0) ∧
      hockeyStick p q c ∈ Set.Icc 0 1 ∧
      Antitone (hockeyStick p q) ∧
      (hockeyStick p q c = 0 ↔ ∀ x, p x ≤ (c : ℝ≥0∞) * q x) ∧
      hockeyStick p q 1 = totalVariationDist p.toMeasure q.toMeasure

end InformationTheory
