/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.PrimeDistribution
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.NumberTheory.PrimeGapBoundsHypothesesDefs

/-!
# Polymath8b's concrete dyadic distribution assumptions

This is the retained arXiv:1407.4897v4 formulation. The separately published 2015
erratum correction text is unavailable, so its applicability is unresolved.
These predicates are source assumptions for private proof requests, not assumed
theorems. No equivalence to the distinct cumulative C66 predicate is asserted.
All non-fixed source quantities vary with the real parameter `x`; constants,
exponents and thresholds in eventual estimates are independent of `x`.
-/

@[expose] public section

namespace WantedExt.NumberTheory.Polymath8b

open Filter MathlibExt.NumberTheory.PrimeDistribution

end WantedExt.NumberTheory.Polymath8b
