/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

namespace MathlibExt.GraphTheory.ExtremalSampledOrdersWanted

open Filter

/-- For a finite simple graph `H` without isolated vertices, suppose the natural orders `N j`
tend to infinity and eventually satisfy `N (j + 1) ≤ 2 * N j`. If `γ > 0` and eventually
`(N j)^γ ≤ ex(N j; H)`, then eventually `2^(-γ) * n^γ ≤ ex(n; H)` for natural `n`.
Powers and inequalities use real casts of orders and edge counts. No monotonicity of `N` is
assumed; copies forbidden by `SimpleGraph.extremalNumber` need not be induced.

Sources: OpenAI, `CompactnessAndDegeneracy.lean`, order growth and bracketing,
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L18324-L18440;
padding transfer,
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L18478-L18540. -/
public theorem_wanted extremalLowerBoundsBetweenSampledOrders {V : Type*} [Finite V]
    (H : SimpleGraph V) (hH : ∀ v, ∃ w, H.Adj v w) (N : ℕ → ℕ)
    (hN : Tendsto N atTop atTop) {γ : ℝ} (hγ : 0 < γ)
    (hratio : ∀ᶠ j in atTop, N (j + 1) ≤ 2 * N j)
    (hsample : ∀ᶠ j in atTop, (N j : ℝ) ^ γ ≤ (SimpleGraph.extremalNumber (N j) H : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-γ) * (n : ℝ) ^ γ ≤ (SimpleGraph.extremalNumber n H : ℝ)

end MathlibExt.GraphTheory.ExtremalSampledOrdersWanted
