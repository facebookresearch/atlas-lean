/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/RamseyFive.lean` (openai/math,
https://github.com/openai/math), revision `3344da59991ed94f9ba711217b29c1d760badfa6`.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Combinatorics.SimpleGraph.Ramsey

/-!
# Sharp logarithmic bounds for the Ramsey number R(5,t)

This module records the two bounds for the existing classical Ramsey number. It does not
record the separate logarithmic-limit consequence.

## References

* OpenAI, *The sharp logarithmic exponent of r(5,t)*, September 24, 2026 preprint,
  Theorem 1.1, p. 2 (the two inequalities, not the limiting consequence).
  https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Sharp-Logarithmic-Exponent-of-r-5-t-September-24-2026/paper.pdf
* OpenAI Math, `OAI.SharpRamseyFive.SharpBounds`:
  https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/RamseyFive.lean#L14-L17
-/

namespace SimpleGraph

/-- There is a constant `C > 0` such that, for every `ε > 0`, all sufficiently large natural `t`
(the threshold may depend on `ε`) satisfy
`t^4 / (log t)^(3+ε) ≤ R(5,t) ≤ C * t^4 / (log t)^3`, with natural logarithms, where `R(5,t)`
is `graphRamsey 5 t`. -/
theorem_wanted graphRamsey_five_sharp_logarithmic_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      (t : ℝ) ^ 4 / (Real.log (t : ℝ)) ^ (3 + ε) ≤ (graphRamsey 5 t : ℝ) ∧
        (graphRamsey 5 t : ℝ) ≤ C * (t : ℝ) ^ 4 / (Real.log (t : ℝ)) ^ 3

end SimpleGraph
