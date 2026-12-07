/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Sums of ratios of consecutive divisors (Erdős Problem 673)

Erdős Problem 673: let `1 = d₁ < ⋯ < d_{τ(n)} = n` be the divisors of `n` and `G(n) = ∑_{1 ≤ i <
τ(n)} d_i / d_{i+1}`. Is it true that `G(n) → ∞` for almost all `n`? Can one prove an asymptotic
formula for `∑_{n ≤ X} G(n)`?
-/

module

public import MathlibExt.NumberTheory.DivisorRatioSum

@[expose] public section

namespace MathlibExt.NumberTheory.DivisorRatioSumErdosProblem673Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #673, https://www.erdosproblems.com/673 (status
PROVED). UnsolvedMath record UM-30006977 (`EP-673`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

"Almost all" means natural density `1` (`Set.HasDensity`, MathlibExt). `G(n) → ∞` for almost all `n`
is read as: for every `K` the set of `n` with `G(n) > K` has density `1`. Only the first question is
formalized; the second (an asymptotic formula) is not recorded as answered on the problem page.
Compared with the formal-conjectures statement `ErdosProblems/673.lean` (same first part;
formal-conjectures also states `∑ G(n) ∼ X log X`, which this module does not; no code imported).
-/

end MathlibExt.NumberTheory.DivisorRatioSumErdosProblem673Wanted
