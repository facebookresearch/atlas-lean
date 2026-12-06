/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Generalizations of amicable numbers

Statements from Stoyan Dimitrov, "Generalizations of
Amicable Numbers", *Journal of Integer Sequences* 28
(2025), Article 25.4.2
(<https://cs.uwaterloo.ca/journals/JIS/VOL28/Dimitrov/dimitrov16.html>).

Lemma 3 is not stated: the paper uses `σ^k(n)` as the
power `(σ n)^k` (its proof of Theorem 5 applies it to
`σ²(m)/m²` and `σ³(m)/m³`), and then the bound
`(ζ 2)^k ζ (2k-1) x` is false (`k = 3`, `x = 24`: the sum
is `≈ 116.9 > 110.8`). Theorems 4 and 5 use the paper's
`(α₁, …, α_k)`-multiamicable tuples
`σ(n₁) = ⋯ = σ(n_k) = α₁n₁ + ⋯ + α_kn_k`. See the source
audit table. Here `σ n` is `∑ d ∈ n.divisors, d`.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.Amicable
public import MathlibExt.NumberTheory.DivisorSumDensity
public import MathlibExt.NumberTheory.MultiamicableScaling

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.AmicableWanted

/-- **Theorem 5**: for positive integers `α, β`,
`M(x) = o(x)` as `x → ∞`.

Source: Stoyan Dimitrov, "Generalizations of Amicable
Numbers", Journal of Integer Sequences 28 (2025), Article
25.4.2, Theorem 5. -/
theorem_wanted multiamicablePairCount_isLittleO (α β : ℕ) (hα : 0 < α) (hβ : 0 < β) :
    (fun x : ℕ => (multiamicablePairCount α β x : ℝ)) =o[Filter.atTop]
      fun x : ℕ => (x : ℝ)

end MathlibExt.NumberTheory.AmicableWanted
