/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Consecutive terms with small least common multiple (Erdős Problem 440)

Erdős Problem 440: let `A = {a₁ < a₂ < ⋯} ⊆ ℕ` be infinite and `A(x)` the number of `i` with
`lcm(aᵢ, aᵢ₊₁) ≤ x`. Is `A(x) ≪ x^{1/2}`? How large can `liminf A(x)/x^{1/2}` be?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
public import MathlibExt.NumberTheory.ConsecutiveLcmCountErdosProblem440LcmCountSqrtBoundHolds

@[expose] public section

namespace MathlibExt.NumberTheory.ConsecutiveLcmCountErdosProblem440Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #440, https://www.erdosproblems.com/440 (status
SOLVED). UnsolvedMath record UM-30006871 (`EP-440`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`A` is given by a strictly increasing sequence of positive integers and `x` runs over the naturals;
`A(x)` is finite. The answer to the second question, `1`, is stated without `liminf`: for every `A`
and `ε > 0`, `A(x) ≤ (1 + ε) x^{1/2}` infinitely often, and for some `A`, `A(x) ≥ (1 - ε) x^{1/2}`
eventually. Compared with the formal-conjectures statement `ErdosProblems/440.lean` (equivalent,
avoiding `liminf` on `ℝ`; no code imported).
-/

/-- Erdős Problem 440, second question: the largest possible value of `liminf A(x) / x^(1/2)` is
`1`: the liminf is at most `1` for every `A`, and equals `1` for some `A`. -/
def maxLiminfLcmCountRatioEqOne : Prop :=
  (∀ a : ℕ → ℕ, StrictMono a → (∀ i, 0 < a i) → ∀ ε : ℝ, 0 < ε →
      ∃ᶠ x : ℕ in Filter.atTop, (lcmCount a x : ℝ) ≤ (1 + ε) * Real.sqrt x) ∧
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, 0 < a i) ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ x : ℕ in Filter.atTop, (1 - ε) * Real.sqrt x ≤ lcmCount a x

/--
**The largest liminf of the consecutive least common multiple count.**
(i) for every strictly increasing sequence $a$ of positive integers and every $\varepsilon > 0$,
$A(x) \le (1 + \varepsilon)\sqrt{x}$ for infinitely many $x$, and (ii) some strictly increasing
sequence $a$ of positive integers has, for every $\varepsilon > 0$,
$A(x) \ge (1 - \varepsilon)\sqrt{x}$ for all sufficiently large $x$; here for a strictly increasing
sequence $a_0 < a_1 < \cdots$ of positive integers and $x \in \mathbb{N}$, $A(x)$ is the number of
indices $i$ with $\operatorname{lcm}(a_i, a_{i+1}) \le x$. So the largest possible value of
$\liminf_x A(x)/\sqrt{x}$ is $1$.

It asserts the proposition [Erdős Problem 440, second
question](max-liminf-lcm-count-ratio-eq-one.md).

Sources:
- T. F. Bloom, Erdős Problems, Problem #440, https://www.erdosproblems.com/440 (page read 11
  December 2026, in a stored copy of 28 November 2026; records: "Taking $A=\mathbb{N}$ shows that
  [...] is possible. Erdős and Szemerédi [ErSz80] proved that it is always $\leq 1$.").
- P. Erdős and E. Szemerédi, Remarks on a problem of the American Mathematical Monthly, Mat.
  Lapok (1980), 121–124.
-/
public theorem_wanted maxLiminfLcmCountRatioEqOne_holds : maxLiminfLcmCountRatioEqOne

end MathlibExt.NumberTheory.ConsecutiveLcmCountErdosProblem440Wanted
