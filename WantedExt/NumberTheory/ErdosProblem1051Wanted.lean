/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1051.lean` (google-deepmind/formal-conjectures, commit
f3327090153c122768736095772cb698175ee31b):
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 1051
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.ErdosProblem1051MainIrrationalityHolds

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosProblem1051Wanted

/-! Source record `FC-ErdosProblem1051`, ported from FormalConjectures
`ErdosProblems/1051.lean` (`def GrowthCondition`, `noncomputable def
ErdosSeries`, `theorem erdos_1051`, `rapid_growth`) and checked against
erdosproblems.com/1051, which reports (as of 28 November 2026) “This was solved in the affirmative
by Aletheia” (T. Feng et al., arXiv:2601.22401, unrefereed) and that this “was extended by Barreto,
Kang, Kim, Kovač, and Zhang”, who “essentially give a complete answer” (Bull. London Math. Soc. 58
(2026), e70457). The two conjoined claims are split into the targets `mainIrrationality` and
`rapidGrowthCase`. -/

/-- The statement of Erdős's rapid-growth case: every strictly increasing integer sequence with
`a (n + 1) ≥ C * a n ^ 2` for some `C > 0` and all `n` has an irrational `ErdosSeries`. -/
def rapidGrowthCase : Prop :=
  ∀ (a : ℕ → ℤ), StrictMono a →
    (∃ C > 0, ∀ n, (a (n + 1) : ℝ) ≥ C * (a n : ℝ) ^ 2) →
    Irrational (ErdosSeries a)

/--
**Rapid growth case of Erdős Problem 1051, as a statement.** This is `rapidGrowthCase`: for every
strictly increasing sequence of integers $a$ such that $a(n+1) \ge C\,a(n)^2$ for some $C > 0$ and
every $n$, the sum $\sum_{n} \frac{1}{a(n)\,a(n+1)}$ (`ErdosSeries a`) is irrational.

As of 7 December 2026, Erdős Problems, Problem 1051 (erdosproblems.com/1051), reports (as of 28
November 2026) that “[i]n [Er88c] Erdős notes this is true if $a_n\to \infty$ 'rapidly'”, and K.
Barreto, J. Kang, S.-H. Kim, V. Kovač and S. Zhang, “Irrationality of rapidly converging series: a
problem of Erdős and Graham”, Bull. London Math. Soc. 58(8) (2026), e70457, state in their abstract
(text of arXiv:2601.21442v3): “we show that the double exponential growth condition
$\limsup_{n\to\infty}a_n^{1/\phi^n}=\infty$ for a strictly increasing sequence of positive
integers $\{a_n\}_{n=1}^\infty$ is sufficient for the series $\sum_{n=1}^\infty 1/(a_n a_{n+1})$ to
have an irrational sum; here $\phi$ denotes the golden ratio.” This Lean statement is not settled
by the sources quoted here.

Source: K. Barreto, J. Kang, S.-H. Kim, V. Kovač, S. Zhang, Irrationality of rapidly converging
series: a problem of Erdős and Graham, arXiv:2601.21442v3 (2026),
https://arxiv.org/abs/2601.21442v3, published as Bull. London Math. Soc. 58 (2026), e70457,
doi:10.1112/blms.70457; T. Feng et al., Semi-Autonomous Mathematics Discovery with Gemini: a case
study on the Erdős problems, arXiv:2601.22401 (2026), https://arxiv.org/abs/2601.22401; Erdős
Problems #1051, https://www.erdosproblems.com/1051.
-/
public theorem_wanted rapidGrowthCase_holds : rapidGrowthCase

end MathlibExt.NumberTheory.ErdosProblem1051Wanted
