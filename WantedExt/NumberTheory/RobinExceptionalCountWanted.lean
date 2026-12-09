/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.NumberTheory.RobinExceptionalCount
public import MathlibExt.NumberTheory.RobinExceptionalCountCardRobinExceptionalSetIsBigODivSqrtLog

/-!
# Counting failures of Robin's inequality (statements)

Statement-only targets from Florian Luca and Patrick Solé, *On Robin's Inequality*,
INTEGERS 25 (2025), Article A8: upper bounds for the number of `7! < n ≤ x` with
`σ(n) ≥ e^γ n log log n`. The bound `card_robinExceptionalSet_isBigO_div_sqrt_log` is proved in
`MathlibExt.NumberTheory.RobinExceptionalCountCardRobinExceptionalSetIsBigODivSqrtLog`.
Robin's criterion makes this set empty under the Riemann Hypothesis; these bounds are
unconditional. As of 7 December 2026, Mathlib's `RiemannHypothesis` has a Lean proof outside this
library (the theorem `riemannHypothesis` of Levent Alpöge's Lean library of 20 November 2026,
mirrored on branch `original` of https://github.com/leanprover-community/riemann-hypothesis at
commit 40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026), with Lean 4.33.1 and
Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474; its source archive `lean.tar.gz` has sha256
9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc, as A. Sutherland's verification
record (https://math.mit.edu/~drew/grh/, last updated 27 November 2026) gives it; its statement is
certified in the joint statement of the Lean FRO and the Mathlib Initiative of 21 November 2026,
`posts/riemann_hypothesis.md` of https://github.com/leanprover-community/blog at commit
d01066fd27759b7abae93e1b137090f3b5996a0f, where `comparator` and `con-leche --compare` both confirm
"that the theorem proved in Alpöge’s library is exactly Mathlib’s statement of the Riemann
Hypothesis"; these checks are reported by those sources and were not run here); that this set is
empty is not proved here. -/

open Filter

namespace MetaMathlibExt

@[expose] public section

/-- **Failures of Robin's inequality number $O(x^\varepsilon)$.** Let $N_R(x)$ be the number of
elements of the Robin exceptional set up to $x$. For every real $\varepsilon > 0$,
$N_R(x) = O(x^\varepsilon)$ as the real number $x$ tends to infinity.

Source: Florian Luca and Patrick Solé, *On Robin's Inequality*, INTEGERS 25 (2025), Article A8,
Theorem 3 (`integers-2025-A8-thm-3`). -/
public theorem_wanted card_robinExceptionalSet_isBigO_rpow (ε : ℝ) (hε : 0 < ε) :
    (fun x : ℝ => ((robinExceptionalSet x).card : ℝ)) =O[atTop] fun x : ℝ => x ^ ε

end

end MetaMathlibExt
