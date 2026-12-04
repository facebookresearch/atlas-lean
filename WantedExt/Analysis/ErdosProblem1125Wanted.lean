/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 1125
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Analysis.ErdosProblem1125Wanted

/-! Source record `FC-ErdosProblem1125`, ported from FormalConjectures
`ErdosProblems/1125.lean` (`theorem erdos_1125`) and checked against
erdosproblems.com/1125. The `answer(True)` wrapper is dropped. Status:
resolved true (Laczkovich). -/

/-- A Jensen-like inequality for all positive steps forces monotonicity. -/
def conjecture : Prop :=
  ∀ (f : ℝ → ℝ),
    (∀ x : ℝ, ∀ h : ℝ, h > 0 → 2 * f x ≤ f (x + h) + f (x + 2 * h)) →
    Monotone f

/--
Resolved true: Maintained page states the exact problem and the affirmative resolution with the
1984 Colloq. Math. reference. Polarity check: a nonincreasing f satisfying the inequality must
be constant, so 'monotonic' here is equivalent to Lean's Monotone (nondecreasing); no endpoint
issue (h > 0 strict, all x real). This records external mathematics; no external Lean proof was
replayed or imported by this migration. Source: Erdős Problems #1125,
https://www.erdosproblems.com/1125; Erdős Problems #1125 discussion thread,
https://www.erdosproblems.com/forum/thread/1125. Moved from
`OpenConjectures/Analysis/ErdosProblem1125`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Analysis.ErdosProblem1125Wanted
