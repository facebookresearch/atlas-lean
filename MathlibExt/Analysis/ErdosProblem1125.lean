/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1125.lean` (Formal Conjectures), for the conjecture statement.
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/
module

public import MathlibExt.Analysis.ErdosProblem1125.Main

/-!
# Erdős Problem 1125

A function `f : ℝ → ℝ` with `2 f(x) ≤ f(x + h) + f(x + 2h)` for all `x` and `h > 0` is monotone
(Laczkovich). `conjecture_holds` is `ErdosProblem1125.erdos_1125`.
-/

@[expose] public section

namespace MathlibExt.Analysis.ErdosProblem1125Wanted

/-- A Jensen-like inequality for all positive steps forces monotonicity.

Erdős Problem 1125 (listed as "proved (Lean)" in teorth/erdosproblems, data/problems.yaml at
commit bfc2381fd7300aad307d8899f26c81c616edbec8, as read on 8 December 2026). -/
def conjecture : Prop :=
  ∀ (f : ℝ → ℝ),
    (∀ x : ℝ, ∀ h : ℝ, h > 0 → 2 * f x ≤ f (x + h) + f (x + 2 * h)) →
    Monotone f

/-- **Erdős Problem 1125, as a statement.** A real function `f` with
`2 f(x) ≤ f(x + h) + f(x + 2h)` for every real `x` and every `h > 0` is monotone (nondecreasing).

Erdős Problem 1125 (listed as "proved (Lean)" in teorth/erdosproblems, data/problems.yaml at
commit bfc2381fd7300aad307d8899f26c81c616edbec8, as read on 8 December 2026). erdosproblems.com/1125
(page last edited 30 December 2025, read via a cached copy of 29 November 2026) states: "This was
solved by Laczkovich [La84]." -/
public theorem conjecture_holds : conjecture :=
  fun _ hf => ErdosProblem1125.erdos_1125 hf

end MathlibExt.Analysis.ErdosProblem1125Wanted
