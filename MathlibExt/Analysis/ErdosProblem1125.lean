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

/-- A Jensen-like inequality for all positive steps forces monotonicity. -/
def conjecture : Prop :=
  ∀ (f : ℝ → ℝ),
    (∀ x : ℝ, ∀ h : ℝ, h > 0 → 2 * f x ≤ f (x + h) + f (x + 2 * h)) →
    Monotone f

/-- Resolved (Laczkovich): a real function `f` with `2 f(x) ≤ f(x + h) + f(x + 2h)` for every real
`x` and every `h > 0` is monotone (nondecreasing). -/
public theorem conjecture_holds : conjecture :=
  fun _ hf => ErdosProblem1125.erdos_1125 hf

end MathlibExt.Analysis.ErdosProblem1125Wanted
