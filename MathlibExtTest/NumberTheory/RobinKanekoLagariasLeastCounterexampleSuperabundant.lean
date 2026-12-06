/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.RobinKanekoLagariasLeastCounterexampleSuperabundant

open Real MetaMathlibExt

-- Direct divisor enumeration at the endpoint and at the largest ratio in the small window.
example : ArithmeticFunction.sigma 1 60 = 168 := by decide +kernel
example : ArithmeticFunction.sigma 1 66 = 144 := by decide +kernel

-- The lower endpoint of the conclusion need not lie in the least-counterexample hypothesis.
example (n : ℕ) (hn : 60 < n)
    (hfail : ¬ (ArithmeticFunction.sigma 1 n : ℝ) < exp (harmonic n : ℝ) * log (harmonic n : ℝ))
    (hleast : ∀ k : ℕ, 60 < k → k < n →
      (ArithmeticFunction.sigma 1 k : ℝ) < exp (harmonic k : ℝ) * log (harmonic k : ℝ)) :
    (ArithmeticFunction.sigma 1 60 : ℝ) / 60 < (ArithmeticFunction.sigma 1 n : ℝ) / n :=
  least_kaneko_lagarias_counterexample_superabundant n hn hfail hleast 60 (by decide) hn
