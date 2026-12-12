/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.PoissonMassRecurrence

/-! # Zero intensity concentrates the entire mass at zero -/

open ProbabilityTheory

example {f : ℕ → ℝ} {a : ℝ} (hf : HasSum f a) (ht : ∀ n : ℕ, f (n + 1) = 0) : f 0 = a := by
  have h := (eq_mul_poissonMeasure_real_singleton_iff 0 hf).2 (fun n => by simp [ht]) 0
  simpa [poissonMeasure_real_singleton] using h
