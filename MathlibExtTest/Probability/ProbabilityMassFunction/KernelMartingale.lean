/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ProbabilityMassFunction.KernelMartingale

open MathlibExt.Probability.KernelMartingale

-- The mean under a point mass is the value there.
example (g : Bool → ℝ) : expect (PMF.pure true) g = g true := expect_pure true g

-- Chebyshev's inequality for a function vanishing at the point mass.
example {a : ℝ} (ha : 0 < a) :
    ((PMF.pure true).toOuterMeasure {s : Bool | a ≤ |(0 : Bool → ℝ) s|}).toReal ≤
      expect (PMF.pure true) (fun s => (0 : Bool → ℝ) s ^ 2) / a ^ 2 :=
  toOuterMeasure_le_expect_sq _ _ ha

-- Under the kernel that never moves, every function keeps its mean, with zero variance, so the
-- deviation bound holds with `c = Ψ = 0`.
example (M : Bool → ℝ) (k : ℕ) :
    expect (MathlibExt.Probability.AbsorptionLaw.iterLaw (fun s : Bool => PMF.pure s) k true)
        (fun s => (M s - M true) ^ 2) +
      expect (MathlibExt.Probability.AbsorptionLaw.iterLaw (fun s : Bool => PMF.pure s) k true)
        (fun _ => (0 : ℝ)) ≤ 0 :=
  expect_sq_sub_add_le (fun s : Bool => PMF.pure s) (fun _ => True) (fun _ _ _ _ => trivial) M
    (fun _ => 0) (fun _ => 0) (fun s _ => expect_pure s M)
    (fun s _ => by rw [expect_pure]; simp) (fun s _ => by rw [expect_pure]; simp) true trivial k
