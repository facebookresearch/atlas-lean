/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomPolynomial.ReciprocalKernel

open RandomPolynomial

example : equicorrelationMatrix (Fin 2) (1 / 2) 0 0 = 1 ∧
    equicorrelationMatrix (Fin 2) (1 / 2) 0 1 = 1 / 2 := by
  constructor <;> rfl

example (t : ℝ) : edelmanKostlanDensity (fun _ _ ↦ 3) t = 0 := by
  simp [edelmanKostlanDensity]
