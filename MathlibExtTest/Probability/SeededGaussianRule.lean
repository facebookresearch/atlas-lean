/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.SeededGaussianRule

namespace MathlibExt.Probability.SeededGaussianRule

open FiniteKernelLearner

-- A stop before the first row survives a contrary transition at the next row.
example {Ξ : Type*} {d M : ℕ} (K : SeededGaussianRule Ξ d M 1) (ξ : Ξ)
    (obs : Fin 1 → Observation d) (q : State M) (h : K.initial ξ = (true, q)) :
    (K.toKernel ξ).run obs 1 = PMF.pure (.inr (0, q)) := by
  rw [run_toKernel]
  simp [run, h, destination_stop]

-- With zero rows, a continue action is tagged at the horizon rather than lost.
example {Ξ : Type*} {d M : ℕ} (K : SeededGaussianRule Ξ d M 0) (ξ : Ξ)
    (s : UnitSphere d) (rows : Rows d 0) (q : State M) (h : K.initial ξ = (false, q)) :
    K.estimate ξ s rows = K.output ξ (Fin.last 0, q) := by
  simp [estimate, run, h]

end MathlibExt.Probability.SeededGaussianRule
