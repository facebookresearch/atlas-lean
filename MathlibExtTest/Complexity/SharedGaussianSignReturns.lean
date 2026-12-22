/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SharedGaussianSignReturns
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open ProbabilityTheory MeasureTheory

example (w : Bool → ℝ) (pos : ∀ j, 0 < w j) (budget : (∑ j, w j) < 1) :
    let G := fun S : Finset Bool => (multivariateGaussian 0 (Matrix.of
      (fun i j : Fin 2 => if i = j then 1 else ∑ a ∈ S, w a))).real {x | 0 < x 0 ∧ 0 < x 1}
    G {true} - G ∅ < G (insert true {false}) - G {false} := by
  have h := (shared_gaussian_sign_returns w (fun i => (pos i).le) budget).1
    ∅ {false} (empty_subset _) true (by simp)
  simpa using h.2.mpr ⟨pos true, by simpa using pos false⟩
