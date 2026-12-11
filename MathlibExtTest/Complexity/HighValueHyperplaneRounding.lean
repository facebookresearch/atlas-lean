/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HighValueHyperplaneRounding
import Mathlib.Tactic.NormNum

open MathlibExt.Combinatorics.Optimization.GoemansWilliamson Finset
open scoped BigOperators

open Real
example {V : Type} [Fintype V] [LinearOrder V] {m : ℕ} (w : V → V → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (mass : ∑ e ∈ pairs V, w e.1 e.2 = 1)
    (v : V → EuclideanSpace ℝ (Fin m)) (hv : ∀ i, ‖v i‖ = 1)
    (opt : 1 ≤ vectorObjective w v) :=
  high_value_hyperplane_rounding w hw mass v hv π (by linarith [pi_pos]) le_rfl
    (by simp) (by simpa using opt)
