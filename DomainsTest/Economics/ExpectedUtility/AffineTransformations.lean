/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.ExpectedUtility.AffineTransformations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! # Tests of positive affine invariance and its cubic counterexample -/

open Convexity MathlibExt.Economics.ExpectedUtility

namespace MathlibExtTest.Economics.ExpectedUtility.AffineTransformations

private def u : Fin 3 → ℝ := ![0, 1, 2]

private noncomputable def coin : StdSimplex ℝ (Fin 3) :=
  mix (1 / 2) (by norm_num) (by norm_num) (StdSimplex.single 0) (StdSimplex.single 2)

-- Compute directly using the probability weights, not linearity of expected utility.
private theorem coin_eu (v : Fin 3 → ℝ) :
    expectedUtility v coin = (1 / 2) * v 0 + (1 / 2) * v 2 := by
  norm_num [expectedUtility, Fin.sum_univ_three, coin, mix_weights, StdSimplex.weights_single,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]

-- The fair lottery is strictly worse than the top prize both before and after `3u - 2`.
example :
    expectedUtility u coin = 1 ∧ expectedUtility u (StdSimplex.single 2) = 2 ∧
    expectedUtility (fun x => 3 * u x - 2) coin = 1 ∧
    expectedUtility (fun x => 3 * u x - 2) (StdSimplex.single 2) = 4 := by
  norm_num [coin_eu, expectedUtility_single, u]

-- Equal before cubing, unequal afterward. Check the expectations without the theorem under test.
example :
    expectedUtility u coin = 1 ∧ expectedUtility u (StdSimplex.single 1) = 1 ∧
    expectedUtility (fun x => u x ^ 3) coin = 4 ∧
    expectedUtility (fun x => u x ^ 3) (StdSimplex.single 1) = 1 := by
  norm_num [coin_eu, expectedUtility_single, u]

-- A client can rescale a represented lottery preference, including a negative translation.
example {R : StdSimplex ℝ (Fin 3) → StdSimplex ℝ (Fin 3) → Prop}
    (h : IsExpectedUtilityRepresentation R u) :
    IsExpectedUtilityRepresentation R (fun x => 3 * u x - 2) := by
  have ha : (0 : ℝ) < 3 := by norm_num
  simpa only [sub_eq_add_neg] using
    (expectedUtility_affine_invariance_and_cubic_counterexample.1 h ha (-2)).1

end MathlibExtTest.Economics.ExpectedUtility.AffineTransformations
