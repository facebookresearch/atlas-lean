/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SharedThresholdRounding
import Mathlib.Tactic

open MathlibExt.Complexity Finset MeasureTheory
open scoped symmDiff

-- Weights `(2,1)`, scores `a = (1,-1)` and `b = (-2,0)`.
private lemma weights_nonneg : ∀ i, 0 ≤ ![(2:ℝ),1] i := by intro i; fin_cases i <;> norm_num

local notation "instance_spec" =>
  shared_threshold_rounding ![(2:ℝ),1] ![1,-1] ![-2,0] weights_nonneg

/-- The shared threshold has weighted disagreement `5/2`. -/
example :
    (∫ t in Set.Ioc (0:ℝ) 1, ∑ i : Fin 2, ![(2:ℝ),1] i *
      (Set.Ioc 0 ((1 + max (-1) (min 1 (![(1:ℝ),-1] i)))/2) ∆
        Set.Ioc 0 ((1 + max (-1) (min 1 (![(-2:ℝ),0] i)))/2)).indicator (fun _ => (1:ℝ)) t) =
      5/2 :=
  instance_spec.2.1.trans (by norm_num [Fin.sum_univ_two])

/-- The raw-error bound for these scores is `7/2`, and the cost `5/2` is below it. -/
example :
    (∑ i : Fin 2, ![(2:ℝ),1] i *
      |max (-1) (min 1 (![(1:ℝ),-1] i)) - max (-1) (min 1 (![(-2:ℝ),0] i))|)/2 ≤ 7/2 :=
  (instance_spec.2.2.2 (by intro i; fin_cases i <;> norm_num)).trans
    (by norm_num [Fin.sum_univ_two])

/-- The threshold marginals at ranks `0`, `1/2` and `1` (scores `-1`, `0` and `1`). -/
example :
    (volume.restrict (Set.Ioc (0:ℝ) 1)).real (Set.Ioc 0 ((1 + max (-1) (min 1 (-1:ℝ)))/2)) = 0 ∧
      (volume.restrict (Set.Ioc (0:ℝ) 1)).real (Set.Ioc 0 ((1 + max (-1) (min 1 (0:ℝ)))/2)) =
        1/2 ∧
      (volume.restrict (Set.Ioc (0:ℝ) 1)).real (Set.Ioc 0 ((1 + max (-1) (min 1 (1:ℝ)))/2)) =
        1 :=
  ⟨(instance_spec.1.2 (-1)).trans (by norm_num), (instance_spec.1.2 0).trans (by norm_num),
    (instance_spec.1.2 1).trans (by norm_num)⟩
