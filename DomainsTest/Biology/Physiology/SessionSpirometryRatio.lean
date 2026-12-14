/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.SessionSpirometryRatio
import Mathlib.Tactic.NormNum

/-!
# Tests for the session FEV₁/FVC ratio

The page's example: two fully acceptable maneuvers with (FEV₁, FVC) of (2.80, 3.60) and
(2.75, 3.70) L give the session ratio `2.80 / 3.70`, from different maneuvers. With no acceptable
FEV₁ reading the usable ones are used, and with no FVC reading at all there is no value.
-/

namespace DomainsTest.Biology.Physiology.SessionSpirometryRatio

open MathlibExt.Biology.Physiology.Spirometry

example : sessionRatio {2.80, 2.75} ∅ {3.60, 3.70} ∅ = some (2.80 / 3.70) := by
  have hE : ({2.80, 2.75} : Finset ℝ).Nonempty := Finset.insert_nonempty _ _
  have hC : ({3.60, 3.70} : Finset ℝ).Nonempty := Finset.insert_nonempty _ _
  have hmE : ({2.80, 2.75} : Finset ℝ).max' hE = 2.80 := by
    rw [Finset.max'_insert _ _ (Finset.singleton_nonempty _), Finset.max'_singleton]
    norm_num
  have hmC : ({3.60, 3.70} : Finset ℝ).max' hC = 3.70 := by
    rw [Finset.max'_insert _ _ (Finset.singleton_nonempty _), Finset.max'_singleton]
    norm_num
  simp only [sessionRatio, hE, hC, ite_true, true_and, hmE, hmC]
  norm_num

example : sessionRatio ∅ {2.5} {3.0} ∅ = some (2.5 / 3.0) := by
  simp only [sessionRatio, Finset.not_nonempty_empty, ite_false, Finset.singleton_nonempty,
    ite_true, and_self, dite_eq_left, Finset.max'_singleton]
  norm_num

example : sessionRatio {2.80} ∅ ∅ ∅ = none := by
  simp [sessionRatio]

end DomainsTest.Biology.Physiology.SessionSpirometryRatio
