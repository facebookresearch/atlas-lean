/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleMindedBlocker
import Mathlib.Tactic.NormNum

/-! # Boundary tests for abstract blocker thresholds -/

namespace MathlibExtTest.GameTheory.MechanismDesign.SingleMindedBlocker

open MathlibExt.GameTheory.MechanismDesign.SingleMindedBlocker

/-- Against score `1` at size `1`, a bidder with earlier priority wins at the critical bid. -/
example :
    (1 / 2 : ℝ) ∉ thresholdSet (fun _ ↦ 1) (fun _ ↦ True) [()] 1 ∧
      (1 : ℝ) ∈ thresholdSet (fun _ ↦ 1) (fun _ ↦ True) [()] 1 ∧
      (2 : ℝ) ∈ thresholdSet (fun _ ↦ 1) (fun _ ↦ True) [()] 1 := by
  norm_num [thresholdSet, Beats]

/-- The bidder with later priority loses at the critical bid but wins strictly above it. -/
example :
    (1 / 2 : ℝ) ∉ thresholdSet (fun _ ↦ 1) (fun _ ↦ False) [()] 1 ∧
      (1 : ℝ) ∉ thresholdSet (fun _ ↦ 1) (fun _ ↦ False) [()] 1 ∧
      (2 : ℝ) ∈ thresholdSet (fun _ ↦ 1) (fun _ ↦ False) [()] 1 := by
  norm_num [thresholdSet, Beats]

/-- At equality, earlier priority is needed only against rivals that attain the maximum. -/
example : (1 : ℝ) ∈ thresholdSet (fun j : Bool ↦ if j then 1 else 0)
    (fun j ↦ j = true) [false, true] 1 := by
  norm_num [thresholdSet, Beats]

/-- A negative rival does not attain the zero floor. A zero bid still wins with later priority. -/
example :
    blockerScore (fun _ ↦ -1) [()] = 0 ∧
      ¬ (∃ j ∈ [()], (fun _ : Unit ↦ (-1 : ℝ)) j = blockerScore (fun _ ↦ -1) [()]) ∧
      (0 : ℝ) ∈ thresholdSet (fun _ ↦ -1) (fun _ ↦ False) [()] 1 := by
  norm_num [blockerScore, max_eq_right (show (-1 : ℝ) ≤ 0 by norm_num), thresholdSet, Beats]

/-- Size zero gives price zero, but score zero cannot beat a positive rival, even at bid `2`. -/
example :
    price (fun _ ↦ 1) [()] 0 < 2 ∧
      (2 : ℝ) ∉ thresholdSet (fun _ ↦ 1) (fun _ ↦ True) [()] 0 := by
  norm_num [price, thresholdSet, Beats]

end MathlibExtTest.GameTheory.MechanismDesign.SingleMindedBlocker
