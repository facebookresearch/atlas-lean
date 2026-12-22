/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.MetricSpace.CollapseDescent
import Mathlib.Tactic

noncomputable section
open MetricCollapse Metric TopologicalSpace Set Function Topology

-- In the punctured real line the positive component is clopen, yet arbitrarily close to
-- the negative component. The collapse distance and the final topology differ at its image.
local notation "P" => {x : ℝ // x ≠ 0}
private def positiveSide : Closeds P := ⟨{x | 0 ≤ x.val}, isClosed_le continuous_const
  continuous_subtype_val⟩
private instance : Nonempty positiveSide := ⟨⟨⟨1, one_ne_zero⟩, zero_le_one⟩⟩
example : ¬ IsQuotientMap (project positiveSide) := by
  intro h; have op : IsOpen (positiveSide : Set P) := by
    have eq : (positiveSide : Set P) = {x : P | 0 < x.val} := by
      ext x; change (0 : ℝ) ≤ x.val ↔ 0 < x.val
      exact ⟨fun h ↦ lt_of_le_of_ne h x.property.symm, le_of_lt⟩
    rw [eq]; exact isOpen_lt continuous_const continuous_subtype_val
  obtain ⟨r, hr, inc⟩ := (quotient_iff_tubes _).mp h _ op Subset.rfl
  let a : P := ⟨r / 4, by positivity⟩
  let b : P := ⟨-(r / 4), by simp; positivity⟩
  have ha : a ∈ positiveSide := (by dsimp [a]; positivity : (0 : ℝ) ≤ a.val)
  have near := infDist_le_dist_of_mem (x := b) ha
  change infDist b positiveSide ≤ |-(r / 4) - r / 4| at near
  rw [abs_of_nonpos (by linarith)] at near
  have bad := inc (show infDist b positiveSide < r by linarith)
  change 0 ≤ -(r / 4) at bad; linarith

end
