/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.MinkowskiEscape
import Mathlib.Tactic

/-! # Both branches of the planar example, sharpness, and the sequence quantifier -/

open Metric Set Filter MathlibExt.Topology.MinkowskiEscape
open scoped Pointwise Topology

namespace MathlibExtTest.MinkowskiEscape

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev F : Set Plane := {p | 1 ≤ p 0 * p 1}
private abbrev H : Set Plane := {p | p 0 = 0}

-- A negative first coordinate really occurs; every point of the vertical axis is missing.
example (t : ℝ) : (!₂[-2, t] : Plane) ∈ F - H ∧
    (!₂[0, t] : Plane) ∈ closure (F - H) ∧ (!₂[0, t] : Plane) ∉ F - H := by
  obtain ⟨_, _, _, diff, dense, _⟩ := hyperbolic_missing_line (c := 1) zero_lt_one
  change F - H = Hᶜ at diff
  refine ⟨?_, dense _, ?_⟩ <;> rw [diff]
  · change (-2 : ℝ) ≠ 0; norm_num
  · exact fun h => h rfl

-- The bound is attained, not just an infimum: at level 6 and height 2 the closest gap is 3.
example : IsLeast {r : ℝ | ∃ p q : Plane, 6 ≤ p 0 * p 1 ∧ |p 1| ≤ 2 ∧ q 0 = 0 ∧
    dist p q = r} 3 := by
  convert truncated_axis_gap (c := 6) (R := 2) (by norm_num) (by norm_num) using 1; norm_num

-- A representation converging to the missing point (0,7) forces *both* factors to escape.
example {a b : ℕ → Plane} (ha : ∀ n, a n ∈ F) (hb : ∀ n, b n ∈ H)
    (h : Tendsto (fun n => a n - b n) atTop (𝓝 !₂[(0 : ℝ), 7])) :
    Tendsto (fun n => ‖a n‖) atTop atTop ∧ Tendsto (fun n => ‖b n‖) atTop atTop := by
  obtain ⟨hf, hh, _, diff, dense, _⟩ := hyperbolic_missing_line (c := 1) zero_lt_one
  have missing : (!₂[0, 7] : Plane) ∉ F - H := by
    change F - H = Hᶜ at diff; rw [diff]; exact fun e => e rfl
  exact ((missing_difference_iff hf hh _).mp ⟨dense _, missing⟩).2 a b ⟨fun n => ⟨ha n, hb n⟩, h⟩

-- Existence of just one escaping approximation does not imply omission: n - n = 0.
example : (0 : ℝ) ∈ (univ : Set ℝ) - univ ∧
    Tendsto (fun n : ℕ => (n : ℝ) - n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ‖(n : ℝ)‖) atTop atTop := by
  refine ⟨mem_sub.mpr ⟨0, trivial, 0, trivial, sub_zero _⟩, ?_, ?_⟩
  · simp
  · simpa [Real.norm_eq_abs] using (tendsto_natCast_atTop_atTop (R := ℝ))

end MathlibExtTest.MinkowskiEscape
