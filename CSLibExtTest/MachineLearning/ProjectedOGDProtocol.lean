/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.ProjectedOGDProtocol
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Tests for the timing of projected online play, clipping, and inexact feedback. -/

namespace Cslib.MachineLearning.ProjectedOGD.Tests

open scoped InnerProductSpace

private abbrev feasible := Set.Ici (0 : ℝ)

private noncomputable def clip (y : ℝ) : feasible := ⟨max 0 y, le_max_left ..⟩

private theorem towards (y : ℝ) (u : feasible) : ‖(clip y : ℝ) - u.val‖ ≤ ‖y - u.val‖ := by
  have hu : 0 ≤ u.val := u.property
  by_cases h : 0 ≤ y
  · simp [clip, max_eq_right h]
  · have hy : y ≤ 0 := le_of_not_ge h
    simp [clip, Real.norm_eq_abs, abs_of_nonpos (show y - u.val ≤ 0 by linarith),
      abs_of_nonneg hu, hy]

private abbrev initial : feasible := ⟨2, by norm_num⟩
private abbrev zeroPoint : feasible := ⟨0, le_rfl⟩

-- Round zero starts at 2 with no observations. The first direction is 3, so 2-3
-- clips to 0. The next direction is -1; this moves from 0 to 1. The loss values
-- recorded in the history do not substitute for the supplied directions.
private noncomputable def sample (t : ℕ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  if t = 0 then (fun x => 3*x, fun _ => 3) else (fun x => -x, fun _ => -1)

example : let play := historyPlay clip towards (fun _ => 1) (fun _ => by norm_num) initial
    (play 0 (fun i => sample i.val) : ℝ) = 2 ∧ (play 1 (fun i => sample i.val) : ℝ) = 0 ∧
      (play 2 (fun i => sample i.val) : ℝ) = 1 := by
  norm_num [historyPlay, certifiedMove, sample, clip, Fin.last]

-- The signed error term is necessary: if every direction reported to the learner is zero,
-- the true linear loss x costs exactly 2 per round against comparator 0, with zero update
-- energy and no change in distance to the comparator.
private theorem frozen (T : ℕ) :
    (historyPlay clip towards (fun _ => 1) (fun _ => by norm_num) initial T
      (fun _ => (id, fun _ => 0)) : ℝ) = 2 := by
  induction T with
  | zero => rfl
  | succ T ih => simp [historyPlay, certifiedMove, clip, ih]

example (T : ℕ) :
    let x := fun t => historyPlay clip towards (fun _ => 1) (fun _ => by norm_num) initial t
      (fun _ => (id, fun _ => 0))
    (∑ t ∈ Finset.range T, ((x t : ℝ) - zeroPoint.val)) = 2 * (T : ℝ) ∧
      (∑ t ∈ Finset.range T, ⟪(1 : ℝ) - 0, (x t : ℝ) - zeroPoint.val⟫_ℝ) = 2 * (T : ℝ) := by
  dsimp only; simp [frozen, inner, mul_comm]

-- In this example the signed certificate is attained for every horizon, including zero.
example (T : ℕ) :
    let x := fun t => historyPlay clip towards (fun _ => 1) (fun _ => by norm_num) initial t
      (fun _ => (id, fun _ => 0))
    (∑ t ∈ Finset.range T, ((x t : ℝ) - zeroPoint.val)) + ‖(x T : ℝ) - zeroPoint.val‖^2 / 2 ≤
        ‖initial.val - zeroPoint.val‖^2 / 2 + 2 * T := by
  have bound := regret_inexact clip towards 1 (by norm_num) initial zeroPoint
    (fun _ => id) (fun _ _ => 1) (fun _ _ => 0) T (by intros; simp [inner])
  simpa [frozen, inner, mul_comm] using bound

-- Exercise the actual protocol on convex zero losses. A zero-round horizon has zero regret,
-- and at any later round the payment is exactly the revealed zero loss.
example (T : ℕ) :
    let protocol := projected_online_gradient_descent_protocol feasible clip towards
      (fun _ => 1) (fun _ => by norm_num) initial
    protocol.2.1 (fun _ _ => 0) (fun _ _ => 0) T = 0 ∧
      protocol.2.2.1 (fun _ _ => 0) (fun _ _ => 0) zeroPoint 0 = 0 := by
  intro protocol
  have spec := protocol.2.2.2 (fun _ _ => 0) (fun _ _ => 0)
    (fun _ => convexOn_const 0 (convex_Ici _)) (by intros; simp)
  exact ⟨spec.2.2.2.1 T, by simpa using spec.2.2.2.2 zeroPoint 0⟩

end Cslib.MachineLearning.ProjectedOGD.Tests
