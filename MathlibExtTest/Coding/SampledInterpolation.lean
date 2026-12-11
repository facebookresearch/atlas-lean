/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Coding.SampledInterpolation

open Polynomial Finset CodingTheory.SampledInterpolation

private def nodes : Finset ℚ := {0, 1, 2, 3, 4}
private def received (x : ℚ) := if x = 4 then 40 else x

#guard (nodes.powersetCard 2).card = 10
#guard ((nodes.powersetCard 2).filter (fun T ↦ ∀ i ∈ T, i = received i)).card = 6
#guard ((nodes.powersetCard 2).filter (fun T ↦ 4 ∈ T)).card = 4

private theorem close_line :
    nodes.card ≤ (nodes.filter (fun i ↦ X.eval (id i) = received i)).card + 1 := by
  simp only [id_eq, eval_X]; decide

example : trial nodes {0, 2} id received 1 = some X := by
  rw [trial_eq (v := id) (T := {0, 2}) (d := 1) (p := X) (fun _ _ _ _ h ↦ h)
    (by simp) close_line (by decide) (by decide) (by decide)]
  simp [received]

example : trial nodes {0, 4} id received 1 = none := by
  rw [trial_eq (v := id) (T := {0, 4}) (d := 1) (p := X) (fun _ _ _ _ h ↦ h)
    (by simp) close_line (by decide) (by decide) (by decide)]
  simp only [id_eq, eval_X]
  rw [ite_eq_right (by decide)]

example :
    ((nodes.powersetCard 2).filter (fun T ↦ trial nodes T id received 1 = some X)).card = 6 := by
  have h := (count_trials (d := 1) (p := X) (fun _ _ _ _ h ↦ h) (by simp) close_line (by decide)).1
  refine h.trans ?_
  simp only [eval_X]; decide
