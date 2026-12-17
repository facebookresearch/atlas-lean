/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ContactOffspring
import Mathlib.Tactic.NormNum

/-! # Contact transmission with excluded, absent and competing edges -/

open WantedExt.Biology.DegreeStructuredNextGenerationMatrixWanted

example : edgeTransmissionProbability 2 3 = 2 / 5 := by
  rw [(edgeTransmissionProbability_eq (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 3)).1]
  norm_num

example (d : ℕ) (q : PMF Bool) (k : Bool) : expectedOffspring d q 0 7 k = 0 := by
  rw [expectedOffspring_eq d q k le_rfl (by norm_num : (0 : ℝ) < 7)]
  simp

example (q : PMF Bool) (k : Bool) :
    expectedOffspring 0 q 3 1 k = 0 ∧ expectedOffspring 1 q 3 1 k = 0 := by
  constructor <;> rw [expectedOffspring_eq _ q k (by norm_num) (by norm_num)] <;> norm_num

-- Three available edges, one recovery clock. The neighbour law is concentrated on true.
example : expectedOffspring 4 (PMF.pure true) 2 1 true = 2 ∧
    expectedOffspring 4 (PMF.pure true) 2 1 false = 0 := by
  constructor <;> rw [expectedOffspring_eq _ _ _ (by norm_num) (by norm_num)] <;>
    norm_num [PMF.pure_apply]

-- The degree-one column is zero even when its sole neighbour has the other class.
example : nextGenerationMatrix (fun b : Bool => if b then 4 else 1)
    (fun b => PMF.pure (!b)) 2 1 true false = 0 := by
  unfold nextGenerationMatrix
  rw [expectedOffspring_eq _ _ _ (by norm_num) (by norm_num)]
  norm_num

-- Four leaves for each degree-four parent. Only the parent column can transmit onward.
example : nextGenerationMatrix (fun b : Bool => if b then 4 else 1)
    (fun b => PMF.pure (!b)) 2 1 false true = 2 := by
  let degree : Bool → ℕ := fun b => if b then 4 else 1
  let nodes : Bool → ℕ := fun b => if b then 1 else 4
  let contacts : Matrix Bool Bool ℕ := fun k m => if k = m then 0 else 4
  have hq : ∀ k m : Bool, (PMF.pure (!m) k).toReal =
      (contacts k m : ℝ) / (degree m * nodes m : ℕ) := by
    intro k m
    cases k <;> cases m <;> norm_num [PMF.pure_apply, contacts, degree, nodes]
  rw [nextGenerationMatrix_entry degree nodes contacts (fun b => PMF.pure (!b))
    (by intro k; cases k <;> norm_num [degree]) hq (by norm_num) (by norm_num)]
  norm_num [contacts, degree, nodes]
