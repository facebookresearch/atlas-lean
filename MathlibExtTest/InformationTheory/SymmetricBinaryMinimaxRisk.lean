/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SymmetricBinaryMinimaxRisk
import Mathlib.Tactic.NormNum

open InformationTheory Finset

-- With a bit flipped one quarter of the time, the minimax squared error is 3/4.
-- Reporting the unshrunk signs costs one, strictly worse than the posterior mean.
example : let p := fun b : Bool => if b then (1/4:ℝ) else 3/4
    let q := fun b : Bool => p (!b)
    let A := fun t : Bool → ℝ => ∑ i, p i * (t i + 1)^2
    let B := fun t : Bool → ℝ => ∑ i, q i * (t i - 1)^2
    IsLeast (Set.range fun t => max (A t) (B t)) (3/4) ∧
      A (fun b => if b then 1 else -1) = 1 := by
  intro p q A B
  let τ : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  have h := symmetric_binary_minimax_risk p q (by intro b; cases b <;> norm_num [p])
    (by intro b; cases b <;> norm_num [q,p]) τ (fun _ => rfl) (by intro b; cases b <;> rfl)
  have e : 2 * ∑ i, p i * q i / (p i + q i) = 3/4 := by norm_num [p,q,Fintype.sum_bool]
  exact ⟨e ▸ h.2.2.1, by norm_num [A,p,Fintype.sum_bool]⟩
