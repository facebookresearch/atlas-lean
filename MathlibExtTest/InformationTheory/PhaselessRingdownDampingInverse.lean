/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PhaselessRingdownDampingInverse
import Mathlib.Tactic

open InformationTheory

private noncomputable def reference : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n+2 => reference (n+1)-(1/2)*reference n

-- A gain-four detector with baseline two on the reference produces these seven readings.
example (P Q G B : ℝ) (X : ℕ → ℝ) (rec : ∀ j,X (j+2)=P*X (j+1)-Q*X j)
    (hit : ∀ i : Fin 7,G*(X i.val)^2+B=(![2,6,6,3,2,9/4,9/4] : Fin 7 → ℝ) i) :
    Q=1/2 ∧ P^2=1 := by
  have eq := phaseless_ringdown_damping_inverse 1 (1/2) 4 2 P Q G B reference X (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr (by norm_num [reference]))
    (by intro j; rw [reference]; ring) rec (by
      intro j hj; have h := hit ⟨j,by omega⟩; interval_cases j <;> norm_num [reference] at h ⊢ <;>
        linarith only [h])
  exact ⟨eq.1.symm,by simpa using eq.2.symm⟩
