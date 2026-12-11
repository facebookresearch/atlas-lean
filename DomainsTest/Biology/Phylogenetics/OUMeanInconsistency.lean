/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.OUMeanInconsistency

/-! # Tests for the stationary OU mean on bounded trees -/

@[expose] public section

open Phylogenetics.OrnsteinUhlenbeck Matrix

-- Zero innovations on a path of total length five attenuate the root by exp (-5α).
example (α z : ℝ) : pathResponse α (fun _ : Unit => 0) [(2, ()), (3, ())] z =
    Real.exp (-5 * α) * z := by
  simp [pathResponse, ← mul_assoc, ← Real.exp_add]
  congr 2 <;> ring

-- At zero tip distance the stationary variance is recovered, even for a singleton.
example (α γ : ℝ) : treeCov α γ (fun _ _ : Unit => 0) () () = γ := by
  simp [treeCov]

-- The cited wrong rate really is positive and differs from the true one; its weights and
-- quadratic variance are evaluated with the *working* and *true* matrices, respectively.
example : let α := Real.log 2 / 2
    let d := fun (i j : Fin 2) => if i = j then (0 : ℝ) else 2
    let w := meanWeights (treeCov (Real.log 2) 1 d)
    Real.log 2 ≠ α ∧ w 0 = 1 / 2 ∧ w 1 = 1 / 2 ∧ w ⬝ᵥ (treeCov α 1 d *ᵥ w) = 3 / 4 := by
  obtain ⟨hw, hv, _, _, hne⟩ := two_tip_star_equality (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  exact ⟨hne, congrFun hw 0, congrFun hw 1, hv⟩
