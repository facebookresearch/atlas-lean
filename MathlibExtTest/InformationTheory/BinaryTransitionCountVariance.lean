/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinaryTransitionCountVariance
import Mathlib.Tactic

open InformationTheory Finset

-- Five neighboring transitions at bias 1/4 have weighted variance 99/64, strictly more than
-- the 75/64 that treating those transition indicators as independent would predict.
example : let p : ℝ := 1/4
    let T := fun w : Fin 6 → Bool =>
      ((univ.filter fun i : Fin 5 => w i.castSucc ≠ w i.succ).card : ℝ)
    let P := fun w : Fin 6 → Bool => ∏ i, if w i then p else 1 - p
    let q := ∑ w, P w * (T w - 5 * (3/8)) ^ 2
    q = 99/64 ∧ 75/64 < q := by
  intro p T P q
  have h := (binary_transition_count_variance p 3).2.2
  have hm : (((3 : ℕ) : ℝ) + 2) * (2 * p * (1 - p)) = 5 * (3/8) := by norm_num [p]
  rw [hm] at h
  have equal : q = 99/64 := by
    simp only [q, T, P]
    rw [h]
    norm_num [p]
  exact ⟨equal, by rw [equal]; norm_num⟩
