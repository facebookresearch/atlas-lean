/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ThinnedCountZeroInversion
import Mathlib.Tactic

open InformationTheory

-- One-third retention: the unbiased inverse takes value 16 on four observed items,
-- and its squared error averaged over thinnings of four hidden items is also 16.
example :
    let E := fun (F : ℕ → ℝ) =>
      Nat.rec (motive := fun _ => ℕ → ℝ) F (fun _ G s => (1-1/3)*G s+(1/3)*G (s+1)) 4 0
    E (fun y => ((-2:ℝ)^y)^2)=16 := by
  intro E
  have h := (thinned_count_zero_inversion (1/3) ⟨by norm_num,by norm_num⟩).2.2.1 3
  have t : (1-1/3:ℝ)/(1/3)=2 := by norm_num
  rw [t] at h; convert h using 1; norm_num
