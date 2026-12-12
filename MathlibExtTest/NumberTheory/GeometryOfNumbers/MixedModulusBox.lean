/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeometryOfNumbers.MixedModulusBox

example (a : ℤ) : ∃ x : Fin 1 → ℤ, x ≠ 0 ∧ (7 : ℤ) ∣ a * x 0 ∧ |(x 0 : ℝ)| ≤ 7 := by
  obtain ⟨x,hx,hd,hb,_⟩ := Int.exists_vector_mixed_congruence_box (m := 1) (n := 1)
    (fun _ _ ↦ a) (fun _ ↦ 7) (by decide) (fun _ ↦ 7) (by norm_num) 0 (by simp)
  exact ⟨x,hx,by simpa using hd 0,hb 0⟩
