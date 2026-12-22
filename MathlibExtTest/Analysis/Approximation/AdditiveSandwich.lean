/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.AdditiveSandwich
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Analysis.Approximation

open MathlibExt.Analysis.Approximation

private noncomputable def staircase (i j : Fin 3) : ℝ := if j < i then 3 else 0

-- Every two-step test passes at radius 3/4: in the decreasing direction the gain is ≤ 0.
example (i k j l : Fin 3) :
    (staircase k j - staircase i j) + (staircase i l - staircase k l) ≤ 2 * (2 * (3 / 4)) := by
  have mono (a b c : Fin 3) (hab : a ≤ b) : staircase a c ≤ staircase b c := by
    unfold staircase
    split_ifs <;> first | omega | norm_num
  have gain (a b c : Fin 3) : staircase a c - staircase b c ≤ 3 := by
    unfold staircase
    split_ifs <;> norm_num
  rcases (show i ≤ k ∨ k ≤ i by omega) with h | h
  · linarith [mono i k l h, gain k i j]
  · linarith [mono k i j h, gain i k l]

-- The closed walk 0 → 1 → 2 → 0 has gain 6. The radius 1 it forces is attained.
example (R : ℝ) :
    (∃ u v : Fin 3 → ℝ, ∀ i j, |staircase i j - (u i + v j)| ≤ R) ↔ 1 ≤ R := by
  constructor
  · intro h
    let p : ℕ → Fin 3 := fun k => if k = 1 then 1 else if k = 2 then 2 else 0
    have hc := (exists_additive_approx_iff_cycles staircase R).mp h 3 p p rfl
    norm_num [Finset.sum_range_succ, p, staircase] at hc
    linarith
  · intro h
    refine ⟨fun i => (i.val : ℝ), fun j => 1 - (j.val : ℝ), fun i j => le_trans ?_ h⟩
    have width (a b : Fin 3) : (a.val : ℝ) ≤ b.val + 2 := by
      exact_mod_cast (show a.val ≤ b.val + 2 by omega)
    unfold staircase
    split_ifs with hlt
    · have hgap : (j.val : ℝ) + 1 ≤ i.val := by
        exact_mod_cast (show j.val + 1 ≤ i.val by omega)
      exact abs_le.mpr ⟨by linarith [width i j], by linarith⟩
    · have hle : (i.val : ℝ) ≤ j.val := by exact_mod_cast (show i.val ≤ j.val by omega)
      exact abs_le.mpr ⟨by linarith, by linarith [width j i]⟩

end MathlibExtTest.Analysis.Approximation
