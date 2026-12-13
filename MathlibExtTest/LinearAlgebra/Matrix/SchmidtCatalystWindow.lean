/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SchmidtCatalystWindow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open SchmidtCatalysis Matrix

namespace SchmidtCatalystExamples

-- The paper's concrete example, including multiplicities and both zero-padded entries.
example : let x : Fin 8 → Fin 4 × Fin 2 :=
      ![(0, 0), (1, 0), (0, 1), (1, 1), (2, 0), (3, 0), (2, 1), (3, 1)]
    let y : Fin 8 → Fin 4 × Fin 2 :=
      ![(0, 0), (0, 1), (1, 0), (2, 0), (1, 1), (2, 1), (3, 0), (3, 1)]
    (withQubit source (3 / 5)) ∘ x =
      ![24 / 100, 24 / 100, 16 / 100, 16 / 100, 6 / 100, 6 / 100, 4 / 100, 4 / 100] ∧
    (withQubit target (3 / 5)) ∘ y =
      ![30 / 100, 20 / 100, 15 / 100, 15 / 100, 10 / 100, 10 / 100, 0, 0] := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [Function.comp_apply, withQubit, source, target]

-- At the other endpoint the two largest entries tie in sum, but the four-entry inequality
-- is strict: the target has an excess of 1/80. At the paper's endpoint the four-entry gap is zero.
example : let sums := fun (p : Fin 4 → ℝ) (r : ℝ) (k : ℕ) ↦
      {z : ℝ | ∃ s : Finset (Fin 4 × Fin 2), s.card = k ∧ ∑ i ∈ s, withQubit p r i = z}
    IsGreatest (sums source (5 / 8) 2) (1 / 2) ∧ IsGreatest (sums target (5 / 8) 2) (1 / 2) ∧
    IsGreatest (sums source (5 / 8) 4) (4 / 5) ∧ IsGreatest (sums target (5 / 8) 4) (13 / 16) := by
  simpa only [show (4 : ℝ) * (5 / 8) / 5 = 1 / 2 by norm_num,
    show (1 + (5 / 8 : ℝ)) / 2 = 13 / 16 by norm_num]
    using binding_prefixes (r := 5 / 8) (by norm_num) (by norm_num)

-- An interior catalyst works; on either side of the closed window no convex mixture of
-- permutations exists, including above the target ordering change at 2/3.
example : ∀ r ∈ ({(59 / 100 : ℝ), 61 / 100, 63 / 100, 3 / 4} : Finset ℝ),
    (∃ w : Equiv.Perm (Fin 4 × Fin 2) → ℝ, (∀ π, 0 ≤ w π) ∧ (∑ π, w π) = 1 ∧
      withQubit source r = ∑ π, w π • (π.permMatrix ℝ *ᵥ withQubit target r)) ↔ r = 61 / 100 := by
  intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    rw [permutation_window (by norm_num) (by norm_num)] <;> norm_num

end SchmidtCatalystExamples
