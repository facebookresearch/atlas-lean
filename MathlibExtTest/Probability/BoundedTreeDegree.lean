/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.BoundedTreeDegreeLaw
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Boundary tests on the actual path graph with two labels. -/

open MathlibExt.Probability.BoundedTreeDegree SimpleGraph

namespace BoundedTreeDegreeTest

private def edge {D : ℕ} (hD : 2 ≤ D) : Tree 2 D :=
  ⟨pathGraph 2, isTree_pathGraph_add_one 1, fun v => by
    have h : Nat.card ((pathGraph 2).neighborSet v) < 2 := by
      rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
      simpa only [Fintype.card_fin] using (pathGraph 2).degree_lt_card_verts v
    have bound (f : Fintype ((pathGraph 2).neighborSet v)) : @Fintype.card _ f ≤ D :=
      (@Nat.card_eq_fintype_card _ f).symm.le.trans (by omega)
    rw [← card_neighborSet_eq_degree]
    exact bound _⟩

-- With N = 2 the empirical mean is one: the missing 2/N is not a rounding error.
example : ∑ i : Fin 2, ((i.val : ℝ) + 1) * frequency (edge (D := 2) (by decide)) i = 1 := by
  calc
    _ = 2 - (2 : ℝ) / 2 := mean_frequency (edge (D := 2) (by decide)) (by decide)
    _ = 1 := by norm_num

-- No choice of a random second coordinate could give a coupling at radius 2/N = 1.
-- Every point of the mean-two simplex is at distance 4/N = 2 from this observation.
example : ¬ ∃ y : meanTwo 2, l1 (frequency (edge (D := 2) (by decide))) y.val ≤ 1 := by
  rintro ⟨y, hy⟩
  rw [l1_cap_two (edge (D := 2) (by decide)) (by decide) y] at hy
  norm_num at hy

-- The very same graph at cap three starts at (1,0,0). The deterministic repair sends only
-- half of its leaf mass to degree three and lands at (1/2,0,1/2), at ℓ¹ distance one.
example :
    let T := edge (D := 3) (by decide)
    let y := corrected T (by decide) (by decide)
    y.val 0 = 1 / 2 ∧ y.val 1 = 0 ∧ y.val 2 = 1 / 2 ∧ l1 (frequency T) y.val = 1 := by
  let T := edge (D := 3) (by decide)
  have hs := sum_frequency T (by decide)
  have hm := mean_frequency T (by decide)
  have h₁ := frequency_nonneg T 1
  have h₂ := frequency_nonneg T 2
  norm_num [Fin.sum_univ_three] at hs hm
  have e₀ : frequency T 0 = 1 := by linarith
  have e₁ : frequency T 1 = 0 := by linarith
  have e₂ : frequency T 2 = 0 := by linarith
  let y := corrected T (by decide) (by decide)
  change y.val 0 = 1 / 2 ∧ y.val 1 = 0 ∧ y.val 2 = 1 / 2 ∧ l1 (frequency T) y.val = 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [y, corrected, moveFromLeaf, e₀]
  · norm_num [y, corrected, moveFromLeaf, e₁]
  · norm_num [y, corrected, moveFromLeaf, e₂]
  · norm_num [y, l1_corrected]

-- At the cap-two limit the empty coordinate contributes no entropy, and 1! contributes no cost.
example (β : ℝ) (c : Fin 2 → ℝ) : functional β c ![0, 1] = β * c 1 := by
  norm_num [functional, Fin.sum_univ_two, Nat.factorial]

end BoundedTreeDegreeTest
