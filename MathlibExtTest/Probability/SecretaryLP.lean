/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SecretaryLP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-! # Tests for `MathlibExt.Probability.SecretaryLP` -/

namespace MathlibExtTest.Probability.SecretaryLP

open MathlibExt.Probability.SecretaryLP MathlibExt.Probability.SecretaryWithAdvice

/-- With two arrivals the objective weights the coordinates by `1 / 2` and `1`. -/
example : secretaryLPObjective 2 ![1, 1] = 3 / 2 := by
  norm_num [secretaryLPObjective, Fin.sum_univ_two]

/-- At the second of two positions the bound is half of the mass left by the first. -/
example : secretaryLPBound 2 ![1 / 2, 1 / 4] 1 = 1 / 4 := by
  norm_num [secretaryLPBound, Finset.sum_filter, Fin.sum_univ_two]

/-- With cutoff `1` the threshold rule hires the first arrival, which is always the best so far. -/
example (z : Arrival 2 Unit × Unit) : thresholdPolicy (n := 2) (R := Unit) 1 z = some 0 := by
  have h0 : (0 : Fin 2) ∈ Finset.univ.filter (fun i : Fin 2 =>
      1 ≤ i.val + 1 ∧ ∀ j : Fin 2, j.val ≤ i.val → z.1.1 j ≤ z.1.1 i) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, fun j hj => ?_⟩
    have hj0 : j = 0 := Fin.ext (Nat.le_zero.mp hj)
    subst hj0
    exact le_rfl
  have hne : (Finset.univ.filter (fun i : Fin 2 =>
      1 ≤ i.val + 1 ∧ ∀ j : Fin 2, j.val ≤ i.val → z.1.1 j ≤ z.1.1 i)).Nonempty := ⟨0, h0⟩
  simp only [thresholdPolicy]
  rw [dite_eq_left hne]
  exact congrArg some (le_antisymm (Finset.min'_le _ _ h0) (Fin.zero_le _))

/-- With a cutoff past the last of two positions the threshold rule hires nobody. -/
example (z : Arrival 2 Unit × Unit) : thresholdPolicy (n := 2) (R := Unit) 3 z = none := by
  have hnone : ¬ (Finset.univ.filter (fun i : Fin 2 =>
      3 ≤ i.val + 1 ∧ ∀ j : Fin 2, j.val ≤ i.val → z.1.1 j ≤ z.1.1 i)).Nonempty := by
    rintro ⟨i, hi⟩
    have hlt := i.isLt
    have h3 := (Finset.mem_filter.mp hi).2.1
    omega
  simp only [thresholdPolicy]
  rw [dite_eq_right hnone]

end MathlibExtTest.Probability.SecretaryLP
