/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AllowedCycleLengths
-- Evaluate the finite cycle counts in the independent check on five labels.
import all Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Mixing two allowed lengths

With five labels and only lengths two and three allowed, each admissible permutation has
one cycle of each length. Choosing the pair gives ten possibilities and the triple has two
orientations. At excedance weight two the one-cycle series is $u^2+u^3$; with cycle weight
three the fifth exponential coefficient is therefore nine.
-/

namespace MathlibExtTest.AllowedCycleLengths

open Finset Equiv MetaMathlibExt PowerSeries

private abbrev allowed (n : ℕ) (σ : Perm (Fin n)) :=
  ∀ i : Fin n, (univ.filter (σ.SameCycle i)).card ∈ ({2, 3} : Finset ℕ)

private lemma mixed : permExcedanceCycleEGF allowed (2 : ℚ) 3 =
    subst (C 3 * (X ^ 2 + X ^ 3)) (exp ℚ) := by
  have he := cycleLengthsInEGF_q_eq_exp (2 : ℚ) 3 {2, 3} (by simp)
  have e1 : (∑ σ : Perm (Fin (2 - 1)), (2 : ℚ) ^ excedanceCount _ σ) = 1 := by
    exact_mod_cast (show (∑ σ : Perm (Fin 1), (2 : ℕ) ^ excedanceCount _ σ) = 1 by decide)
  have e2 : (∑ σ : Perm (Fin (3 - 1)), (2 : ℚ) ^ excedanceCount _ σ) = 3 := by
    exact_mod_cast (show (∑ σ : Perm (Fin 2), (2 : ℕ) ^ excedanceCount _ σ) = 3 by decide)
  simpa only [sum_insert (show 2 ∉ ({3} : Finset ℕ) by decide), sum_singleton, e1, e2,
    show ((2 : ℕ).factorial : ℚ)⁻¹ • (2 * 1 : ℚ) = 1 by norm_num [Nat.factorial, smul_eq_mul],
    show ((3 : ℕ).factorial : ℚ)⁻¹ • (2 * 3 : ℚ) = 1 by norm_num [Nat.factorial, smul_eq_mul],
    map_one, one_mul] using he

example : coeff 5 (subst (C (3 : ℚ) * (X ^ 2 + X ^ 3)) (exp ℚ)) = 9 := by
  rw [← mixed, coeff_permExcedanceCycleEGF]
  have w : (∑ σ ∈ univ.filter (allowed 5),
      (2 : ℕ) ^ excedanceCount 5 σ * 3 ^ cycleQuotientCount σ) = 1080 := by
    simp_rw [cycleQuotientCount_eq]; decide
  have w' : (∑ σ ∈ univ.filter (allowed 5),
      (2 : ℚ) ^ excedanceCount 5 σ * 3 ^ cycleQuotientCount σ) = 1080 := by exact_mod_cast w
  rw [w']; norm_num [Nat.factorial, smul_eq_mul]

end MathlibExtTest.AllowedCycleLengths
