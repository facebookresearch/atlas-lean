/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ExcludeShortCycles
-- Expose the factor enumeration for kernel reduction on the 24 permutations.
import all Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Distinguishing two cycle cutoffs at degree four

With excedance weight two, the three pairs of disjoint transpositions contribute four
apiece. They survive removal of fixed points but not removal of two-cycles.
-/

namespace MathlibExtTest.ShortCycleExclusion

open MetaMathlibExt PowerSeries

private lemma fourth (r total : ℕ)
    (h : ∑ σ ∈ Finset.univ.filter (IsRAssociatedCyclePerm r 4),
      (2 : ℕ) ^ excedanceCount 4 σ = total) :
    coeff 4 (permExcedanceCycleEGF (IsRAssociatedCyclePerm r) (2 : ℚ) 1) = total / 24 := by
  have hr : ∑ σ ∈ Finset.univ.filter (IsRAssociatedCyclePerm r 4),
      (2 : ℚ) ^ excedanceCount 4 σ = total := by exact_mod_cast h
  rw [coeff_permExcedanceCycleEGF]
  simp only [one_pow, mul_one, hr, smul_eq_mul]
  norm_num [Nat.factorial, div_eq_mul_inv, mul_comm]

example : coeff 4 (permExcedanceCycleEGF (fun _ _ => True) (2 : ℚ) 1 *
    subst (-X) (exp ℚ)) = 19 / 12 := by
  have h := rAssociatedPermEGF_eq (2 : ℚ) 1 (by decide)
  simp at h
  rw [← h, fourth 1 38 (by decide)]
  norm_num

example : coeff 4 (permExcedanceCycleEGF (fun _ _ => True) (2 : ℚ) 1 *
    subst (-(X + X ^ 2)) (exp ℚ)) = 13 / 12 := by
  have h := rAssociatedPermEGF_eq (2 : ℚ) 2 (by decide)
  norm_num [excedanceCount, Nat.factorial, smul_eq_mul] at h
  simp only [← map_mul] at h
  norm_num at h
  rw [neg_add_rev, ← h, fourth 2 26 (by decide)]
  norm_num

end MathlibExtTest.ShortCycleExclusion
