/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FixedColumnHooksFixedColumnHookHookOddDistinctGenFunEven

/-!
# Tests for fixed hooks in odd distinct partitions in even columns

The corollaries exercise a nonconstant lower Gaussian factor, a larger even column,
and a negative fixed-hook offset.
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace FixedColumnHooksFixedColumnHookHookOddDistinctGenFunEven

open MetaMathlibExt PowerSeries MathlibExt

example (n : ℕ) :
    (((Nat.Partition.odds n ∩ Nat.Partition.distincts n).filter (fun p =>
        ((Finset.Icc 1 n).filter (fun s =>
          IsFixedColumnHook p 2 s 5 ∧ partitionHookLength p s 2 = 7)).Nonempty)).card : ℚ) =
      coeff n ((X : ℚ⟦X⟧) ^ 19 * (1 + X) * (1 - X ^ 2)⁻¹ * (1 + X ^ 2)) := by
  have hs : (Finset.Icc ((2 * 7 + 2) / 3) 7).filter Even = {6} := by decide
  have h := fixedColumnHook_hook_oddDistinct_genFun_even n 2 7 5
    (by decide) (by decide) (by decide) (by decide)
  rw [hs] at h
  simpa [qPochFin, gaussBinom, Finset.prod_range_succ, Nat.choose] using h

example (n : ℕ) :
    (((Nat.Partition.odds n ∩ Nat.Partition.distincts n).filter (fun p =>
        ((Finset.Icc 1 n).filter (fun s =>
          IsFixedColumnHook p 4 s 3 ∧ partitionHookLength p s 4 = 6)).Nonempty)).card : ℚ) =
      coeff n ((X : ℚ⟦X⟧) ^ 33 * ((1 + X) * (1 + X ^ 3)) *
        (qPochFin (X ^ 2) 2)⁻¹) := by
  have hs : (Finset.Icc ((2 * 6 + 2) / 3) 6).filter Even = {4, 6} := by decide
  have h := fixedColumnHook_hook_oddDistinct_genFun_even n 4 6 3
    (by decide) (by decide) (by decide) (by decide)
  rw [hs] at h
  simpa [gaussBinom, Finset.prod_range_succ, Nat.choose] using h

example (n : ℕ) :
    (((Nat.Partition.odds n ∩ Nat.Partition.distincts n).filter (fun p =>
        ((Finset.Icc 1 n).filter (fun s =>
          IsFixedColumnHook p 2 s (-1) ∧ partitionHookLength p s 2 = 4)).Nonempty)).card : ℚ) =
      coeff n ((X : ℚ⟦X⟧) ^ 45 * (1 + X) *
        (qPochFin (X ^ 2) 4)⁻¹) := by
  have hs : (Finset.Icc ((2 * 4 + 2) / 3) 4).filter Even = {4} := by decide
  have h := fixedColumnHook_hook_oddDistinct_genFun_even n 2 4 (-1)
    (by decide) (by decide) (by decide) (by decide)
  rw [hs] at h
  simpa [gaussBinom, Finset.prod_range_succ, Nat.choose] using h

end FixedColumnHooksFixedColumnHookHookOddDistinctGenFunEven
end MathlibExtTest.Combinatorics.Enumerative
