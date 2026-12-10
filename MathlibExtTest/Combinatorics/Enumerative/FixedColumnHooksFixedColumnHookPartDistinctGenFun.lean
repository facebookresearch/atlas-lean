/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FixedColumnHooksFixedColumnHookPartDistinctGenFun

namespace MathlibExtTest.Combinatorics.Enumerative.FixedColumnHooksFixedColumnHookPartDistinctGenFun

open Finset PowerSeries MathlibExt MetaMathlibExt

private noncomputable def series (m k : ℕ) (h : ℤ) : ℚ⟦X⟧ :=
  ∑ s ∈ range (k - m + 1),
    X ^ ((s : ℤ) * (k + m) + k * (k - h - m + 1) +
        (((s : ℤ) + k - m + 1 - h).toNat.choose 2 : ℕ) + (s.choose 2 : ℕ)).toNat *
      (∏ i ∈ range (m - 1), (1 + (X : ℚ⟦X⟧) ^ (i + 1))) *
      (qPochFin (X : ℚ⟦X⟧) ((s : ℤ) + k - h - m).toNat)⁻¹ * gaussBinom X (k - m) s

-- The paper's case `m = 1`, `k = 2`, `h = 0`.
example : (((Nat.Partition.distincts 12).filter (fun p =>
    ((Finset.Icc 1 12).filter (fun s =>
      IsFixedColumnHook p 1 s 0 ∧ partitionRowLen p s = 2)).Nonempty)).card : ℚ) =
    coeff 12 (series 1 2 0) :=
  fixedColumnHook_part_distinct_genFun 12 1 2 0 (by decide) (by decide) (by decide)

-- A second column with two summands.
example : (((Nat.Partition.distincts 9).filter (fun p =>
    ((Finset.Icc 1 9).filter (fun s =>
      IsFixedColumnHook p 2 s 0 ∧ partitionRowLen p s = 3)).Nonempty)).card : ℚ) =
    coeff 9 (series 2 3 0) :=
  fixedColumnHook_part_distinct_genFun 9 2 3 0 (by decide) (by decide) (by decide)

-- A negative `h` shifts `d` and the `toNat` exponents.
example : (((Nat.Partition.distincts 12).filter (fun p =>
    ((Finset.Icc 1 12).filter (fun s =>
      IsFixedColumnHook p 1 s (-1) ∧ partitionRowLen p s = 2)).Nonempty)).card : ℚ) =
    coeff 12 (series 1 2 (-1)) :=
  fixedColumnHook_part_distinct_genFun 12 1 2 (-1) (by decide) (by decide) (by decide)

-- When the part fills the column, only the `s = 0` summand appears.
example (n m : ℕ) (h : ℤ) (hm : 1 ≤ m) (hh : h + m ≤ m) :
    (((Nat.Partition.distincts n).filter (fun p =>
      ((Finset.Icc 1 n).filter (fun s =>
        IsFixedColumnHook p m s h ∧ partitionRowLen p s = m)).Nonempty)).card : ℚ) =
      coeff n (∑ s ∈ Finset.range 1,
        X ^ ((s : ℤ) * (m + m) + m * (m - h - m + 1) +
            (((s : ℤ) + m - m + 1 - h).toNat.choose 2 : ℕ) + (s.choose 2 : ℕ)).toNat *
          (∏ i ∈ Finset.range (m - 1), (1 + (X : ℚ⟦X⟧) ^ (i + 1))) *
          (qPochFin (X : ℚ⟦X⟧) ((s : ℤ) + m - h - m).toNat)⁻¹ *
          gaussBinom X (m - m) s) := by
  rw [fixedColumnHook_part_distinct_genFun n m m h hm le_rfl hh,
    show m - m + 1 = 1 from by omega]

private def tenTwo : Nat.Partition 12 := ⟨{10, 2}, by decide, by decide⟩

private def sixThree : Nat.Partition 9 := ⟨{6, 3}, by decide, by decide⟩

private def sevenThreeTwo : Nat.Partition 12 := ⟨{7, 3, 2}, by decide, by decide⟩

-- The partition (10, 2) has its fixed hook in column 1 at row 2 only.
example : (Icc 1 12).filter (fun r => IsFixedColumnHook tenTwo 1 r 0 ∧
    partitionRowLen tenTwo r = 2) = {2} := by
  decide

-- The partition (6, 3) has its fixed hook in column 2 at row 2 only.
example : (Icc 1 9).filter (fun r => IsFixedColumnHook sixThree 2 r 0 ∧
    partitionRowLen sixThree r = 3) = {2} := by
  decide

-- The partition (7, 3, 2) has its `(-1)`-fixed hook in column 1 at row 3 only.
example : (Icc 1 12).filter (fun r => IsFixedColumnHook sevenThreeTwo 1 r (-1) ∧
    partitionRowLen sevenThreeTwo r = 2) = {3} := by
  decide

end MathlibExtTest.Combinatorics.Enumerative.FixedColumnHooksFixedColumnHookPartDistinctGenFun
