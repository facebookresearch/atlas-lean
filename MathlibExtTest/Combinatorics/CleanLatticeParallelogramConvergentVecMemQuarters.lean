/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CleanLatticeParallelogramConvergentVecMemQuarters

/-!
# Tests for convergent vectors in the quarters of a clean lattice parallelogram

The nonterminal convergents of `157 / 68 = [2; 3, 4, 5]` exercise the initial even index,
an odd index, and the last index before termination, together with their reflections.

Source: Gabriel Khan, Mizan R. Khan, Riaz R. Khan, and Peng Zhao, *A Geometric Relationship
between Continued Fractions and Clean Lattice Parallelograms*, INTEGERS 26 (2026), Article A10
(arXiv:2401.04356), Lemma 8 (`integers-2026-A10-lem-8`).
-/

open MetaMathlibExt

namespace MathlibExtTest.Combinatorics.CleanLatticeParallelogramConvergentVecMemQuarters

private theorem terminalIndex :
    IsLeast {k | (GenContFract.of ((157 : ℚ) / 68)).TerminatedAt k} 3 := by
  constructor
  · change (GenContFract.of ((157 : ℚ) / 68)).s.get? 3 = none
    exact Option.isNone_iff_eq_none.mp (by decide +kernel)
  · intro k hk
    by_contra! h
    have hk012 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk012 with rfl | rfl | rfl <;> revert hk <;> decide +kernel

example :
    (1, 2) ∈ latticeParallelogram ((1 / 2 : ℝ), 0) (34, 157 / 2) ∧
      (68, 155) ∈ (· + ((69 / 2 : ℝ), 157 / 2)) ''
        latticeParallelogram ((1 / 2 : ℝ), 0) (34, 157 / 2) := by
  have hv : convergentVec ((157 : ℚ) / 68) (0 : ℤ) = (1, 2) := by
    have hfloor : ⌊(157 : ℚ) / 68⌋ = 2 := by decide +kernel
    simpa only [hfloor, Int.cast_ofNat] using (convergentVec_initial ((157 : ℚ) / 68)).2.2.1
  have h := (convergentVec_mem_quarters (a := 68) (n := 157) (i := 0)
    (by decide) (by decide) (by decide) terminalIndex (by decide)).1 (by decide)
  convert h using 1 <;> norm_num [hv]

example :
    (4, 7) ∈ (· + ((1 / 2 : ℝ), 0)) ''
        latticeParallelogram ((1 / 2 : ℝ), 0) (34, 157 / 2) ∧
      (65, 150) ∈ (· + ((34 : ℝ), 157 / 2)) ''
        latticeParallelogram ((1 / 2 : ℝ), 0) (34, 157 / 2) := by
  have hv : convergentVec ((157 : ℚ) / 68) (1 : ℤ) = (3, 7) := by
    have hB : (GenContFract.of ((157 : ℚ) / 68)).dens 1 = 3 := by decide +kernel
    have hA : (GenContFract.of ((157 : ℚ) / 68)).nums 1 = 7 := by decide +kernel
    norm_num [convergentVec, hB, hA]
  have h := (convergentVec_mem_quarters (a := 68) (n := 157) (i := 1)
    (by decide) (by decide) (by decide) terminalIndex (by decide)).2 (by decide)
  convert h using 1 <;> norm_num [hv]

example :
    (13, 30) ∈ latticeParallelogram ((1 / 2 : ℝ), 0) (34, 157 / 2) ∧
      (56, 127) ∈ (· + ((69 / 2 : ℝ), 157 / 2)) ''
        latticeParallelogram ((1 / 2 : ℝ), 0) (34, 157 / 2) := by
  have hv : convergentVec ((157 : ℚ) / 68) (2 : ℤ) = (13, 30) := by
    have hB : (GenContFract.of ((157 : ℚ) / 68)).dens 2 = 13 := by decide +kernel
    have hA : (GenContFract.of ((157 : ℚ) / 68)).nums 2 = 30 := by decide +kernel
    norm_num [convergentVec, hB, hA]
  have h := (convergentVec_mem_quarters (a := 68) (n := 157) (i := 2)
    (by decide) (by decide) (by decide) terminalIndex (by decide)).1 (by decide)
  convert h using 1 <;> norm_num [hv]

end MathlibExtTest.Combinatorics.CleanLatticeParallelogramConvergentVecMemQuarters
