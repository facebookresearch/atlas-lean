/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.MinimumSupportAffineFlats
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Two quadratics on the binary four-cube

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.16 and Proposition 5.17(2), pp. 140–141; the tilted plane and the weight-six comparison are finite examples for the local classification, not examples given in the source.
-/

open Cslib.CodingTheory.ReedMuller MinimumFlats Finset MvPolynomial Module
private abbrev B := ZMod 2
private abbrev W := Fin 4 → B
private def tilted (x : W) := (x 0 + x 1) * (1 + x 2 + x 3)
private def heavy (x : W) := x 0 * x 1 + x 2 * x 3
private lemma tilted_mem : tilted ∈ code B (Fin 4) 2 := by
  refine mem_code_iff.mpr ⟨(X 0 + X 1) * (1 + X 2 + X 3), ?_, fun x ↦ by simp [tilted]⟩
  apply (totalDegree_mul ..).trans
  have a : (X 0 + X 1 : MvPolynomial (Fin 4) B).totalDegree ≤ 1 :=
    (totalDegree_add ..).trans (by simp)
  have b : (1 + X 2 : MvPolynomial (Fin 4) B).totalDegree ≤ 1 :=
    (totalDegree_add ..).trans (by simp)
  exact add_le_add a ((totalDegree_add ..).trans (max_le b (by simp)))
private lemma heavy_mem : heavy ∈ code B (Fin 4) 2 := by
  refine mem_code_iff.mpr ⟨X 0 * X 1 + X 2 * X 3, ?_, fun x ↦ by simp [heavy]⟩
  exact (totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans (by simp))
    ((totalDegree_mul ..).trans (by simp)))

-- The four points have unequal first bits and equal last bits. No coordinate-axis
-- direction is a period: this really is a non-coordinate affine plane not through zero.
example : tilted 0 = 0 ∧ hammingNorm tilted = 4 ∧
    ∀ i : Fin 4, ∃ x : W, tilted (x + Pi.single i 1) ≠ tilted x := by decide
example : ∃ a : W, ∃ D : Submodule B W, finrank B D = 2 ∧ tilted = indicator a D :=
  (classify (by decide : 2 ≤ 4) tilted).mp ⟨tilted_mem, by decide⟩

-- The other quadratic has weight six, not four. The stated translation gives overlap
-- but neither invariance nor disjointness, which cannot occur for a minimum word.
private def step : W := ![1, 0, 0, 0]
example : heavy ∈ code B (Fin 4) 2 ∧ hammingNorm heavy = 6 ∧
    ¬(∀ x, heavy (x + step) = heavy x) ∧
      ¬Disjoint (supp heavy) (supp fun x ↦ heavy (x + step)) := ⟨heavy_mem, by decide⟩
example : ¬∃ a : W, ∃ D : Submodule B W, finrank B D = 2 ∧ heavy = indicator a D := by
  rintro h; have wt := ((classify (by decide : 2 ≤ 4) heavy).mpr h).2
  exact (by decide : hammingNorm heavy ≠ 2 ^ (4 - 2)) wt

-- The tilted word cannot have an affine-linear evaluation representative either.
example : tilted ∉ code B (Fin 4) 1 := by
  obtain ⟨a, D, rank, eq⟩ := (classify (by decide : 2 ≤ 4) tilted).mp ⟨tilted_mem, by decide⟩
  rw [eq]; exact (least_order (by decide : 1 + 1 ≤ 4) a D rank).2
