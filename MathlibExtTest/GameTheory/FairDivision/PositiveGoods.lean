/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.PositiveGoods
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Three goods and two agents

One owner gets good 1 and the other gets goods 0 and 2. Varying only the common values
separates three fairness implications on exactly the same complete allocation.
-/

@[expose] public section

namespace MathlibExtTest.GameTheory.FairDivision.PositiveGoods

open MathlibExt.GameTheory.FairDivision.Indivisible

/-- The singleton owner takes good 1. -/
def split : Fin 3 → Fin 2 := fun g => if g = 1 then 0 else 1

private theorem singletonBundle : bundle split 0 = {1} := by decide
private theorem doubleBundle : bundle split 1 = {0, 2} := by decide

/-- Both agents give the first good value three. -/
def heavy (_ : Fin 2) (g : Fin 3) : ℝ := if g = 0 then 3 else 1

/-- Both agents give each good value one. -/
def unitWeight (_ : Fin 2) (_ : Fin 3) : ℝ := 1

/-- The last good is worth nothing; the middle good is worth one. -/
def withZero (_ : Fin 2) (g : Fin 3) : ℝ := if g = 0 then 3 else if g = 1 then 1 else 0

/-- The singleton is worth one. Removing good 0 leaves one, but removing good 2 leaves three. -/
theorem heavy_removals : value heavy split 0 = 1 ∧
    bundleValue heavy 0 ((bundle split 1).erase 0) = 1 ∧
    bundleValue heavy 0 ((bundle split 1).erase 2) = 3 := by
  norm_num [value, singletonBundle, doubleBundle, bundleValue, heavy]

/-- With common values `(3,1,1)` this allocation is EF1, not EFX. -/
theorem heavy_isEF1_not_isEFX : IsEF1 heavy split ∧ ¬ IsEFX heavy split := by
  constructor
  · intro i j _
    fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one]
    · refine ⟨1, by rw [singletonBundle]; decide, ?_⟩
      fin_cases i <;> norm_num [value, singletonBundle, doubleBundle, bundleValue, heavy]
    · refine ⟨0, by rw [doubleBundle]; decide, ?_⟩
      fin_cases i <;> norm_num [value, singletonBundle, doubleBundle, bundleValue, heavy]
  · intro h
    have hn := h 0 1 2 (by rw [doubleBundle]; decide)
    rw [heavy_removals.2.2, heavy_removals.1] at hn
    norm_num at hn

/-- With unit values the split is EFX, yet the singleton owner envies and lacks half the total. -/
theorem units_isEFX_not_isEF_not_isProportional : IsEFX unitWeight split ∧
    ¬ IsEF unitWeight split ∧ ¬ IsProportional unitWeight split := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j g hg
    fin_cases i <;> fin_cases j <;> fin_cases g <;>
      norm_num [value, singletonBundle, doubleBundle, bundleValue, unitWeight] at *
  · intro h
    have hn := h 0 1
    norm_num [value, singletonBundle, doubleBundle, bundleValue, unitWeight] at hn
  · intro h
    have hn := h 0
    norm_num [value, singletonBundle, bundleValue, unitWeight, Fin.sum_univ_succ] at hn

/-- Removing every positive good suffices, but removing the zero-valued good does not. -/
theorem zero_isEFXPositive_not_isEFX : IsEFXPositive withZero split ∧ ¬ IsEFX withZero split := by
  constructor
  · intro i j g hg hp
    fin_cases i <;> fin_cases j <;> fin_cases g <;>
      norm_num [value, singletonBundle, doubleBundle, bundleValue, withZero] at *
  · intro h
    have hn := h 0 1 2 (by rw [doubleBundle]; decide)
    norm_num [value, singletonBundle, doubleBundle, bundleValue, withZero] at hn

/-- An empty target does not require removing an item. -/
theorem empty_isEFXPositive : IsEFXPositive (fun (_ : Fin 2) (_ : Fin 0) => (1 : ℝ))
    (fun g => g.elim0) := fun _ _ g => g.elim0

end MathlibExtTest.GameTheory.FairDivision.PositiveGoods
