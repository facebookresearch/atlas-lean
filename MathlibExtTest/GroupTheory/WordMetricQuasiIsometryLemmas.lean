/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.PUnit
import MathlibExt.GroupTheory.IntWordMetric
import MathlibExt.GroupTheory.WordMetricComparison
import MathlibExt.GroupTheory.WordMetricQuasiIsometryLemmas

/-!
# Regression tests for word-metric quasi-isometry

The two-generator example extends `Group.Generators.intGenerators` of `IntWordMetric` by adding
`ofAdd 2`. The closure proof uses the same integer-power argument, and the tests use
`Group.Generators.wordLength_intGenerators` for the original metric.
-/

namespace MathlibExt.GroupTheory

open Group (Generators)
open Multiplicative

private def oneTwo : Generators (Multiplicative ℤ) Bool where
  val b := ofAdd (if b then 2 else 1)
  closure_eq_top := by
    refine eq_top_iff.mpr fun g _ => ?_
    have hg : g = ofAdd (1 : ℤ) ^ toAdd g := by
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
    rw [hg]
    refine Subgroup.zpow_mem _ (Subgroup.subset_closure ?_) _
    exact Set.mem_range.mpr ⟨false, rfl⟩

private theorem wordLength_oneTwo_ofAdd_one_le : oneTwo.wordLength (ofAdd (1 : ℤ)) ≤ 1 :=
  (oneTwo.wordLength_le_iff _).mpr ⟨[(false, true)], le_rfl, by simp [oneTwo]⟩

private theorem wordLength_oneTwo_ofAdd_two : oneTwo.wordLength (ofAdd (2 : ℤ)) = 1 := by
  apply le_antisymm
  · exact (oneTwo.wordLength_le_iff _).mpr ⟨[(true, true)], le_rfl, by simp [oneTwo]⟩
  · have h : oneTwo.wordLength (ofAdd (2 : ℤ)) ≠ 0 := by
      intro hz
      have e := oneTwo.wordLength_eq_zero_iff.mp hz
      exact (by decide : ofAdd (2 : ℤ) ≠ 1) e
    omega

-- The distance from 0 to 2 is 2 with the generator 1 and 1 with generators 1, 2.
example :
    @dist (Multiplicative ℤ) Generators.intGenerators.normedGroup.toDist 1 (ofAdd (2 : ℤ)) = 2 ∧
    @dist (Multiplicative ℤ) oneTwo.normedGroup.toDist 1 (ofAdd (2 : ℤ)) = 1 := by
  change ((Generators.intGenerators.wordLength (1⁻¹ * ofAdd (2 : ℤ)) : ℕ) : ℝ) = 2 ∧
    ((oneTwo.wordLength (1⁻¹ * ofAdd (2 : ℤ)) : ℕ) : ℝ) = 1
  norm_num [Generators.wordLength_intGenerators, wordLength_oneTwo_ofAdd_two]

-- Rewriting each of the new generators uses at most two old letters.
example (z : Multiplicative ℤ) :
    Generators.intGenerators.wordLength z ≤ 2 * oneTwo.wordLength z := by
  obtain ⟨l, hl, rfl⟩ := oneTwo.exists_isGeodesic z
  rw [show oneTwo.wordLength (oneTwo.wordProd l) = l.length from hl]
  refine Generators.intGenerators.wordLength_wordProd_le_mul oneTwo 2 (fun b => ?_) l
  cases b <;> norm_num [oneTwo, Generators.wordLength_intGenerators]

private theorem wordLength_oneTwo_ofAdd_natCast_le (n : ℕ) :
    oneTwo.wordLength (ofAdd (n : ℤ)) ≤ n := by
  induction n with
  | zero => exact le_of_eq oneTwo.wordLength_one
  | succ n ih =>
    have h : ofAdd (n.succ : ℤ) = ofAdd (n : ℤ) * ofAdd (1 : ℤ) := by
      rw [← ofAdd_add, Int.natCast_succ]
    rw [h]
    exact (oneTwo.wordLength_mul_le _ _).trans (Nat.add_le_add ih wordLength_oneTwo_ofAdd_one_le)

-- Conversely the added generator cannot make any distance larger.
example (z : ℤ) : oneTwo.wordLength (ofAdd z) ≤ Generators.intGenerators.wordLength (ofAdd z) := by
  rw [Generators.wordLength_intGenerators]
  rcases Int.natAbs_eq z with h | h
  · rw [show ofAdd z = ofAdd (z.natAbs : ℤ) from congrArg ofAdd h]
    exact wordLength_oneTwo_ofAdd_natCast_le z.natAbs
  · rw [show ofAdd z = ofAdd (- (z.natAbs : ℤ)) from congrArg ofAdd h, ofAdd_neg,
      Generators.wordLength_inv]
    exact wordLength_oneTwo_ofAdd_natCast_le z.natAbs

-- With no generators, the trivial group still has a word metric and gives a positive example.
private def noGenerators : Generators PUnit.{1} (Fin 0) :=
  ⟨Fin.elim0, Subsingleton.elim _ _⟩

example :
    @WordMetricQuasiIsometricTo PUnit.{1} PUnit.{1} _
      noGenerators.normedGroup.toPseudoMetricSpace := by
  let _ := noGenerators.normedGroup.toPseudoMetricSpace
  exact (wordMetricQuasiIsometricTo_iff_of_generators noGenerators).mpr
    (@Metric.QuasiIsometric.refl PUnit.{1} noGenerators.normedGroup.toPseudoMetricSpace)

-- A group-to-space client passes from the old metric to the two-generator source metric.
example {X : Type*} [PseudoMetricSpace X]
    (h : @Metric.QuasiIsometric (Multiplicative ℤ) X
      Generators.intGenerators.normedGroup.toPseudoMetricSpace _) :
    @Metric.QuasiIsometric (Multiplicative ℤ) X oneTwo.normedGroup.toPseudoMetricSpace _ :=
  (wordMetricQuasiIsometricTo_iff_of_generators oneTwo).mp
    ((wordMetricQuasiIsometricTo_iff_of_generators Generators.intGenerators).mpr h)

-- A two-group client obtains quasi-isometry for all pairs from one chosen target word metric.
example (n m : ℕ) (P : Generators (Multiplicative ℤ) (Fin n))
    (Q : Generators (Multiplicative ℤ) (Fin m)) :
    @Metric.QuasiIsometric (Multiplicative ℤ) (Multiplicative ℤ)
      P.normedGroup.toPseudoMetricSpace Q.normedGroup.toPseudoMetricSpace := by
  let _ := oneTwo.fg
  let _ := oneTwo.normedGroup.toPseudoMetricSpace
  have h : @WordMetricQuasiIsometricTo (Multiplicative ℤ) (Multiplicative ℤ) _
      oneTwo.normedGroup.toPseudoMetricSpace :=
    (wordMetricQuasiIsometricTo_iff_of_generators oneTwo).mpr
      (@Metric.QuasiIsometric.refl (Multiplicative ℤ) oneTwo.normedGroup.toPseudoMetricSpace)
  exact (wordMetricQuasiIsometricTo_iff_forall_generators oneTwo).mp h n m P Q

-- The existential characterization does not need a finite-generation instance for G.
example {G H : Type*} [Group G] [Group H] (Q : Generators H (Fin 1))
    (h : @WordMetricQuasiIsometricTo G H _ Q.normedGroup.toPseudoMetricSpace) :
    ∃ (n m : ℕ) (P : Generators G (Fin n)) (R : Generators H (Fin m)),
      @Metric.QuasiIsometric G H P.normedGroup.toPseudoMetricSpace
        R.normedGroup.toPseudoMetricSpace :=
  (wordMetricQuasiIsometricTo_iff_exists_generators Q).mp h

end MathlibExt.GroupTheory
