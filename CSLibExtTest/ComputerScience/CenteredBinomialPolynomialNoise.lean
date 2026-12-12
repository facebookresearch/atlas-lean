/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.CenteredBinomialPolynomialNoise

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Basic.ENNReal.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Tests for the union bound for centered-binomial polynomial noise

Concrete instances of `centeredBinomial_polynomial_noise_tail` on finite product spaces
with independent `centeredBinomial 2` coordinates: the single-coefficient tail evaluated
to `1 / 8`, the union bound by itself and the combined tail bound on a non-degenerate
`2 × 3` array, the almost-sure coefficient bound derived from the two almost-sure
conclusions, and the empty-array case where the bad event has probability zero.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Cslib.Crypto.PublicKey.Lattice

namespace CSLibExtTest.ComputerScience.CenteredBinomialPolynomialNoise

/-- Test space: all `2 × 3` integer arrays. -/
abbrev TestSpace : Type := (Fin 2 × Fin 3) → ℤ

/-- Test measure: independent `centeredBinomial 2` coordinates. -/
noncomputable abbrev testMeasure : Measure TestSpace :=
  Measure.pi fun _ => (centeredBinomial 2).toMeasure

/-- Test coefficients: the array entries themselves. -/
abbrev testCoeffs : TestSpace → Fin 2 → Fin 3 → ℤ := fun ω i j => ω (i, j)

/-- The test coordinates are independent. -/
theorem test_indep :
    iIndepFun (fun ij : Fin 2 × Fin 3 => fun ω => testCoeffs ω ij.1 ij.2) testMeasure := by
  exact iIndepFun_pi (X := fun _ => id)
    (μ := fun _ => (centeredBinomial 2).toMeasure) (fun i => aemeasurable_id)

/-- Each test coordinate has law `centeredBinomial 2`. -/
theorem test_law (i : Fin 2) (j : Fin 3) :
    HasLaw (fun ω => testCoeffs ω i j) (centeredBinomial 2).toMeasure testMeasure := by
  exact (measurePreserving_eval
    (μ := fun _ => (centeredBinomial 2).toMeasure) (i, j)).hasLaw

/-- The single-coefficient tail past `1` for `η = 2` is `1 / 8`: only `±2` contribute. -/
theorem tail_centeredBinomial_two_one :
    (centeredBinomial 2).toMeasure {z : ℤ | (1 : ℝ) < |(z : ℝ)|} = 1 / 8 := by
  have h2 : centeredBinomial 2 2 = (2 : ℝ≥0∞)⁻¹ ^ 4 := by
    have h1 : (-((2 : ℕ+) : ℤ)) ≤ (2 : ℤ) := by decide
    have hh2 : ((2 : ℤ) + ((2 : ℕ+) : ℤ)).toNat = 4 := by decide
    have h3 : Nat.choose (2 * ((2 : ℕ+) : ℕ)) 4 = 1 := by decide
    have h4 : 2 * ((2 : ℕ+) : ℕ) = 4 := by decide
    rw [centeredBinomial_apply, ite_eq_left h1, hh2, h3, h4]
    simp
  have hm2 : centeredBinomial 2 (-2) = (2 : ℝ≥0∞)⁻¹ ^ 4 := by
    have h1 : (-((2 : ℕ+) : ℤ)) ≤ (-2 : ℤ) := by decide
    have hh2 : ((-2 : ℤ) + ((2 : ℕ+) : ℤ)).toNat = 0 := by decide
    have h3 : Nat.choose (2 * ((2 : ℕ+) : ℕ)) 0 = 1 := by decide
    have h4 : 2 * ((2 : ℕ+) : ℕ) = 4 := by decide
    rw [centeredBinomial_apply, ite_eq_left h1, hh2, h3, h4]
    simp
  have hmem2 : (2 : ℤ) ∈ {z : ℤ | (1 : ℝ) < |(z : ℝ)|} := by norm_num
  have hmemm2 : (-2 : ℤ) ∈ {z : ℤ | (1 : ℝ) < |(z : ℝ)|} := by norm_num
  have hside : ∀ x : ℤ, x ∉ ({-2, 2} : Finset ℤ) →
      {z : ℤ | (1 : ℝ) < |(z : ℝ)|}.indicator (centeredBinomial 2) x = 0 := by
    intro x hx
    by_cases hmem : x ∈ {z : ℤ | (1 : ℝ) < |(z : ℝ)|}
    · rw [Set.indicator_of_mem hmem]
      have hnsup : x ∉ (centeredBinomial 2).support := by
        rw [support_centeredBinomial 2]
        intro hcon
        rw [Set.mem_Icc] at hcon
        obtain ⟨lo, hi⟩ := hcon
        have habs : (1 : ℤ) < |x| := by
          have h := hmem
          simp only [Set.mem_ofPred_eq] at h
          rw [← Int.cast_abs] at h
          exact_mod_cast h
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        have h2coe : ((2 : ℕ+) : ℤ) = 2 := rfl
        rw [h2coe] at lo hi
        by_cases hx0 : 0 ≤ x
        · rw [abs_of_nonneg hx0] at habs
          omega
        · rw [abs_of_neg (lt_of_not_ge hx0)] at habs
          omega
      exact not_not.mp (mt ((centeredBinomial 2).mem_support_iff x).mpr hnsup)
    · exact Set.indicator_of_notMem hmem _
  rw [(centeredBinomial 2).toMeasure_apply MeasurableSet.of_discrete,
    tsum_eq_sum (s := ({-2, 2} : Finset ℤ)) hside,
    Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({2} : Finset ℤ)),
    Finset.sum_singleton,
    Set.indicator_of_mem hmemm2, Set.indicator_of_mem hmem2, hm2, h2]
  have hfin1 : (2 : ℝ≥0∞)⁻¹ ^ 4 + (2 : ℝ≥0∞)⁻¹ ^ 4 ≠ ⊤ := by simp
  have hfin2 : (1 / 8 : ℝ≥0∞) ≠ ⊤ := by simp
  rw [← ENNReal.toReal_eq_toReal_iff' hfin1 hfin2]
  rw [ENNReal.toReal_add (by simp) (by simp)]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat]
  norm_num

/-- Union bound by itself on the `2 × 3` instance: the first conjunct alone. -/
theorem noise_tail_union_bound :
    testMeasure {ω | ∃ (i : Fin 2) (j : Fin 3),
        (1 : ℝ) < |((((ω (i, j)) : ZMod 5).valMinAbs : ℝ))|} ≤
      6 * (centeredBinomial 2).toMeasure {z : ℤ | (1 : ℝ) < |(z : ℝ)|} := by
  obtain ⟨h1, -, -, -⟩ := centeredBinomial_polynomial_noise_tail testMeasure 2 testCoeffs
    test_indep test_law (by decide : 2 * ((2 : ℕ+) : ℕ) < 5) 1 (by norm_num : (0 : ℝ) ≤ 1)
    (q := 5)
  have h23 : ((2 : ℕ) : ℝ≥0∞) * ((3 : ℕ) : ℝ≥0∞) = 6 := by
    rw [← Nat.cast_mul]
    norm_num
  calc testMeasure {ω | ∃ (i : Fin 2) (j : Fin 3),
          (1 : ℝ) < |((((ω (i, j)) : ZMod 5).valMinAbs : ℝ))|}
      ≤ ((2 : ℕ) : ℝ≥0∞) * ((3 : ℕ) : ℝ≥0∞) *
          (centeredBinomial 2).toMeasure {z : ℤ | (1 : ℝ) < |(z : ℝ)|} := h1
    _ = 6 * (centeredBinomial 2).toMeasure {z : ℤ | (1 : ℝ) < |(z : ℝ)|} := by
        rw [h23]

/-- The `2 × 3` bad event has probability at most `3 / 4`: the union bound with the
evaluated `1 / 8` tail. -/
theorem noise_tail_le_three_quarters :
    testMeasure {ω | ∃ (i : Fin 2) (j : Fin 3),
        (1 : ℝ) < |((((ω (i, j)) : ZMod 5).valMinAbs : ℝ))|} ≤ 3 / 4 := by
  have hub := noise_tail_union_bound
  rw [tail_centeredBinomial_two_one] at hub
  have h68 : (6 : ℝ≥0∞) * (1 / 8) = 3 / 4 := by
    have hfin1 : (6 : ℝ≥0∞) * (1 / 8) ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) (ENNReal.div_ne_top (by simp) (by simp))
    have hfin2 : (3 / 4 : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.div_ne_top (by simp) (by simp)
    rw [← ENNReal.toReal_eq_toReal_iff' hfin1 hfin2]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat]
    norm_num
  rwa [h68] at hub

/-- Combined tail bound on the `2 × 3` instance: both inequalities at once. -/
theorem noise_tail_concrete :
    testMeasure {ω | ∃ (i : Fin 2) (j : Fin 3),
        (1 : ℝ) < |((((ω (i, j)) : ZMod 5).valMinAbs : ℝ))|} ≤
      ENNReal.ofReal (2 * ((2 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) *
        Real.exp (-((1 : ℝ) ^ 2) / ((2 : ℕ+) : ℝ))) := by
  obtain ⟨h1, h2, -, -⟩ := centeredBinomial_polynomial_noise_tail testMeasure 2 testCoeffs
    test_indep test_law (by decide : 2 * ((2 : ℕ+) : ℕ) < 5) 1 (by norm_num : (0 : ℝ) ≤ 1)
    (q := 5)
  exact h1.trans h2

/-- Almost surely, every centered test coefficient lies in `[-2, 2]`. -/
theorem coeffs_bounded_ae :
    ∀ᵐ ω ∂testMeasure, ∀ (i : Fin 2) (j : Fin 3),
      ((((ω (i, j)) : ZMod 5).valMinAbs : ℤ)) ∈ Set.Icc (-2) 2 := by
  obtain ⟨-, -, h3, h4⟩ := centeredBinomial_polynomial_noise_tail testMeasure 2 testCoeffs
    test_indep test_law (by decide : 2 * ((2 : ℕ+) : ℕ) < 5) 1 (by norm_num : (0 : ℝ) ≤ 1)
    (q := 5)
  filter_upwards [h3, h4] with ω h3ω h4ω
  intro i j
  have hval : ((((ω (i, j)) : ZMod 5).valMinAbs : ℤ)) = ω (i, j) := h3ω i j
  have hbdd : |(((((((ω (i, j)) : ZMod 5).valMinAbs : ℤ))) : ℝ))| ≤ ((2 : ℕ+) : ℝ) :=
    h4ω i j
  rw [hval] at hbdd ⊢
  rw [Set.mem_Icc]
  rw [abs_le] at hbdd
  constructor
  · exact_mod_cast hbdd.1
  · exact_mod_cast hbdd.2

/-- Empty-array test space: there is a unique empty array. -/
abbrev TestSpace0 : Type := (Fin 0 × Fin 3) → ℤ

/-- Empty-array test measure. -/
noncomputable abbrev testMeasure0 : Measure TestSpace0 :=
  Measure.pi fun _ => (centeredBinomial 2).toMeasure

/-- Empty-array test coefficients. -/
abbrev testCoeffs0 : TestSpace0 → Fin 0 → Fin 3 → ℤ := fun ω i j => ω (i, j)

/-- The empty-array coordinates are independent. -/
theorem test_indep0 :
    iIndepFun (fun ij : Fin 0 × Fin 3 => fun ω => testCoeffs0 ω ij.1 ij.2)
      testMeasure0 := by
  exact iIndepFun_pi (X := fun _ => id)
    (μ := fun _ => (centeredBinomial 2).toMeasure) (fun i => aemeasurable_id)

/-- Each empty-array coordinate has law `centeredBinomial 2`, vacuously. -/
theorem test_law0 : ∀ (i : Fin 0) (j : Fin 3),
    HasLaw (fun ω => testCoeffs0 ω i j) (centeredBinomial 2).toMeasure testMeasure0 :=
  fun i _ => nomatch i

/-- Tail bound on the empty array: both inequalities at once. -/
theorem noise_tail_empty_bound :
    testMeasure0 {ω | ∃ (i : Fin 0) (j : Fin 3),
        (1 : ℝ) < |((((ω (i, j)) : ZMod 5).valMinAbs : ℝ))|} ≤
      ENNReal.ofReal (2 * ((0 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) *
        Real.exp (-((1 : ℝ) ^ 2) / ((2 : ℕ+) : ℝ))) := by
  obtain ⟨h1, h2, -, -⟩ := centeredBinomial_polynomial_noise_tail testMeasure0 2 testCoeffs0
    test_indep0 test_law0 (by decide : 2 * ((2 : ℕ+) : ℕ) < 5) 1 (by norm_num : (0 : ℝ) ≤ 1)
    (q := 5)
  exact h1.trans h2

/-- On the empty array the bad event is empty, so its probability is zero. -/
theorem noise_tail_empty_eq_zero :
    testMeasure0 {ω | ∃ (i : Fin 0) (j : Fin 3),
        (1 : ℝ) < |((((ω (i, j)) : ZMod 5).valMinAbs : ℝ))|} = 0 := by
  have hempty : {ω : TestSpace0 | ∃ (i : Fin 0) (j : Fin 3),
        (1 : ℝ) < |((((ω (i, j)) : ZMod 5).valMinAbs : ℝ))|} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]
    constructor
    · rintro ⟨i, _, -⟩
      exact nomatch i
    · intro h
      exact False.elim h
  rw [hempty]
  exact measure_empty

end CSLibExtTest.ComputerScience.CenteredBinomialPolynomialNoise
