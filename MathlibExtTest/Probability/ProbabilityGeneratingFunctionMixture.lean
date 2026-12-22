/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ProbabilityGeneratingFunctionMixture
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Probability generating function mixture examples -/

open MathlibExt.Probability MeasureTheory
open scoped ENNReal NNReal

private noncomputable def zeroOneMixture (q : ℝ≥0) : Measure ℕ :=
  (q : ℝ≥0∞) • Measure.dirac 0 + ((1 - q : ℝ≥0) : ℝ≥0∞) • Measure.dirac 1

private theorem pgf_zeroOneMixture (q : ℝ≥0) (hq : q ≤ 1) {s : ℝ} (hs : |s| ≤ 1) :
    pgf id (zeroOneMixture q) s = (q : ℝ) + (1 - (q : ℝ)) * s := by
  rw [zeroOneMixture, pgf_convexMixture (μ := Measure.dirac 0) (ν := Measure.dirac 1)
    (X := (id : ℕ → ℕ)) measurable_id hs q hq]
  simp [pgf_def, integral_dirac]

-- The constant term is the mass at zero, and both ends of the real convergence interval work.
example (q : ℝ≥0) (hq : q ≤ 1) :
    pgf id (zeroOneMixture q) 0 = (q : ℝ) ∧
    pgf id (zeroOneMixture q) 1 = 1 ∧
    pgf id (zeroOneMixture q) (-1) = 2 * (q : ℝ) - 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using pgf_zeroOneMixture q hq (s := 0) (by norm_num)
  · rw [pgf_zeroOneMixture q hq (s := 1) (by norm_num)]
    ring
  · rw [pgf_zeroOneMixture q hq (s := -1) (by norm_num)]
    ring

-- Three components with non-normalized weights exercise the finite-sum law separately.
example {s : ℝ} (hs : |s| ≤ 1) :
    pgf id (∑ n ∈ Finset.range 3, ((2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac n) s =
      2 * (1 + s + s ^ 2) := by
  rw [pgf_finsetSum_smul_measure (Finset.range 3) (fun n => Measure.dirac n)
    (fun _ => (2 : ℝ≥0)) (X := (id : ℕ → ℕ)) measurable_id hs]
  simp only [pgf_def, integral_dirac, id_eq, Finset.sum_range_succ, Finset.sum_range_zero,
    pow_zero, pow_one, zero_add]
  norm_num <;> ring

-- Applying the finite-sum theorem to no components gives the zero generating function.
example {s : ℝ} (hs : |s| ≤ 1) :
    pgf id (∑ n ∈ (∅ : Finset ℕ), ((1 : ℝ≥0) : ℝ≥0∞) • Measure.dirac n) s = 0 := by
  rw [pgf_finsetSum_smul_measure ∅ (fun n : ℕ => Measure.dirac n)
    (fun _ => (1 : ℝ≥0)) (X := (id : ℕ → ℕ)) measurable_id hs, Finset.sum_empty]

private def sparseAtoms : Fin 3 → ℕ := ![0, 1, 2]
private def sparseWeights : Fin 3 → ℝ≥0 := ![0, 2, 3]

private noncomputable def sparseMixture : Measure ℕ :=
  ∑ i, (sparseWeights i : ℝ≥0∞) • Measure.dirac (sparseAtoms i)

private theorem pgf_sparseMixture {s : ℝ} (hs : |s| ≤ 1) :
    pgf id sparseMixture s = 2 * s + 3 * s ^ 2 := by
  rw [sparseMixture, pgf_finsetSum_smul_measure Finset.univ
    (fun i => Measure.dirac (sparseAtoms i)) sparseWeights (X := (id : ℕ → ℕ)) measurable_id hs]
  norm_num [pgf_def, integral_dirac, Fin.sum_univ_three, sparseAtoms, sparseWeights] <;> ring

-- The zero-weight atom contributes nothing. Check both endpoints and the interior at 1/2.
example : pgf id sparseMixture (-1) = 1 ∧ pgf id sparseMixture 1 = 5 ∧
    pgf id sparseMixture (1 / 2) = 7 / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pgf_sparseMixture (s := -1) (by norm_num)] <;> norm_num
  · rw [pgf_sparseMixture (s := 1) (by norm_num)] <;> norm_num
  · rw [pgf_sparseMixture (s := 1 / 2) (by norm_num)] <;> norm_num
