/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.PhasedDeNovoMutations

/-! # Tests for the paternal fraction of phased de novo mutations -/

open MeasureTheory ProbabilityTheory
open Domains.Biology.StatisticalGenetics.PhasedDeNovoMutations
open scoped NNReal unitInterval

namespace DomainsTest.Biology.StatisticalGenetics.PhasedDeNovoMutations

/-- The canonical trio model: the product of the paternal and the maternal joint laws, on which
the coordinates `((X_P, Y_P), (X_M, Y_M))` are the random variables. -/
noncomputable abbrev trioLaw (lamP lamM : ℝ≥0) (p : I) : Measure ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (phasingLaw lamP p).prod (phasingLaw lamM p)

-- Non-vacuity: the coordinates of the canonical trio model satisfy every hypothesis of
-- `phased_counts_poisson_cond_binomial`.
theorem trioLaw_hypotheses (lamP lamM : ℝ≥0) (p : I) :
    HasLaw (fun z : (ℕ × ℕ) × (ℕ × ℕ) => (z.1.1, z.1.2)) (phasingLaw lamP p)
        (trioLaw lamP lamM p) ∧
      HasLaw (fun z : (ℕ × ℕ) × (ℕ × ℕ) => (z.2.1, z.2.2)) (phasingLaw lamM p)
        (trioLaw lamP lamM p) ∧
      IndepFun (fun z : (ℕ × ℕ) × (ℕ × ℕ) => (z.1.1, z.1.2)) (fun z => (z.2.1, z.2.2))
        (trioLaw lamP lamM p) := by
  refine ⟨⟨measurable_fst.aemeasurable, ?_⟩, ⟨measurable_snd.aemeasurable, ?_⟩,
    indepFun_prod measurable_id measurable_id⟩
  · change (trioLaw lamP lamM p).map Prod.fst = _
    simp
  · change (trioLaw lamP lamM p).map Prod.snd = _
    simp

-- The phased paternal and maternal counts of the canonical model are independent Poisson counts.
example (lamP lamM : ℝ≥0) (p : I) :
    IndepFun (fun z : (ℕ × ℕ) × (ℕ × ℕ) => z.1.2) (fun z => z.2.2) (trioLaw lamP lamM p) ∧
      HasLaw (fun z : (ℕ × ℕ) × (ℕ × ℕ) => z.1.2)
        (poissonMeasure (unitInterval.toNNReal p * lamP)) (trioLaw lamP lamM p) ∧
      HasLaw (fun z : (ℕ × ℕ) × (ℕ × ℕ) => z.2.2)
        (poissonMeasure (unitInterval.toNNReal p * lamM)) (trioLaw lamP lamM p) := by
  obtain ⟨hP, hM, hPM⟩ := trioLaw_hypotheses lamP lamM p
  obtain ⟨hind, hYP, hYM, -, -⟩ := phased_counts_poisson_cond_binomial hP hM hPM
    (measurable_of_countable _) (measurable_of_countable _)
  exact ⟨hind, hYP, hYM⟩

-- With `λ_P = 3` and `λ_M = 1`, every total has positive probability when `p > 0`, and given two
-- phased mutations, exactly one of them is paternal with probability `Bin(2, 3/4){1} = 3/8`,
-- whatever the positive phasing probability `p`.
example (p : I) (hp : 0 < p) :
    (∀ n : ℕ, trioLaw 3 1 p {z | z.1.2 + z.2.2 = n} ≠ 0) ∧
      ((trioLaw 3 1 p)[|{z | z.1.2 + z.2.2 = 2}]).real {z | z.1.2 = 1} = 3 / 8 := by
  obtain ⟨hP, hM, hPM⟩ := trioLaw_hypotheses 3 1 p
  obtain ⟨-, -, -, hcond, hpos⟩ := phased_counts_poisson_cond_binomial hP hM hPM
    (measurable_of_countable _) (measurable_of_countable _)
  have hpos' := hpos hp (by norm_num)
  refine ⟨hpos', ?_⟩
  rw [(hcond 2 (hpos' 2)).measureReal_eq (p := (· = 1)) (measurableSet_singleton 1),
    Set.ofPred_eq_eq_singleton, binomial_real_singleton, coe_paternalShare]
  norm_num

-- The paternal share `λ_P / (λ_P + λ_M)`, and its value `0` when no mutation is expected.
example : (paternalShare 3 1 : ℝ) = 3 / 4 := by norm_num [coe_paternalShare]
example : (paternalShare 0 0 : ℝ) = 0 := by simp

-- More phased than total mutations has probability zero.
example (lam : ℝ≥0) (p : I) : phasingLaw lam p {(1, 2)} = 0 := by
  rw [phasingLaw_singleton, binomial_singleton]
  simp

-- With no mutation expected, the count and its phased part both vanish.
example (p : I) : phasingLaw 0 p {(0, 0)} = 1 := by
  rw [phasingLaw_singleton, poissonMeasure_singleton, binomial_singleton]
  simp

end DomainsTest.Biology.StatisticalGenetics.PhasedDeNovoMutations
