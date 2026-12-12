/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.MaximalDiscreteCoupling
import Mathlib.Probability.Distributions.Geometric

/-! # Attainment for a law with infinite support -/

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.TotalVariationCoupling
open scoped ENNReal

private noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable abbrev geom := (geometricMeasure half).toPMF

-- The best coupling of a geometric sample with the fixed output 0 disagrees with
-- probability 1/2. This is an attained minimum on ℕ, not just an infimum.
example : IsLeast {v | ∃ r : PMF (ℕ × ℕ), IsCoupling geom (PMF.pure 0) r ∧
      r.toOuterMeasure {z | z.1 ≠ z.2} = v} (ENNReal.ofReal (1 / 2)) := by
  classical
  have h := (maximal_discrete_coupling geom (PMF.pure 0)).1
  have hsum : (∑' k, (geom k - PMF.pure 0 k)) = geom.toOuterMeasure ({0}ᶜ) := by
    rw [PMF.toOuterMeasure_apply]; apply tsum_congr; intro k
    by_cases hk : k = 0
    · subst k; simp [PMF.pure_apply, tsub_eq_zero_of_le (geom.coe_le_one 0)]
    · simp [PMF.pure_apply, hk]
  have hhalf : half ≠ 0 := by
    intro he; have := congrArg Subtype.val he; norm_num [half] at this
  rw [hsum, ← geom.toMeasure_apply_eq_toOuterMeasure, Measure.toPMF_toMeasure,
    prob_compl_eq_one_sub (measurableSet_singleton 0), geometricMeasure_singleton hhalf] at h
  convert h using 1
  simp only [pow_zero, one_mul, half]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  norm_num

-- No assumption of a positive residual mass is needed: identical infinite laws attain zero.
example : ∃ r : PMF (ℕ × ℕ), IsCoupling geom geom r ∧ r.toOuterMeasure {z | z.1 ≠ z.2} = 0 := by
  simpa using (maximal_discrete_coupling geom geom).1.1

-- Disjoint point masses need the full unit budget. The singleton event witnesses necessity.
example (ε : ℝ≥0∞) : CoupledWithin (PMF.pure false) (PMF.pure true) ε ↔ 1 ≤ ε := by
  rw [(maximal_discrete_coupling (PMF.pure false) (PMF.pure true)).2.2.1 ε]
  constructor
  · intro h; simpa [PMF.toOuterMeasure_pure_apply] using h {false}
  · intro h s
    classical
    simp only [PMF.toOuterMeasure_pure_apply]
    split_ifs <;> simp_all
