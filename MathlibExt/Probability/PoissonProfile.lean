/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evaluating the Poisson profile for random transpositions

The limiting expression involves two countable distributions. A single crossing reduces
its evaluation to a finite sum. At and after the center of the window only two atoms
are needed. These calculations do not assert convergence of the walk.

## References

* [L. Teyssier, *Limit profile for random transpositions* (Theorem 1.1)][teyssier2020profile].
-/

@[expose] public section

namespace MathlibExt.Probability.PoissonProfile

open ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

private theorem mass (a : ℝ≥0) : HasSum (fun k : ℕ => (poissonMeasure a).real {k}) 1 := by
  have h : (∑' k : ℕ, poissonMeasure a {k}) = 1 := by
    have univ : (⋃ k : ℕ, ({k} : Set ℕ)) = Set.univ := by ext k; simp
    rw [← measure_iUnion (fun i j hij => Set.disjoint_singleton.mpr hij)
      (fun k => measurableSet_singleton k), univ, measure_univ]
  have ht := ENNReal.hasSum_toReal (f := fun k : ℕ => poissonMeasure a {k})
    (by rw [h]; exact ENNReal.one_ne_top)
  rw [← ENNReal.tsum_toReal_eq (fun k => measure_ne_top (poissonMeasure a) {k}), h,
    ENNReal.toReal_one] at ht
  exact ht

private theorem crossing_sum (f : ℕ → ℝ) (hf : HasSum f 0) (m : ℕ)
    (lo : ∀ k < m, f k ≤ 0) (hi : ∀ k ≥ m, 0 ≤ f k) :
    (1 / 2 : ℝ) * ∑' k, |f k| = ∑ k ∈ Finset.range m, -f k := by
  have split := hf.summable.sum_add_tsum_nat_add m
  rw [hf.tsum_eq] at split
  rw [← hf.summable.abs.sum_add_tsum_nat_add m]
  have left : ∑ k ∈ Finset.range m, |f k| = ∑ k ∈ Finset.range m, -f k := by
    exact Finset.sum_congr rfl fun k hk => abs_of_nonpos (lo k (Finset.mem_range.mp hk))
  have right : (fun k => |f (k + m)|) = fun k => f (k + m) :=
    funext fun k => abs_of_nonneg (hi _ (Nat.le_add_left _ _))
  rw [left, right, Finset.sum_neg_distrib]
  linarith only [split]

private theorem at_crossing {a : ℝ≥0} (ha : 1 < (a : ℝ)) (k : ℕ) :
    (poissonMeasure a).real {k} ≤ (poissonMeasure 1).real {k} ↔
      (k : ℝ) * Real.log a ≤ (a : ℝ) - 1 := by
  have h : 0 < (a : ℝ) := by linarith
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, NNReal.coe_one, one_pow,
    mul_one, div_le_div_iff_of_pos_right (by positivity)]
  have pow : (a : ℝ) ^ k = Real.exp (k * Real.log a) := by
    rw [Real.exp_nat_mul, Real.exp_log h]
  rw [pow, ← Real.exp_add, Real.exp_le_exp]
  constructor <;> intro h' <;> linarith

private theorem finite_profile {a : ℝ≥0} (ha : 1 < (a : ℝ)) (m : ℕ)
    (lo : ∀ k : ℕ, k < m → (k : ℝ) * Real.log a ≤ (a : ℝ) - 1)
    (hi : ∀ k : ℕ, m ≤ k → (a : ℝ) - 1 ≤ (k : ℝ) * Real.log a) :
    (1 / 2 : ℝ) * ∑' k : ℕ, |(poissonMeasure a).real {k} - (poissonMeasure 1).real {k}| =
      ∑ k ∈ Finset.range m, ((poissonMeasure 1).real {k} - (poissonMeasure a).real {k}) := by
  have h := (mass a).sub (mass 1)
  rw [sub_self] at h
  have rev (k : ℕ) (hk : m ≤ k) : (poissonMeasure 1).real {k} ≤ (poissonMeasure a).real {k} := by
    have hp : 0 < (a : ℝ) := by linarith
    rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, NNReal.coe_one, one_pow,
      mul_one, div_le_div_iff_of_pos_right (by positivity)]
    have pow : (a : ℝ) ^ k = Real.exp (k * Real.log a) := by
      rw [Real.exp_nat_mul, Real.exp_log hp]
    rw [pow, ← Real.exp_add, Real.exp_le_exp]
    linarith only [hi k hk]
  simpa only [Pi.sub_apply, neg_sub] using crossing_sum _ h m
    (fun k hk => sub_nonpos.mpr ((at_crossing ha k).mpr (lo k hk)))
    (fun k hk => sub_nonneg.mpr (rev k hk))

/-- For any Poisson mean `a > 1`, its total variation distance from the unit Poisson law
is the difference of the two CDFs at the integer part of `(a - 1) / log a`. This finite
formula is derived here for the limiting expression, including ties at the crossing.

Source: [L. Teyssier, *Limit profile for random transpositions*
(Theorem 1.1)][teyssier2020profile]. -/
theorem poisson_tv_finite (a : ℝ≥0) (ha : 1 < (a : ℝ)) :
    (1 / 2 : ℝ) * ∑' k : ℕ, |(poissonMeasure a).real {k} - (poissonMeasure 1).real {k}| =
      ∑ k ∈ Finset.range (⌊((a : ℝ) - 1) / Real.log a⌋₊ + 1),
        ((poissonMeasure 1).real {k} - (poissonMeasure a).real {k}) := by
  have hp := Real.log_pos ha
  refine finite_profile ha _ ?_ ?_
  · intro k hk
    apply (le_div_iff₀ hp).mp
    exact (Nat.cast_le.mpr (Nat.le_of_lt_succ hk)).trans
      (Nat.floor_le (div_nonneg (sub_nonneg.mpr ha.le) hp.le))
  · intro k hk
    apply (div_le_iff₀ hp).mp
    exact (Nat.floor_lt (div_nonneg (sub_nonneg.mpr ha.le) hp.le)).mp hk |>.le

/-- For nonnegative window offset `c`, the limiting Poisson distance equals the deficit
at zero and one alone, evaluated here in closed form. This concerns the proposed limit,
not the finite-time walk or its convergence.

Source: [L. Teyssier, *Limit profile for random transpositions*
(Theorem 1.1)][teyssier2020profile]. -/
theorem profile_nonneg_offset (c : ℝ) (hc : 0 ≤ c) :
    (1 / 2 : ℝ) * ∑' k : ℕ,
      |(poissonMeasure (Real.toNNReal (1 + Real.exp (-2 * c)))).real {k} -
        (poissonMeasure 1).real {k}| =
      2 * Real.exp (-1) - (2 + Real.exp (-2 * c)) * Real.exp (-(1 + Real.exp (-2 * c))) := by
  let a := Real.toNNReal (1 + Real.exp (-2 * c))
  have ha : (a : ℝ) = 1 + Real.exp (-2 * c) := Real.coe_toNNReal _ (by positivity)
  have h1 : 1 < (a : ℝ) := by rw [ha]; exact lt_add_of_pos_right _ (Real.exp_pos _)
  have h2 : (a : ℝ) ≤ 2 := by
    rw [ha]
    linarith [Real.exp_le_one_iff.mpr (show -2 * c ≤ 0 by linarith)]
  have h0 : 0 < (a : ℝ) := by linarith
  have hlo (k : ℕ) (hk : k < 2) : (k : ℝ) * Real.log a ≤ (a : ℝ) - 1 := by
    have hk' : (k : ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
    exact (mul_le_of_le_one_left (Real.log_pos h1).le hk').trans (Real.log_le_sub_one_of_pos h0)
  have hhi (k : ℕ) (hk : 2 ≤ k) : (a : ℝ) - 1 ≤ (k : ℝ) * Real.log a := by
    have le : (a : ℝ) - 1 ≤ (a : ℝ) * Real.log a := by
      have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h0) h0.le
      rwa [mul_sub, mul_one, mul_inv_cancel₀ h0.ne'] at h
    exact le.trans (mul_le_mul_of_nonneg_right (h2.trans (by exact_mod_cast hk))
      (Real.log_pos h1).le)
  rw [finite_profile h1 2 hlo hhi]
  norm_num [Finset.sum_range_succ, poissonMeasure_real_singleton, ha]
  ring

end MathlibExt.Probability.PoissonProfile
