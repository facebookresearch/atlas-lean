/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Products `∏ (1 - a_{N,i})` with vanishing maxima

Let `a N i ∈ [0, 1/2]` for `i ≤ N` with `max_i a N i → 0` and `∑_i a N i → L`. Then
`∏_i (1 - a N i) → exp (-L)` (the Poisson-limit product lemma).

## Main declarations

* `Real.tendsto_prod_one_sub_of_tendsto_iSup_of_tendsto_sum`
-/

@[expose] public section

open Filter BigOperators Real Finset
open scoped Topology

namespace Real

/-- If `0 ≤ a N i ≤ 1/2`, `⨆ i, a N i → 0` and `∑ i, a N i → L`, then `∏ i, (1 - a N i) → exp (-L)`. -/
theorem tendsto_prod_one_sub_of_tendsto_iSup_of_tendsto_sum
    (a : (N : ℕ) → Fin (N + 1) → ℝ)
    (L : ℝ)
    (ha_nonneg : ∀ N i, 0 ≤ a N i)
    (ha_small : ∀ N i, a N i ≤ 1 / 2)
    (ha_max : Tendsto (fun N => ⨆ i : Fin (N + 1), a N i) atTop (nhds 0))
    (ha_sum : Tendsto (fun N => ∑ i : Fin (N + 1), a N i) atTop (nhds L)) :
    Tendsto
      (fun N => ∏ i : Fin (N + 1), (1 - a N i))
      atTop
      (nhds (Real.exp (-L))) := by
  have hlt1 : ∀ N (i : Fin (N + 1)), a N i < 1 :=
    fun N i => lt_of_le_of_lt (ha_small N i) (by norm_num)
  have hpos : ∀ N (i : Fin (N + 1)), (0 : ℝ) < 1 - a N i :=
    fun N i => sub_pos.mpr (hlt1 N i)
  have hprod_eq : ∀ N, ∏ i : Fin (N + 1), (1 - a N i) =
      Real.exp (∑ i : Fin (N + 1), Real.log (1 - a N i)) := by
    intro N
    rw [exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    exact (exp_log (hpos N i)).symm
  simp_rw [hprod_eq]
  apply (continuous_exp.tendsto (-L)).comp
  show Tendsto (fun N => ∑ i : Fin (N + 1), Real.log (1 - a N i)) atTop (nhds (-L))
  have hdecomp : ∀ N, (∑ i : Fin (N + 1), Real.log (1 - a N i)) =
      -(∑ i : Fin (N + 1), a N i) + ∑ i : Fin (N + 1), (Real.log (1 - a N i) + a N i) := by
    intro N
    have : ∑ i : Fin (N + 1), Real.log (1 - a N i) =
        ∑ i : Fin (N + 1), ((Real.log (1 - a N i) + a N i) + (- a N i)) := by
      congr 1; ext i; ring
    rw [this, Finset.sum_add_distrib]
    simp [Finset.sum_neg_distrib]
    ring
  simp_rw [hdecomp]
  rw [show (-L : ℝ) = -L + 0 from by ring]
  apply Tendsto.add ha_sum.neg
  apply squeeze_zero_norm
  · intro N
    have hbdd : BddAbove (Set.range fun i : Fin (N + 1) => a N i) :=
      (Set.finite_range _).bddAbove
    calc ‖∑ i : Fin (N + 1), (Real.log (1 - a N i) + a N i)‖
        ≤ ∑ i : Fin (N + 1), ‖Real.log (1 - a N i) + a N i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin (N + 1), (2 * a N i ^ 2) := by
          apply Finset.sum_le_sum
          intro i _
          have hab : |a N i| < 1 := by
            rw [abs_of_nonneg (ha_nonneg N i)]; exact hlt1 N i
          have hbound := abs_log_sub_add_sum_range_le hab 1
          simp only [Finset.sum_range_one, pow_one, Nat.cast_zero, zero_add,
            div_one] at hbound
          rw [Real.norm_eq_abs,
            show Real.log (1 - a N i) + a N i = a N i + Real.log (1 - a N i) from by ring]
          calc |a N i + Real.log (1 - a N i)|
              ≤ |a N i| ^ 2 / (1 - |a N i|) := hbound
            _ = a N i ^ 2 / (1 - a N i) := by
                rw [abs_of_nonneg (ha_nonneg N i)]
            _ ≤ a N i ^ 2 / (1 / 2) := by
                apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num : (0:ℝ) < 1/2)
                linarith [ha_small N i]
            _ = 2 * a N i ^ 2 := by ring
      _ ≤ 2 * (⨆ i : Fin (N + 1), a N i) * ∑ i : Fin (N + 1), a N i := by
          rw [show (∑ i : Fin (N + 1), 2 * a N i ^ 2) =
            2 * ∑ i : Fin (N + 1), a N i ^ 2 from by rw [Finset.mul_sum]]
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
          calc ∑ i : Fin (N + 1), a N i ^ 2
              ≤ ∑ i : Fin (N + 1), (⨆ j : Fin (N + 1), a N j) * a N i := by
                apply Finset.sum_le_sum
                intro i _
                have hle : a N i ≤ ⨆ j : Fin (N + 1), a N j := le_ciSup hbdd i
                calc a N i ^ 2 = a N i * a N i := sq (a N i)
                  _ ≤ (⨆ j : Fin (N + 1), a N j) * a N i :=
                      mul_le_mul_of_nonneg_right hle (ha_nonneg N i)
            _ = (⨆ j : Fin (N + 1), a N j) * ∑ i : Fin (N + 1), a N i := by
                rw [Finset.mul_sum]
  · have hmul : Tendsto (fun N => (⨆ i : Fin (N + 1), a N i) * ∑ i : Fin (N + 1), a N i)
        atTop (nhds (0 * L)) := ha_max.mul ha_sum
    rw [zero_mul] at hmul
    have h2 : Tendsto (fun N => (2 : ℝ) * ((⨆ i : Fin (N + 1), a N i) *
        ∑ i : Fin (N + 1), a N i)) atTop (nhds (2 * 0)) :=
      tendsto_const_nhds.mul hmul
    rw [mul_zero] at h2
    refine h2.congr fun N => ?_
    ring

end Real
