/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Power sums with an exponent varying with the number of subintervals -/

public section

open Filter Finset
open scoped Topology

namespace Real

private lemma grid_bounds {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    let S := ∑ j ∈ range n, (((j : ℝ) + 1) / n) ^ k
    n / ((k : ℝ) + 1) ≤ S ∧ S ≤ n / ((k : ℝ) + 1) + 1 := by
  intro S
  have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hm : MonotoneOn (fun t : ℝ => t ^ k) (Set.Icc 0 (0 + (n : ℝ))) :=
    fun x hx y _ hxy => pow_le_pow_left₀ hx.1 hxy k
  have h₁ := hm.integral_le_sum
  have h₂ := hm.sum_le_integral
  simp only [zero_add, integral_pow, Nat.cast_succ, zero_pow (Nat.succ_ne_zero _), sub_zero]
    at h₁ h₂
  have ht := sum_range_sub (fun i : ℕ => (i : ℝ) ^ k) n
  simp only [sum_sub_distrib, Nat.cast_succ, Nat.cast_zero] at ht
  have h₃ : (∑ j ∈ range n, ((j : ℝ) + 1) ^ k) ≤
      (n : ℝ) ^ (k + 1) / (k + 1) + (n : ℝ) ^ k := by linarith [pow_nonneg (le_refl (0 : ℝ)) k]
  have hid : S = (∑ j ∈ range n, ((j : ℝ) + 1) ^ k) / (n : ℝ) ^ k := by
    simp only [S, div_pow, sum_div]
  rw [hid]
  have he : (n : ℝ) ^ (k + 1) / (k + 1) = (n / ((k : ℝ) + 1)) * n ^ k := by rw [pow_succ]; ring
  rw [he] at h₁ h₃
  constructor
  · exact (le_div_iff₀ (pow_pos hp k)).mpr h₁
  · apply (div_le_iff₀ (pow_pos hp k)).mpr
    simpa only [add_mul, one_mul] using h₃

/-- **The integral approximation for sublinear powers.** Let $m_n$ be nonnegative integers
with $m_n/n\to0$. The right Riemann sum of $x^{m_n}$ on the unit interval, divided by its
integral $1/(m_n+1)$, tends to one:
$\frac{m_n+1}{n}\sum_{k=1}^n(k/n)^{m_n}\to1$.

Source: proved here. Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §5.3,
Exercise 5.3.13, p. 206, asks to prove existence and find the limit for each fixed positive integer
exponent (Example 0.3.3(i), p. 9). The zero-exponent case and the relative approximation for
varying sublinear exponents are derived here. -/
theorem tendsto_power_grid_sublinear {m : ℕ → ℕ}
    (hm : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ((m n : ℝ) + 1) / n *
      ∑ j ∈ range n, (((j : ℝ) + 1) / n) ^ m n) atTop (𝓝 1) := by
  have hsmall : Tendsto (fun n : ℕ => ((m n : ℝ) + 1) / n) atTop (𝓝 0) := by
    simpa only [add_div, add_zero] using
      hm.add ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (1 : ℝ))
    (h := fun n : ℕ => 1 + ((m n : ℝ) + 1) / n) tendsto_const_nhds
    (by simpa only [add_zero] using hsmall.const_add 1)
  all_goals
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hk : 0 < (m n : ℝ) + 1 := by positivity
    obtain ⟨hb, ht⟩ := grid_bounds hn.ne' (m n)
    have he : (((m n : ℝ) + 1) / n) * (n / ((m n : ℝ) + 1)) = 1 := by field_simp
  · simpa only [he] using mul_le_mul_of_nonneg_left hb (div_nonneg hk.le hn'.le)
  · simpa only [mul_add, he, mul_one] using mul_le_mul_of_nonneg_left ht (div_nonneg hk.le hn'.le)

private noncomputable def edgeTerm (m : ℕ → ℕ) (n j : ℕ) : ℝ :=
  if j < n then (1 - (j : ℝ) / n) ^ m n else 0

private lemma edge_sum (m : ℕ → ℕ) (n : ℕ) :
    (∑' j, edgeTerm m n j) = ∑ j ∈ range n, (((j : ℝ) + 1) / n) ^ m n := by
  rw [tsum_eq_sum (s := range n) (fun j hj => by simp [edgeTerm, show ¬ j < n from fun h =>
    hj (mem_range.mpr h)]), ← sum_range_reflect (fun j : ℕ => (((j : ℝ) + 1) / n) ^ m n)]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [edgeTerm, ite_eq_left hj']
  congr 1
  rw [Nat.cast_sub (by omega : j ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]; ring

/-- **Geometric limit for power sums at the linear exponent scale.** Let $m_n$ be natural
numbers and suppose $m_n/n\to\lambda>0$. Then $\sum_{k=1}^n(k/n)^{m_n}$ tends to
$1/(1-e^{-\lambda})$. This is the limit of the sum without division by $n$.

Source: proved here. Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §5.3,
Exercise 5.3.13, p. 206, treats a fixed positive integer exponent and a sum divided by $n$ after
rescaling the grid. The positive linear-scale geometric limit is derived here. -/
theorem tendsto_power_grid_linear {m : ℕ → ℕ} {L : ℝ} (hL : 0 < L)
    (hm : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => ∑ j ∈ range n, (((j : ℝ) + 1) / n) ^ m n) atTop (𝓝 (1 - exp (-L))⁻¹) := by
  let q := exp (-(L / 2))
  have hq : q < 1 := by simp [q, hL]
  have hjlim (j : ℕ) : Tendsto (fun n => edgeTerm m n j) atTop (𝓝 (exp (-L) ^ j)) := by
    have hlog := (tendsto_mul_log_one_add_div_atTop (-(j : ℝ))).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h := (continuous_exp.tendsto _).comp (hm.mul hlog)
    rw [← exp_nat_mul, show (j : ℝ) * -L = L * -(j : ℝ) by ring]
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop j] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le j).trans_lt hn
    have hj' : (j : ℝ) < n := by exact_mod_cast hn
    have hp : 0 < 1 - (j : ℝ) / n := sub_pos.mpr ((div_lt_one hn').mpr hj')
    change exp (((m n : ℝ) / n) * ((n : ℝ) * log (1 + -(j : ℝ) / n))) = _
    rw [← mul_assoc, div_mul_cancel₀ _ hn'.ne', neg_div, ← sub_eq_add_neg, exp_nat_mul, exp_log hp,
      edgeTerm, ite_eq_left hn]
  have hdom : ∀ᶠ n in atTop, ∀ j, ‖edgeTerm m n j‖ ≤ q ^ j := by
    filter_upwards [hm.eventually_const_lt (show L / 2 < L by linarith)] with n hn j
    by_cases hj : j < n
    · have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le j).trans_lt hj
      have hj' : (j : ℝ) < n := by exact_mod_cast hj
      have hbase : 0 < 1 - (j : ℝ) / n := sub_pos.mpr ((div_lt_one hn').mpr hj')
      rw [edgeTerm, ite_eq_left hj, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hbase.le _)]
      calc
        _ ≤ exp (-(j / (n : ℝ))) ^ m n := by
          apply pow_le_pow_left₀ hbase.le
          linarith only [add_one_le_exp (-(j / (n : ℝ)))]
        _ = exp (-(j * ((m n : ℝ) / n))) := by rw [← exp_nat_mul]; congr 1; ring
        _ ≤ q ^ j := by
          rw [← exp_nat_mul]; apply exp_le_exp.mpr
          nlinarith [mul_le_mul_of_nonneg_left hn.le (Nat.cast_nonneg j : 0 ≤ (j : ℝ))]
    · simp [edgeTerm, hj, q, (exp_pos _).le]
  have ht := tendsto_tsum_of_dominated_convergence (summable_geometric_of_lt_one (exp_pos _).le hq)
    hjlim hdom
  simpa only [edge_sum, tsum_geometric_of_lt_one (exp_pos _).le (show exp (-L) < 1 by simp [hL])]
    using ht

end Real
