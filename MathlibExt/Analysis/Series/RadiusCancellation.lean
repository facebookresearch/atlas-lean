/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
public import MathlibExt.Combinatorics.Additive.Convolution

/-!
# Cancellation of finite radii of convergence

The operations on the coefficients are ordinary termwise addition and finite Cauchy convolution.
For the product, two nonpolynomial factors give exactly the constant series with value one.
-/

public section

open Finset Filter Topology FormalMultilinearSeries AdditiveCombinatorics
open scoped NNReal ENNReal

namespace RealSeries

/-- **Eventual constant nonzero coefficient magnitude gives unit radius.**
Let $a_n$ be real coefficients. If $|a_n|=c$ for all sufficiently large $n$, for some constant
$c>0$, then the radius of convergence of $\sum_{n\ge 0}a_n x^n$ is one.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §2.6,
Exercise 2.6.8 (posed as an exercise), p. 111, asks for cancellation examples; this criterion for
their factors is derived here. -/
theorem radius_one_of_eventually_abs_eq {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (ha : ∀ᶠ n in atTop, |a n| = c) : (ofScalars ℝ a).radius = 1 := by
  refine (ofScalars_radius_eq_of_tendsto ℝ a (r := 1) one_ne_zero ?_).trans ENNReal.coe_one
  apply tendsto_const_nhds.congr'
  obtain ⟨N, hN⟩ := eventually_atTop.mp ha
  filter_upwards [eventually_ge_atTop N] with n hn
  simp [Real.norm_eq_abs, hN n hn, hN n.succ (hn.trans (Nat.le_succ _)), hc.ne']

/-- **Two series of unit radius can have a sum of infinite radius.**
There exist real power series $\sum a_n x^n$ and $\sum b_n x^n$, each of radius one, whose
termwise sum $\sum(a_n+b_n)x^n$ has infinite radius of convergence.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §2.6, Exercise 2.6.8(a), p. 111. The particular
cancelling coefficients are derived here. -/
theorem exists_radius_one_add_radius_top :
    ∃ a b : ℕ → ℝ, (ofScalars ℝ a).radius = 1 ∧ (ofScalars ℝ b).radius = 1 ∧
      (ofScalars ℝ (fun n => a n + b n)).radius = ⊤ := by
  refine ⟨fun _ => 1, fun _ => -1, radius_one_of_eventually_abs_eq zero_lt_one (by simp),
    radius_one_of_eventually_abs_eq zero_lt_one (by simp), ?_⟩
  apply radius_eq_top_of_eventually_eq_zero
  exact Eventually.of_forall fun n => ofScalars_eq_zero_of_scalar_zero ℝ (by simp)

private def a (n : ℕ) : ℝ := if n = 0 then 1 else 2
private noncomputable def b (n : ℕ) : ℝ := (-1)^n * a n

private theorem conv_eq (n : ℕ) : sumConv a b n = b n + 2 * ∑ k ∈ range n, b k := by
  rw [sumConv_comm, sumConv_apply, sum_range_succ, Nat.sub_self]
  have h : ∀ k ∈ range n, a (n-k) = 2 := fun k hk =>
    ite_eq_right (Nat.sub_ne_zero_of_lt (mem_range.mp hk))
  rw [sum_congr rfl (fun k hk => congrArg (b k * ·) (h k hk)), ← sum_mul]
  simp [a, mul_comm, add_comm]

private theorem conv_succ (n : ℕ) : sumConv a b (n + 1) = 0 := by
  induction n with
  | zero => rw [conv_eq]; norm_num [b, a]
  | succ n ih =>
    rw [conv_eq] at ih ⊢
    rw [sum_range_succ]
    have h : b (n+1+1) = -b (n+1) := by simp [b, a, pow_succ]
    rw [h]
    linarith

/-- **Two series of unit radius can have a product of infinite radius.**
There exist real power series $\sum a_n x^n$ and $\sum b_n x^n$, each of radius one, whose
Cauchy product has infinite radius of convergence. Its coefficient of $x^n$ is
$\sum_{i=0}^n a_i b_{n-i}$.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §2.6, Exercise 2.6.8(b), p. 111. The particular
factors whose Cauchy product is one are derived here. -/
theorem exists_radius_one_sumConv_radius_top :
    ∃ f g : ℕ → ℝ, (ofScalars ℝ f).radius = 1 ∧ (ofScalars ℝ g).radius = 1 ∧
      (ofScalars ℝ (sumConv f g)).radius = ⊤ := by
  have ha : ∀ᶠ n : ℕ in atTop, |a n| = 2 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [a, hn.ne']
  refine ⟨a, b, radius_one_of_eventually_abs_eq (by norm_num) ha,
    radius_one_of_eventually_abs_eq (c := 2) (by norm_num) ?_, ?_⟩
  · filter_upwards [ha] with n hn
    simp [b, abs_mul, hn]
  · apply radius_eq_top_of_eventually_eq_zero
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact ofScalars_eq_zero_of_scalar_zero ℝ (conv_succ k)

end RealSeries
