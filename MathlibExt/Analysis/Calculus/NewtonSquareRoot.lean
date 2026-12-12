/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The real square-root Newton iteration

After its first step a positive orbit lies above the square root. An exact one-step error
identity there gives a geometric bound and does not require a local initial estimate.
-/

public section

open Filter Topology

namespace Real

/-- **Error after one Newton square-root step.** For $a\ge0$ and $t>0$ real, write
$T=t-(t^2-a)/(2t)$. Then $T-\sqrt a=(t-\sqrt a)^2/(2t)$. If $t\ge\sqrt a$, one also has
$T-\sqrt a\le (t-\sqrt a)/2$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §2.2, Example 2.2.8 and the discussion after
it, pp. 66–67, https://www.jirka.org/ra/. The example studies Newton steps for $a=2$ and
mentions positive radicands. The error identity, half-error bound and case $a=0$ are derived here.
-/
theorem sqrt_newton_step_error {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    t - (t ^ 2 - a) / (2 * t) - √a = (t - √a) ^ 2 / (2 * t) ∧
      (√a ≤ t → t - (t ^ 2 - a) / (2 * t) - √a ≤ (t - √a) / 2) := by
  have hid : t - (t ^ 2 - a) / (2 * t) - √a = (t - √a) ^ 2 / (2 * t) := by
    field_simp
    nlinarith [Real.sq_sqrt ha]
  refine ⟨hid, fun h ↦ ?_⟩
  rw [hid, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (Real.sqrt_nonneg a)]

/-- **A positive Newton orbit and its decreasing tail.** Suppose $a>0$ and a real sequence
$(x_n)_{n\ge0}$ starts at $x_0>0$ and satisfies $x_{n+1}=x_n-(x_n^2-a)/(2x_n)$ for
every $n\ge0$. Every term is positive, $x_{n+1}\ge\sqrt a$ for each $n\ge0$, and
$(x_{n+1})_{n\ge0}$ is nonincreasing.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §2.2, Example 2.2.8, pp. 66–67,
https://www.jirka.org/ra/. The example proves monotonicity for $a=x_0=2$. The tail
estimate and monotonicity for every positive start and radicand are derived here. -/
theorem sqrt_newton_pos_and_antitone_tail {x : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hx : 0 < x 0)
    (hstep : ∀ n, x (n + 1) = x n - (x n ^ 2 - a) / (2 * x n)) :
    (∀ n, 0 < x n) ∧ (∀ n, √a ≤ x (n + 1)) ∧ Antitone (fun n ↦ x (n + 1)) := by
  have hp (n : ℕ) : 0 < x n := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      have he : x n - (x n ^ 2 - a) / (2 * x n) = (x n ^ 2 + a) / (2 * x n) := by
        field_simp
        ring
      rw [hstep, he]
      positivity
  have hl (n : ℕ) : √a ≤ x (n + 1) := by
    apply sub_nonneg.mp
    rw [hstep, (sqrt_newton_step_error ha.le (hp n)).1]
    exact div_nonneg (sq_nonneg _) (by have := hp n; positivity)
  refine ⟨hp, hl, antitone_nat_of_succ_le fun n ↦ ?_⟩
  have h := (sqrt_newton_step_error ha.le (hp (n + 1))).2 (hl n)
  rw [hstep (n + 1)]
  linarith [hl n]

private theorem sqrt_newton_tendsto_pos {x : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hx : 0 < x 0)
    (hstep : ∀ n, x (n + 1) = x n - (x n ^ 2 - a) / (2 * x n)) :
    Tendsto x atTop (𝓝 (√a)) := by
  obtain ⟨hp, hl, _⟩ := sqrt_newton_pos_and_antitone_tail ha hx hstep
  have hb (n : ℕ) : x (n + 1) - √a ≤ (1 / 2 : ℝ) ^ n * (x 1 - √a) := by
    apply le_geom (u := fun k ↦ x (k + 1) - √a) (by norm_num : 0 ≤ (1 / 2 : ℝ)) n
    intro k _
    rw [hstep (k + 1)]
    linarith [(sqrt_newton_step_error ha.le (hp (k + 1))).2 (hl k)]
  have ht : Tendsto (fun n ↦ x (n + 1) - √a) atTop (𝓝 0) := by
    apply squeeze_zero (fun n ↦ sub_nonneg.mpr (hl n)) hb
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num)).mul_const (x 1 - √a)
  exact (tendsto_add_atTop_iff_nat 1).mp (tendsto_sub_nhds_zero_iff.mp ht)

/-- **Global convergence of the real Newton square-root iteration.** Let $a>0$ be real.
Suppose $(x_n)_{n\ge0}$ is real, $x_0\ne0$, and $x_{n+1}=x_n-(x_n^2-a)/(2x_n)$ for all
$n\ge0$. If $x_0>0$ the sequence converges to $\sqrt a$; if $x_0<0$ it converges to $-\sqrt a$.

Source: Convergence for other nonzero starts and positive radicands is posed as an exercise in
the discussion after Example 2.2.8 in Jiří Lebl, *Basic Analysis I*, v6.3, §2.2, pp. 66–67,
https://www.jirka.org/ra/. The combined sign-dependent formula is derived here. -/
theorem sqrt_newton_tendsto_of_ne_zero {x : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hx : x 0 ≠ 0)
    (hstep : ∀ n, x (n + 1) = x n - (x n ^ 2 - a) / (2 * x n)) :
    Tendsto x atTop (𝓝 (if 0 < x 0 then √a else -√a)) := by
  split_ifs with h
  · exact sqrt_newton_tendsto_pos ha h hstep
  · have hneg : 0 < -x 0 := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hx)
    have hh := sqrt_newton_tendsto_pos (x := fun n ↦ -x n) ha hneg (by
      intro n
      rw [hstep n]
      simp only [neg_sq, mul_neg, div_neg]
      ring)
    simpa using hh.neg

end Real
