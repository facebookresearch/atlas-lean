/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Sharp Lipschitz estimates on the unit interval

Two sharp constants posed as exercises in Jiří Lebl, *Basic Analysis I*, §3.4: the least Lipschitz
constant for a monomial, and the largest possible excursion between two vanishing endpoints.
-/

public section

open Set
open scoped NNReal Topology

namespace Real

/-- **Optimal Lipschitz constant of a monomial on the unit interval.** For each nonnegative integer
$m$ and nonnegative real $K$, the map $x\mapsto x^m$ on $[0,1]$ is $K$-Lipschitz exactly when
$m\le K$. Here $x^0=1$ even at $x=0$.

Source: Jiří Lebl, [*Basic Analysis I*](https://github.com/jirilebl/ra/releases/download/v6.3/realanal.pdf), v6.3, §3.4,
Exercise 3.4.13(a), p. 144. The sharp constant is determined here. -/
theorem lipschitzOnWith_pow_Icc_zero_one_iff (m : ℕ) (K : ℝ≥0) :
    LipschitzOnWith K (fun x : ℝ => x ^ m) (Icc 0 1) ↔ (m : ℝ≥0) ≤ K := by
  constructor
  · intro h
    have hsub : Ioo (0 : ℝ) 1 ⊆ {x : ℝ | (m : ℝ) * x ^ (m - 1) ≤ K} := by
      intro x hx
      have hd := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hx.1 hx.2) h
      rw [deriv_pow_field, Real.norm_eq_abs] at hd
      exact (le_abs_self _).trans hd
    have hc : IsClosed {x : ℝ | (m : ℝ) * x ^ (m - 1) ≤ K} :=
      isClosed_le (by fun_prop) continuous_const
    have h1 : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by simp [closure_Ioo zero_ne_one]
    have hend : (m : ℝ) * 1 ^ (m - 1) ≤ K := closure_minimal hsub hc h1
    exact NNReal.coe_le_coe.mp (by simpa using hend)
  · intro h
    apply LipschitzOnWith.weaken (K := (m : ℝ≥0)) _ h
    apply (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_deriv_le
      (fun x _ => (hasDerivAt_pow m x).differentiableAt)
    intro x hx
    apply NNReal.coe_le_coe.mp
    rw [coe_nnNorm, deriv_pow_field, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (Nat.cast_nonneg _) (pow_nonneg hx.1 _)), NNReal.coe_natCast]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hx.1 hx.2)

/-- **A $K$-Lipschitz function vanishing at both ends of the unit interval is bounded by $K/2$.**
Let $K\ge 0$ and suppose $f:[0,1]\to\mathbb R$ is $K$-Lipschitz and $f(0)=f(1)=0$. For
every $x\in[0,1]$, one has $|f(x)|\le K/2$.

Source: Jiří Lebl, [*Basic Analysis I*](https://github.com/jirilebl/ra/releases/download/v6.3/realanal.pdf), v6.3, §3.4,
Exercise 3.4.14, p. 144, first assertion. -/
theorem abs_le_half_of_lipschitzOnWith_zero_endpoints {f : ℝ → ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f (Icc 0 1)) (h0 : f 0 = 0) (h1 : f 1 = 0)
    {x : ℝ} (hx : x ∈ Icc 0 1) : |f x| ≤ (K : ℝ) / 2 := by
  have hleft := hf.dist_le_mul x hx 0 (by simp)
  have hright := hf.dist_le_mul x hx 1 (by simp)
  simp only [h0, Real.dist_eq, sub_zero, abs_of_nonneg hx.1] at hleft
  simp only [h1, Real.dist_eq, sub_zero, abs_of_nonpos (sub_nonpos.mpr hx.2)] at hright
  linarith

/-- **A $K$-Lipschitz function vanishing at both ends of the unit interval can reach $K/2$.**
For every $K\ge 0$ there is a $K$-Lipschitz real function $f$ on $[0,1]$ with
$f(0)=f(1)=0$ and $f(1/2)=K/2$.

Source: Jiří Lebl, [*Basic Analysis I*](https://github.com/jirilebl/ra/releases/download/v6.3/realanal.pdf), v6.3, §3.4,
Exercise 3.4.14, p. 144, asks for an example attaining equality; the midpoint witness is
constructed here. -/
theorem exists_lipschitzOnWith_zero_endpoints_attaining_half (K : ℝ≥0) :
    ∃ f : ℝ → ℝ, LipschitzOnWith K f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 0 ∧ f (1 / 2) = (K : ℝ) / 2 := by
  let f (x : ℝ) := (K : ℝ) * (1 / 2 - |x - 1 / 2|)
  refine ⟨f, lipschitzOnWith_iff_dist_le_mul.mpr ?_, ?_, ?_, ?_⟩
  · intro x _ y _
    simp only [Real.dist_eq, f, ← mul_sub, abs_mul, abs_of_nonneg K.coe_nonneg]
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x - 1 / 2) (y - 1 / 2)
  · norm_num [f]
  · norm_num [f]
  · simp [f, div_eq_mul_inv]

end Real
