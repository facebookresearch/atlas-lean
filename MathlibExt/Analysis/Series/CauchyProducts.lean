/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Series.RiemannRearrangement
public import MathlibExt.Combinatorics.Additive.Convolution
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.CauSeq.BigOperators
import Mathlib.Analysis.PSeries
import Mathlib.Topology.MetricSpace.CauSeqFilter

/-!
# Cauchy products of real series

Mertens' multiplication theorem concerns limits of the *ordered* partial sums. The alternating
reciprocal square roots show why convergence of both factors alone is not enough.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §2.6.4, pp. 104–106.
-/

@[expose] public section

open Filter Finset Topology AdditiveCombinatorics
open MathlibExt.Analysis.Series.RiemannRearrangementWanted

namespace RealSeries

private theorem mertens_left {a b : ℕ → ℝ} {A B : ℝ}
    (ha : OrderedHasSum a A) (hb : OrderedHasSum b B) (h : Summable fun i => |a i|) :
    OrderedHasSum (sumConv a b) (A * B) := by
  unfold OrderedHasSum at *
  apply (ha.mul hb).congr_dist
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := cauchy_product (abv := abs) (f := a) (g := b)
    h.hasSum.tendsto_sum_nat.cauchySeq.isCauSeq hb.cauchySeq.isCauSeq ε hε
  refine ⟨N, fun n hn => ?_⟩
  simpa [Real.dist_eq, sumConv, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * b j)]
    using hN n hn

/-- **Mertens' multiplication theorem for series.** Let $a_n,b_n$ be real sequences whose partial
sums from index $0$ converge to $A,B$, respectively. If either $\sum_n |a_n|$ or $\sum_n |b_n|$
converges, then the partial sums of the sequence $c_n=\sum_{i=0}^n a_i b_{n-i}$ converge to $AB$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §2.6.4,
Theorem 2.6.5, pp. 104–106. -/
theorem orderedHasSum_sumConv {a b : ℕ → ℝ} {A B : ℝ}
    (ha : OrderedHasSum a A) (hb : OrderedHasSum b B)
    (h : (Summable fun i => |a i|) ∨ (Summable fun i => |b i|)) :
    OrderedHasSum (sumConv a b) (A * B) := by
  rcases h with h | h
  · exact mertens_left ha hb h
  · rw [sumConv_comm, mul_comm]
    exact mertens_left hb ha h

/-- **Alternating reciprocal square roots.** For each integer $n\ge 0$, the $n$th term is
$(-1)^n/\sqrt{n+1}$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §2.6.4,
Example 2.6.6, p. 106. -/
noncomputable def alternatingInvSqrt (n : ℕ) : ℝ := (-1) ^ n * (√((n : ℝ) + 1))⁻¹

/-- **Conditional convergence of the alternating reciprocal square roots.** The partial sums of
$\sum_{n\ge 0}(-1)^n/\sqrt{n+1}$ have a real limit, but the series of absolute values diverges.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §2.6.4,
Example 2.6.6, p. 106. -/
theorem alternatingInvSqrt_conditionally_convergent :
    (∃ s, OrderedHasSum alternatingInvSqrt s) ∧ ¬ Summable (fun i => |alternatingInvSqrt i|) := by
  have hanti : Antitone (fun i : ℕ => (√((i : ℝ) + 1))⁻¹) := by
    intro i j hij
    apply inv_anti₀ (by positivity)
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hlim : Tendsto (fun i : ℕ => (√((i : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  refine ⟨hanti.tendsto_alternating_series_of_tendsto_zero hlim, fun habs => ?_⟩
  apply Real.not_summable_natCast_inv
  apply (summable_nat_add_iff 1).mp
  apply Summable.of_nonneg_of_le (fun i => by positivity) _ habs
  intro i
  simp only [alternatingInvSqrt, abs_mul, abs_neg_one_pow, one_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), Nat.cast_add, Nat.cast_one]
  exact inv_anti₀ (by positivity) (Real.sqrt_le_self_iff.mpr (Or.inr (by simp)))

/-- **Lower bound on the self-product coefficients.** For $a_i=(-1)^i/\sqrt{i+1}$ and every
integer $n\ge 0$, the coefficient $\sum_{i=0}^n a_i a_{n-i}$ has absolute value at least $1$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §2.6.4,
Example 2.6.6, p. 106. -/
theorem one_le_abs_sumConv_alternatingInvSqrt (n : ℕ) :
    1 ≤ |sumConv alternatingInvSqrt alternatingInvSqrt n| := by
  let w (k : ℕ) : ℝ := (√((k : ℝ) + 1))⁻¹
  have hw (i : ℕ) : 0 < w i := by dsimp [w]; positivity
  have hm {i j : ℕ} (hij : i ≤ j) : w j ≤ w i :=
    inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by gcongr))
  have hc : sumConv alternatingInvSqrt alternatingInvSqrt n =
      (-1) ^ n * ∑ i ∈ range (n + 1), w i * w (n - i) := by
    rw [sumConv, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => alternatingInvSqrt i * alternatingInvSqrt j), mul_sum]
    apply sum_congr rfl
    intro i hi
    have hin : i + (n - i) = n := by have := mem_range.mp hi; omega
    change ((-1 : ℝ) ^ i * w i) * ((-1) ^ (n - i) * w (n - i)) = _
    calc
      _ = ((-1 : ℝ) ^ i * (-1) ^ (n - i)) * (w i * w (n - i)) := by ring
      _ = _ := by rw [← pow_add, hin]
  rw [hc, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (sum_nonneg fun i _ =>
    mul_nonneg (hw i).le (hw _).le)]
  calc
    1 = ∑ _i ∈ range (n+1), w n * w n := by
      simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, w]
      rw [← mul_inv_rev, Real.mul_self_sqrt (by positivity), mul_inv_cancel₀ (by positivity)]
    _ ≤ _ := sum_le_sum fun i hi => mul_le_mul (hm (by have := mem_range.mp hi; omega))
      (hm (Nat.sub_le ..)) (hw _).le (hw _).le

/-- **Divergence of a Cauchy square.** Set $a_n=(-1)^n/\sqrt{n+1}$. There is no real limit
for the partial sums of $\sum_{n\ge 0}\sum_{i=0}^n a_i a_{n-i}$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §2.6.4,
Example 2.6.6, p. 106. -/
theorem not_orderedHasSum_sumConv_alternatingInvSqrt (s : ℝ) :
    ¬ OrderedHasSum (sumConv alternatingInvSqrt alternatingInvSqrt) s := by
  intro h
  have hz := (orderedHasSum_tendsto_zero _ _ h).abs
  have hle : (1 : ℝ) ≤ 0 := by simpa using ge_of_tendsto' hz one_le_abs_sumConv_alternatingInvSqrt
  exact not_le_of_gt zero_lt_one hle

end RealSeries
