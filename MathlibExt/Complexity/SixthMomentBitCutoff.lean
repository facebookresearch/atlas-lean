/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open Real Filter
open scoped Topology

/-- **Exact sixth-moment contraction threshold for one fair sign.**
Let $X$ take $+1$ and $-1$ with equal probabilities, and let $r\ge0$ be the noise
multiplier. The sixth moment of $a+rbX$ is at most the cube of the second moment of
$a+bX$, for every pair of real coefficients $a,b$, if and only if $r\le1/\sqrt 5$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 9.16, equations (9.8)–(9.9), p. 257. -/
theorem sixth_moment_bit_cutoff (r : ℝ) (hr : 0 ≤ r) :
    (∀ a b : ℝ, ((a+r*b)^6+(a-r*b)^6)/2 ≤ (((a+b)^2+(a-b)^2)/2)^3) ↔
      r ≤ 1/sqrt 5 := by
  have root : 0<sqrt 5 := sqrt_pos.mpr (by norm_num)
  have sqr := sq_sqrt (show (0:ℝ)≤5 by norm_num)
  have cut : r≤1/sqrt 5 ↔ 5*r^2≤1 := by
    rw [le_div_iff₀ root, ← sq_le_sq₀ (mul_nonneg hr root.le) zero_le_one,mul_pow,sqr]; ring_nf
  rw [cut]
  have diff (a b : ℝ) : (((a+b)^2+(a-b)^2)/2)^3 - ((a+r*b)^6+(a-r*b)^6)/2 =
      b^2*((3-15*r^2)*a^4+(3-15*r^4)*a^2*b^2+(1-r^6)*b^4) := by ring
  constructor
  · intro all
    have bound b (pos : 0<b) : 0 ≤ (3-15*r^2)+(3-15*r^4)*b^2+(1-r^6)*b^4 := by
      have h := sub_nonneg.mpr (all 1 b); rw [diff] at h
      simpa only [one_pow,mul_one] using nonneg_of_mul_nonneg_right h (sq_pos_of_pos pos)
    have lim : 0 ≤ (3-15*r^2)+(3-15*r^4)*(0:ℝ)^2+(1-r^6)*0^4 := by
      apply ge_of_tendsto (x := 𝓝[>] (0:ℝ)) (f := fun b => (3-15*r^2)+(3-15*r^4)*b^2+(1-r^6)*b^4)
        ((Continuous.continuousAt (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with b hb using bound b hb
    norm_num at lim; linarith
  · intro h a b
    have rp : r^2≤1 := by linarith
    have lo : r^4≤r^2 := by nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr rp)]
    have hi : r^6≤1 := by nlinarith [mul_le_mul lo rp (sq_nonneg r) (sq_nonneg r)]
    rw [← sub_nonneg,diff]; exact mul_nonneg (sq_nonneg _) (add_nonneg
      (add_nonneg (mul_nonneg (by linarith) (by positivity))
        (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)))
      (mul_nonneg (by linarith) (by positivity)))

end MathlibExt.Complexity
