/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.Analysis.PSeries

/-!
# The alternating series of products of consecutive denominators

## References

* J. Shallit, [*Alf van der Poorten and Continued Fractions*](https://cs.uwaterloo.ca/~shallit/Talks/vdp3.pdf#page=13),
  slides 13–14.
-/

open Filter Finset
open GenContFract (of)

namespace GenContFract

/-- **Expansion in consecutive convergent denominators.** If $x$ is irrational and $q_n$ is
the denominator of its $n$th regular convergent, with $q_0=1$, then the series with terms
$(-1)^n/(q_n q_{n+1})$ sums to $x-\lfloor x\rfloor$.

Source: J. Shallit, [*Alf van der Poorten and Continued Fractions*](https://cs.uwaterloo.ca/~shallit/Talks/vdp3.pdf#page=13),
slides 13–14. -/
public theorem hasSum_alternating_convergent_denominators {x : ℝ} (hx : Irrational x) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((of x).dens n * (of x).dens (n + 1))) (x - ⌊x⌋) := by
  let g := of x
  have hnt (n : ℕ) : ¬g.TerminatedAt n := by
    intro h
    obtain ⟨r, hr⟩ := exists_rat_eq_of_terminates ⟨n, h⟩
    exact hx ⟨r, hr.symm⟩
  have hf (n : ℕ) : (Nat.fib (n + 1) : ℝ) ≤ g.dens n :=
    succ_nth_fib_le_of_nth_den (Or.inr (hnt _))
  have hq (n : ℕ) : 0 < g.dens n := (Nat.cast_pos.mpr (Nat.fib_pos.mpr n.succ_pos)).trans_le (hf n)
  have diff (n : ℕ) : (-1 : ℝ) ^ n / (g.dens n * g.dens (n + 1)) =
      g.convs (n + 1) - g.convs n := by
    have hd := (SimpContFract.of x).determinant (hnt n)
    change g.nums n * g.dens (n + 1) - g.dens n * g.nums (n + 1) = (-1 : ℝ) ^ (n + 1) at hd
    rw [pow_succ] at hd
    change _ = _ / _ - _ / _
    field_simp [(hq n).ne', (hq (n + 1)).ne']
    linarith
  have habs : Summable (fun n : ℕ ↦ ‖(-1 : ℝ) ^ n / (g.dens n * g.dens (n + 1))‖) := by
    apply Summable.of_norm_bounded_eventually (g := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2)
      (Real.summable_one_div_nat_pow.mpr (by decide))
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop 5] with n hn
    have H (k : ℕ) (hk : 5 ≤ k) : (k : ℝ) ≤ g.dens k := by
      apply le_trans _ (hf k)
      exact_mod_cast (Nat.le_fib_self hk).trans Nat.fib_le_fib_succ
    simp only [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (mul_pos (hq n) (hq _))]
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_two]
    exact mul_le_mul (H n hn) ((Nat.cast_le.mpr n.le_succ).trans (H _ (by omega)))
      (by positivity) (hq n).le
  apply (hasSum_iff_tendsto_nat_of_summable_norm habs).mpr
  change Tendsto (fun N ↦ ∑ n ∈ range N, (-1 : ℝ) ^ n / (g.dens n * g.dens (n + 1))) atTop _
  have htel (N : ℕ) : (∑ n ∈ range N, (-1 : ℝ) ^ n / (g.dens n * g.dens (n + 1))) =
      g.convs N - ⌊x⌋ := by
    induction N with
    | zero => simp [g, convs, of_h_eq_floor]
    | succ N ih => rw [sum_range_succ, ih, diff]; ring
  simp_rw [htel]
  exact (of_convergence x).sub_const _

end GenContFract
