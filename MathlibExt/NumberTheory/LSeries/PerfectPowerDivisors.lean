/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Dirichlet series of the sums of perfect-power divisors

## References

* R. J. Mathar, *Survey of Dirichlet series of multiplicative arithmetic functions*, §3.6.
-/

namespace Nat
open Complex Finset

open scoped Classical in
/-- **Dirichlet series of sums of perfect-power divisors.** Let $t\ge1$. The coefficient at $n$
is the sum of those positive divisors of $n$ that are $t$th powers. For $\Re(s)>1$ and
$\Re(t(s-1))>1$, the series converges absolutely to $\zeta(s)\zeta(t(s-1))$.

Source: R. J. Mathar, *Survey of Dirichlet series of multiplicative arithmetic functions*,
[arXiv:1106.4038v2](https://arxiv.org/pdf/1106.4038v2), §3.6, p. 9, (3.22)–(3.23), for the
divisor sum and zeta product. The explicit absolute-convergence region is not stated there. -/
public theorem LSeriesHasSum_perfectPowerDivisorSum {t : ℕ} (ht : 0 < t) {s : ℂ} (hs : 1 < s.re)
    (hst : 1 < ((t : ℂ) * (s - 1)).re) :
    LSeriesHasSum (fun n : ℕ => (∑ d ∈ n.divisors.filter (fun d => ∃ a : ℕ, a ^ t = d),
      (d : ℂ))) s (riemannZeta s * riemannZeta (t * (s - 1))) := by
  let f (n : ℕ) : ℂ := if ∃ a : ℕ, a^t=n then n else 0
  have hf : LSeriesHasSum f s (riemannZeta (t * (s - 1))) := by
    apply (Nat.pow_left_injective ht.ne').hasSum_iff (f := LSeries.term f s) _ |>.mp
    · refine (show HasSum _ _ from LSeriesHasSum_one hst).congr_fun fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [zero_pow ht.ne']
      · simp only [Function.comp_apply, LSeries.term_of_ne_zero hn,
          LSeries.term_of_ne_zero (pow_ne_zero t hn), Pi.one_apply, f, exists_apply_eq_apply,
          ite_true, Nat.cast_pow, Complex.natCast_cpow_natCast_mul]
        rw [cpow_sub _ _ (pow_ne_zero t (Nat.cast_ne_zero.mpr hn)), cpow_one, one_div, inv_div]
    · intro n hn
      change ¬ ∃ a : ℕ, a ^ t = n at hn
      rw [LSeries.term_def]; split_ifs <;> simp [f, hn]
  refine (LSeriesHasSum_congr _ _ (f := LSeries.convolution f 1) ?_).mp ?_
  · intro n _
    rw [LSeries.convolution_def, sum_filter]; dsimp only
    simp only [Pi.one_apply, mul_one]
    exact Nat.sum_divisorsAntidiagonal (fun d _ => f d)
  · simpa only [mul_comm (riemannZeta s)] using hf.convolution (LSeriesHasSum_one hs)

end Nat
