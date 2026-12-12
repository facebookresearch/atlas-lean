/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Mean estimation at a censored second success

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance, pp. 68–69. Vadhan
samples an oracle a fixed number of times. The stopped and censored experiment here uses a
different estimator and an exact finite-horizon risk calculation.
-/

@[expose] public section
namespace MathlibExt.Probability.SecondSuccessCensoredEstimator
open Finset

/-- **Surviving masses before a second success.** After $t$ iid Bernoulli trials retain
two numbers: the chance of no successes and the chance of exactly one. Paths with two or
more successes have already stopped and are deliberately omitted from both entries.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance, pp. 68–69. Vadhan
samples a bounded oracle repeatedly. The stopping criterion and survival recursion are local. -/
noncomputable def live (p : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | n+1 => let h := live p n; ((1-p)*h.1,p*h.1+(1-p)*h.2)

/-- **Reciprocal-time estimate on the completed and censored classes.** If the second
success occurs after $t$ earlier positions, return $1/t$. When the positive cap is reached
with only one success, return its fraction $1/n$; with zero successes return zero. The
following expression integrates any power of the estimator for positive integer exponents.
It omits the zero-return class, so exponent zero is not a normalization formula.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance, pp. 68–69.
Algorithm 2.24 averages a fixed batch. Here the early stop and the separate treatment of a
censored sample are necessary for unbiasedness. -/
noncomputable def moment (p : ℝ) (h k : ℕ) :=
  (∑ j ∈ range h,(p*(live p (j+1)).2)*(1/((j:ℝ)+1))^k)+(live p (h+1)).2*(1/((h:ℝ)+1))^k

/-- **Exact capped mean and risk.** At horizon $h+1$ the reciprocal-time estimate is
unbiased. Its second moment is the sum over possible completion times plus the one-success
censoring contribution. It cannot exceed the raw single-bit second moment $p$ because all
returned fractions are in the unit interval. For $0<p<1$ and a cap of at least two, the
censored one-success event has positive probability and a strictly fractional return,
so the second moment, and hence variance, is strictly smaller. No infinite series or
limiting stopping-time argument is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance, pp. 68–69. The
source uses second moments for direct samples. The finite stopped mean identity and strict
improvement with censoring are derived here. -/
theorem exactRisk (p : ℝ) (hp : 0 ≤ p) (up : p ≤ 1) (h : ℕ) :
    moment p h 1=p ∧ moment p h 2=
      (∑ j ∈ range h,p^2*(1-p)^j/((j:ℝ)+1))+p*(1-p)^h/((h:ℝ)+1) ∧
      moment p h 2 ≤ p ∧ (0<p → p<1 → 0<h → moment p h 2<p) := by
  have counts (j : ℕ) : (live p j).1=(1-p)^j ∧ (live p (j+1)).2=((j:ℝ)+1)*p*(1-p)^j := by
    induction j with
    | zero => norm_num [live]
    | succ j ih =>
      have f : (live p (j+1)).1=(1-p)^(j+1) := by simp only [live,ih.1,pow_succ]; ring
      refine ⟨f,?_⟩; change p*(live p (j+1)).1+(1-p)*(live p (j+1)).2=_
      rw [f,ih.2,pow_succ,Nat.cast_succ]; ring
  have mass j : p*(live p (j+1)).2*(1/((j:ℝ)+1))=p^2*(1-p)^j := by rw [(counts j).2]; field_simp
  have endM j : (live p (j+1)).2*(1/((j:ℝ)+1))=p*(1-p)^j := by rw [(counts j).2]; field_simp
  have second j : p*(live p (j+1)).2*(1/((j:ℝ)+1))^2=p^2*(1-p)^j/((j:ℝ)+1) := by
    rw [(counts j).2]; field_simp
  have endS j : (live p (j+1)).2*(1/((j:ℝ)+1))^2=p*(1-p)^j/((j:ℝ)+1) := by
    rw [(counts j).2]; field_simp
  have tel (n : ℕ) : (∑ j ∈ range n,p^2*(1-p)^j)+p*(1-p)^n=p := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,pow_succ (1-p) n]; linear_combination ih
  have summand (j : ℕ) : p^2*(1-p)^j/((j:ℝ)+1) ≤ p^2*(1-p)^j := by
    apply div_le_self (mul_nonneg (sq_nonneg _) (pow_nonneg (sub_nonneg.mpr up) j))
    exact_mod_cast (by omega : 1 ≤ j+1)
  have le := sum_le_sum (s := range h) (fun j _ ↦ summand j)
  have ss : moment p h 2=(∑ j ∈ range h,p^2*(1-p)^j/((j:ℝ)+1))+p*(1-p)^h/((h:ℝ)+1) := by
    unfold moment; simp_rw [second,endS]
  refine ⟨by unfold moment; simp_rw [pow_one,mass,endM,tel],ss,?_,?_⟩
  · rw [ss]; apply le_trans _ (le_of_eq (tel h))
    exact add_le_add le (div_le_self (mul_nonneg hp (pow_nonneg (sub_nonneg.mpr up) _))
      (by exact_mod_cast (by omega : 1 ≤ h+1)))
  · intro pp uu len; rw [ss]; apply lt_of_lt_of_le _ (le_of_eq (tel h))
    apply add_lt_add_of_le_of_lt le
    apply div_lt_self (mul_pos pp (pow_pos (sub_pos.mpr uu) h))
    exact_mod_cast (by omega : 1<h+1)

end MathlibExt.Probability.SecondSuccessCensoredEstimator
