/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-!
# Adaptive square-root sums

For a nonnegative real sequence and a nonnegative initial offset, the sum of the first `T`
increments divided by their inclusive prefix square roots is at most twice the change in the
square root of the running total. Terms with a zero denominator are zero, and the empty sum
has bound zero.

## References

* Peter Auer and Claudio Gentile, *Adaptive and self-confident on-line learning algorithms*,
  COLT 2000, Lemma 7; and Peter Auer, Nicolò Cesa-Bianchi and Claudio Gentile, *Adaptive and
  self-confident on-line learning algorithms*, Journal of Computer and System Sciences 64(1)
  (2002), pp. 48–75, Lemma 3.5. These give the shifted bound, including the zero-denominator
  convention; Duchi, Hazan and Singer credit this source.
* Francesco Orabona, *A Modern Introduction to Online Learning*, lecture notes (2019),
  [arXiv:1912.13213v1](https://arxiv.org/abs/1912.13213v1), §4.2.1, Lemma 4.13 and its
  square-root application on pp. 28–29. The theorem below retains the initial offset in the
  square-root bound and treats zero denominators directly.
* John Duchi, Elad Hazan, and Yoram Singer, *Adaptive Subgradient Methods for Online Learning
  and Stochastic Optimization*, Journal of Machine Learning Research 12 (2011), pp. 2121–2159,
  Lemma 4 and Appendix C, Eq. (24), give the unshifted bound with the same zero convention.
* `CSLibExt/MachineLearning/OnlineGradientDescentAnytime.lean`, `ogd_inv_sqrt_sum_le`, uses
  the same difference-of-square-roots estimate for unit increments.
-/

open scoped BigOperators

namespace Real

/-- **Adaptive square-root telescoping bound.** Let `a : ℕ → ℝ` be nonnegative at every index,
let `ε ≥ 0` be real, and let `T : ℕ`. Then

$$
\sum_{t<T} \frac{a_t}{\sqrt{\varepsilon + \sum_{s\le t} a_s}}
\le 2\left(\sqrt{\varepsilon + \sum_{t<T} a_t}-\sqrt{\varepsilon}\right).
$$

Indices start at zero and the denominator includes `a t`. If it vanishes, the numerator is
also zero and the term is zero by Lean's convention `0 / 0 = 0`. At `T = 0` both sides are zero.

Source: Francesco Orabona, *A Modern Introduction to Online Learning* (2019), §4.2.1,
Lemma 4.13 and its square-root application, with the initial offset retained. See also
John Duchi, Elad Hazan, and Yoram Singer (2011), Appendix C, Eq. (24), for the unshifted case.
-/
public theorem sum_div_sqrt_prefix_le (a : ℕ → ℝ) (ha : ∀ t, 0 ≤ a t) {ε : ℝ} (hε : 0 ≤ ε)
    (T : ℕ) :
    (∑ t ∈ Finset.range T, a t / sqrt (ε + ∑ s ∈ Finset.range (t + 1), a s)) ≤
      2 * (sqrt (ε + ∑ t ∈ Finset.range T, a t) - sqrt ε) := by
  let S (t : ℕ) : ℝ := ε + ∑ s ∈ Finset.range t, a s
  have hS (t : ℕ) : 0 ≤ S t := add_nonneg hε (Finset.sum_nonneg fun s _ ↦ ha s)
  have hzero : S 0 = ε := by simp [S]
  have hsucc (t : ℕ) : S (t + 1) = S t + a t := by
    simp only [S, Finset.sum_range_succ, add_assoc]
  have hstep (t : ℕ) : a t / sqrt (S (t + 1)) ≤ 2 * (sqrt (S (t + 1)) - sqrt (S t)) := by
    rcases lt_or_eq_of_le (hS (t + 1)) with hpos | hz
    · rw [div_le_iff₀ (sqrt_pos.mpr hpos)]
      -- The difference after clearing the denominator is the square of the root increment.
      nlinarith only [hsucc t, sq_sqrt (hS t), sq_sqrt hpos.le,
        sq_nonneg (sqrt (S (t + 1)) - sqrt (S t))]
    · have hle : S t ≤ S (t + 1) := hsucc t ▸ le_add_of_nonneg_right (ha t)
      have hz' : S t = 0 := le_antisymm (hle.trans_eq hz.symm) (hS t)
      simp [← hz, hz']
  calc
    (∑ t ∈ Finset.range T, a t / sqrt (S (t + 1)))
        ≤ ∑ t ∈ Finset.range T, 2 * (sqrt (S (t + 1)) - sqrt (S t)) :=
      Finset.sum_le_sum fun t _ ↦ hstep t
    _ = 2 * (sqrt (S T) - sqrt ε) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun t ↦ sqrt (S t)), hzero]

end Real
