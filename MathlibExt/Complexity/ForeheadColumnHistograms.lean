/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

/-- **Binomial separation of column histograms.** In the number-on-forehead intersection-size
protocol, let $A_j,B_j$ be two possible counts of columns of weight $j$ among $k$ players. If
they give the same aggregate counts of visible columns at every weight below $k$, and disagree
at weight $k$, they differ by at least $\binom{k}{j}$ at every weight $0\le j\le k$.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 4, Intersection size, Claim 4.1, pp. 53–54. -/
theorem histogram_binomial_separation (k : ℕ) (A B : ℕ → ℕ)
    (compatible : ∀ j < k, (k - j) * A j + (j + 1) * A (j + 1) =
      (k - j) * B j + (j + 1) * B (j + 1))
    (different : A k ≠ B k) : ∀ j ≤ k, (k.choose j : ℤ) ≤ |(A j : ℤ) - B j| := by
  let D (j : ℕ) := (A j : ℤ) - B j
  have solve (j) (hj : j ≤ k) : |D j| = (k.choose j : ℤ) * |D k| := by
    induction hj using Nat.decreasingInduction with
    | self => simp
    | of_succ j hj ih =>
      let a : ℤ := (k - j : ℕ)
      let b : ℤ := (j + 1 : ℕ)
      have ha : 0 < a := by dsimp [a]; omega
      have hb : 0 ≤ b := by dsimp [b]; omega
      have relation : a * D j = -(b * D (j + 1)) := by
        have e : a * A j + b * A (j + 1) = a * B j + b * B (j + 1) := by
          dsimp [a, b]; exact_mod_cast compatible j hj
        dsimp [D]; linarith only [e]
      have ab := congrArg abs relation
      simp only [abs_neg, abs_mul, abs_of_nonneg ha.le, abs_of_nonneg hb, ih] at ab
      have coeff : b * (k.choose (j + 1) : ℤ) = a * (k.choose j : ℤ) := by
        dsimp [a,b]; exact_mod_cast (by simpa [mul_comm] using Nat.choose_succ_right_eq k j)
      apply mul_left_cancel₀ ha.ne'
      rw [ab, ← mul_assoc, coeff, mul_assoc]
  intro j hj
  change _ ≤ |D j|
  rw [solve j hj]
  have nz : D k ≠ 0 := by simpa [D, sub_ne_zero] using different
  have h1 : (1 : ℤ) ≤ |D k| := by have := abs_pos.mpr nz; omega
  simpa using mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (k.choose j) : (0:ℤ) ≤ _)

end MathlibExt.Computability.CommunicationComplexity
