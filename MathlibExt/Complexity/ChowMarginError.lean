/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **A margin certificate from approximate Chow parameters.**
On the uniform $n$-bit cube, let $p$ be a real polynomial of Fourier degree at most $k$,
let $f$ be its sign (positive at zero), and let $g$ be any sign-valued prediction table.
The score-weighted distance $2\mathbb E[|p|\,1_{f\ne g}]$ equals the sum over sets of size
at most $k$ of $\widehat p(S)(\widehat f(S)-\widehat g(S))$, where hats denote uniform
parity correlations. If every such correlation differs by at most $\eta\ge0$, then for
every $t>0$ the disagreement probability is at most the probability of $|p|<t$ plus
$\eta\sum_S|\widehat p(S)|/(2t)$. No assumptions on the degree of $g$ are needed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Theorems 5.1 and 5.8, pp. 114 and 116, state exact uniqueness from Chow
parameters. Equation (5.20), p. 129, uses score-weighted disagreement for a linear form. The
finite error certificate for approximate low-degree parameters of the supplied separator is
proved here. -/
theorem chow_margin_error {n k : ℕ} (p g : BoolCube n → ℝ) (degree : MultilinearDegreeLE n p k)
    (hg : ∀ x, g x = 1 ∨ g x = -1) :
    let f := fun x => if 0 ≤ p x then (1:ℝ) else -1
    let low := univ.filter (fun S : Finset (Fin n) => S.card ≤ k)
    let charge := 2 * (𝔼 x, if f x ≠ g x then |p x| else 0)
    charge = ∑ S ∈ low, boolFourierCoeff n p S * (boolFourierCoeff n f S - boolFourierCoeff n g S) ∧
      ∀ (η t : ℝ), 0 ≤ η → 0 < t →
        (∀ S ∈ low, |boolFourierCoeff n f S - boolFourierCoeff n g S| ≤ η) →
        boolDist f g ≤ (𝔼 x, if |p x| < t then (1:ℝ) else 0) +
          η * (∑ S ∈ low, |boolFourierCoeff n p S|) / (2*t) := by
  classical
  intro f low charge
  have pt x : 2*(if f x ≠ g x then |p x| else 0) = p x*f x - p x*g x := by
    by_cases e : 0 ≤ p x
    · rcases hg x with h|h <;> norm_num [f,h,e,abs_of_nonneg e]; ring
    · rcases hg x with h|h <;> norm_num [f,h,e,abs_of_neg (lt_of_not_ge e)]; ring
  have eq : charge = ∑ S ∈ low, boolFourierCoeff n p S *
      (boolFourierCoeff n f S - boolFourierCoeff n g S) := by
    dsimp only [charge]; rw [mul_expect]; simp_rw [pt]; rw [expect_sub_distrib,
      expect_mul_eq_sum_boolFourierCoeff_mul,expect_mul_eq_sum_boolFourierCoeff_mul,
      ← sum_sub_distrib]
    dsimp only [low]; rw [sum_filter]; apply sum_congr rfl; intro S _; split
    · ring
    · rename_i h; simp [degree S (lt_of_not_ge h)]
  refine ⟨eq,?_⟩; intro η t _ ht tight
  have upper : charge ≤ η*∑ S ∈ low, |boolFourierCoeff n p S| := by
    rw [eq,mul_sum]; apply sum_le_sum; intro S mem
    apply (le_abs_self _).trans; rw [abs_mul,mul_comm η]
    exact mul_le_mul_of_nonneg_left (tight S mem) (abs_nonneg _)
  let near x : ℝ := if |p x| < t then 1 else 0
  have dom x : 2*t*(if f x ≠ g x then (1:ℝ) else 0) ≤
      2*t*near x + 2*(if f x ≠ g x then |p x| else 0) := by
    by_cases h : f x ≠ g x <;> by_cases m : |p x| < t <;>
      simp [near,h,m] <;> linarith [abs_nonneg (p x)]
  have av := expect_le_expect (s := univ) fun x _ => dom x
  simp only [expect_add_distrib, ← mul_expect] at av
  change 2*t*boolDist f g ≤ 2*t*(𝔼 x, near x)+charge at av
  change boolDist f g ≤ (𝔼 x, near x) + _
  rw [← sub_le_iff_le_add']
  apply (le_div_iff₀ (by positivity)).mpr; nlinarith only [av,upper]

end BooleanCube
