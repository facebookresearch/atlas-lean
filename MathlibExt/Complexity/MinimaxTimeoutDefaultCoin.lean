/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-! # One fallback coin for both sides of a clocked decision -/

@[expose] public section
namespace TimeoutCoin

/-- **Take the larger conditional error after using a common positive-answer fallback bias.**
For the negative and positive input classes let $a,b$ be on-time error masses and $s,t$
the masses timing out. The cutoff returns true with probability $p$ on either class;
therefore the errors are $a+sp$ and $b+t(1-p)$. All terms refer to the full class mass,
not to conditional error given timely termination.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.2, expected versus worst-case time, p. 124,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The section motivates stopping a
machine at a time cutoff; it does not contain the fallback-coin error model, the clipped
equalizer or its optimality. -/
def risk (a b s t p : ℚ) := max (a+s*p) (b+t*(1-p))

/-- **Equalize the two errors where possible and otherwise choose the appropriate endpoint.**
If the rising error already dominates at zero, always default to false. If the falling
error still dominates at one, always default to true. Otherwise the unique crossing
provides the proposed bias. The coincident constant case is handled before division.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.2, expected versus worst-case time, p. 124,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The section motivates stopping a
machine at a time cutoff; it does not contain the fallback-coin error model, the clipped
equalizer or its optimality. Read the two fallback answers as the pure strategies of a
$2\times2$ zero-sum game against the two input classes. The equalizing principle is in
A. R. Karlin and Y. Peres, *Game Theory, Alive*, authors' draft of 13 December 2016, §2.4.2
"Equalizing payoffs", p. 39: when both optimal strategies are fully mixed, each makes the
opponent's two pure payoffs equal; their Exercise 2.b says that every $2\times2$ game has an
optimal pair that is either pure or fully mixed. The clipped closed formula is derived here. -/
def bias (a b s t : ℚ) := if b+t≤a then 0 else if a+s≤b then 1 else (b+t-a)/(s+t)

/-- **The clipped equalizer attains minimum worst-class error and tests every target risk.**
Allow nonnegative rational timeout masses. For a valid error experiment the on-time error
and timeout masses in each class sum to at most one, though the algebraic result does not
need those bounds. A target $e$ is attainable exactly when both errors at the proposed
bias are at most $e$. This optimizes over fallback coins, not over cutoffs or input classes.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.2, expected versus worst-case time, p. 124,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The section motivates stopping a
machine at a time cutoff; it does not contain the fallback-coin error model, the clipped
equalizer or its optimality. Read the two fallback answers as the pure strategies of a
$2\times2$ zero-sum game against the two input classes. A. R. Karlin and Y. Peres, *Game Theory,
Alive*, authors' draft of 13 December 2016, Proposition 2.5.3, pp. 43–44, characterize optimal
strategies by equal payoffs on the actions used together with inequalities on the unused ones.
The optimality of this clipped equalizer and the target test are derived here. -/
theorem optimal (a b s t : ℚ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    let q := bias a b s t
    q ∈ Set.Icc (0:ℚ) 1 ∧ (∀ p ∈ Set.Icc (0:ℚ) 1, risk a b s t q≤risk a b s t p) ∧
    ∀ e, (∃ p ∈ Set.Icc (0:ℚ) 1, risk a b s t p≤e) ↔ a+s*q≤e ∧ b+t*(1-q)≤e := by
  intro q
  have solved : q ∈ Set.Icc (0:ℚ) 1 ∧ ∀ p ∈ Set.Icc (0:ℚ) 1, risk a b s t q≤risk a b s t p := by
    by_cases low : b+t≤a
    · have eq : q=0 := by simp [q,bias,low]
      rw [eq]; refine ⟨⟨le_rfl,zero_le_one⟩,?_⟩; intro p hp
      simp only [risk,mul_zero,add_zero,sub_zero,mul_one,max_eq_left low]
      exact le_trans (by nlinarith [mul_nonneg hs hp.1]) (le_max_left (a+s*p) _)
    · by_cases high : a+s≤b
      · have eq : q=1 := by simp [q,bias,low,high]
        rw [eq]; refine ⟨⟨zero_le_one,le_rfl⟩,?_⟩; intro p hp
        simp only [risk,sub_self,mul_zero,add_zero,mul_one,max_eq_right high]
        exact le_trans (by nlinarith [mul_nonneg ht (sub_nonneg.mpr hp.2)])
          (le_max_right _ (b+t*(1-p)))
      · have pos : 0<s+t := by linarith
        have eq : q=(b+t-a)/(s+t) := by simp [q,bias,low,high]
        have bounds : q ∈ Set.Icc (0:ℚ) 1 := by
          rw [eq]; constructor
          · exact div_nonneg (by linarith) pos.le
          · apply (div_le_iff₀ pos).2; linarith
        have meet : a+s*q=b+t*(1-q) := by rw [eq]; field_simp; ring
        refine ⟨bounds,?_⟩; intro p hp; unfold risk
        by_cases le : q≤p
        · rw [←meet,max_self]; exact (by nlinarith [mul_nonneg hs (sub_nonneg.mpr le)] :
            a+s*q≤a+s*p).trans (le_max_left ..)
        · rw [meet,max_self]
          exact (by nlinarith [mul_nonneg ht (sub_nonneg.mpr (le_of_not_ge le))] :
            b+t*(1-q)≤b+t*(1-p)).trans (le_max_right ..)
  refine ⟨solved.1,solved.2,fun e => ⟨?_,?_⟩⟩
  · rintro ⟨p,hp,lim⟩; exact max_le_iff.mp ((solved.2 p hp).trans lim)
  · intro h; exact ⟨q,solved.1,max_le h.1 h.2⟩

end TimeoutCoin
