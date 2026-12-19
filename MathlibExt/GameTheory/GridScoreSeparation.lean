/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Optimal incentive separation on a uniform probability grid -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.GridScoreSeparation

open Finset

/-- **Expected binary score.** A report at index $i$ pays $f_i$ if the event happens and
$g_i$ otherwise. At event probability $p$, its expected payment is $pf_i+(1-p)g_i$. The
outcome payments, rather than just their expectations, are bounded in the extremal result.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §16.3.2, pp. 293–294, compares expected binary
scores. The indexed notation is defined here. -/
def score (f g : ℕ → ℝ) (p : ℝ) (i : ℕ) := p * f i + (1 - p) * g i

private theorem telescope (d : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (d (i + 1) - d i)) = d n - d 0 := by
  induction n with | zero => simp | succ n ih => rw [sum_range_succ, ih]; ring

/-- **Sharp incentive margin for adjacent grid reports.** Fix $n>0$, $h=1/n$ and reports
$0,h,\ldots,1$. Suppose both outcome payments are between zero and one. If every false
report one step away costs its neighboring truthful type at least $e$ in expected score,
then $e≤h²$. At equality both directions of every adjacent misreport have loss exactly
$h²$, and the difference between the event and nonevent payments rises by $2h$ per step.
The bound does not assume incentives against more distant reports.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §16.3.2, p. 294, obtains the quadratic rule from
Proposition 16.3.1. The extremal bound and equality criterion are proved here. -/
theorem margin (n : ℕ) (hn : 0 < n) (f g : ℕ → ℝ) (e : ℝ)
    (box : ∀ i ≤ n, f i ∈ Set.Icc (0 : ℝ) 1 ∧ g i ∈ Set.Icc (0 : ℝ) 1) :
    let h := 1 / (n : ℝ); let p := fun i : ℕ => (i : ℝ) * h; let d := fun i => f i - g i
    let left := fun i => score f g (p i) i - score f g (p i) (i + 1)
    let right := fun i => score f g (p (i + 1)) (i + 1) - score f g (p (i + 1)) i
    (∀ i < n, e ≤ left i ∧ e ≤ right i) → e ≤ h ^ 2 ∧
      (e=h ^ 2 → ∀ i < n, left i=e ∧ right i=e ∧ d (i + 1) - d i=2 * h) := by
  intro h p d left right incentive
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < h := one_div_pos.mpr np
  have unit : (n : ℝ) * h=1 := by dsimp [h]; field_simp
  have id (i : ℕ) : left i + right i=h * (d (i + 1) - d i) := by
    dsimp [left, right, p, d, score]; push_cast; ring
  have term (i : ℕ) (hi : i < n) : 2 * e ≤ h * (d (i + 1) - d i) := by
    linarith [(incentive i hi).1, (incentive i hi).2, id i]
  have sum := sum_le_sum (s := range n) (fun i hi => term i (mem_range.mp hi))
  rw [sum_const, card_range, nsmul_eq_mul,← mul_sum, telescope] at sum
  have span : d n - d 0 ≤ 2 := by
    dsimp [d]; linarith [(box n le_rfl).1.2, (box n le_rfl).2.1,
      (box 0 n.zero_le).1.1, (box 0 n.zero_le).2.2]
  have le : (n : ℝ) * e ≤ h := by linarith [mul_le_mul_of_nonneg_left span hp.le]
  refine ⟨?_, ?_⟩
  · have m := mul_le_mul_of_nonneg_right le hp.le
    calc e = ((n : ℝ) * h) * e := by rw [unit, one_mul]
         _ ≤ h ^ 2 := by linarith
  · intro tie i hi
    have inc (j : ℕ) (hj : j < n) : 0 ≤ (d (j + 1) - d j) - 2 * h := by
      have z := term j hj; rw [tie] at z
      by_contra! lt; nlinarith [mul_neg_of_pos_of_neg hp lt]
    have tot : (∑ j ∈ range n, ((d (j + 1) - d j) - 2 * h)) ≤ 0 := by
      rw [sum_sub_distrib, telescope, sum_const, card_range, nsmul_eq_mul]; linarith
    have z := single_le_sum (fun j hj => inc j (mem_range.mp hj)) (mem_range.mpr hi)
    have fixed : d (i + 1) - d i=2 * h := by linarith [inc i hi, z.trans tot]
    have v := id i; rw [fixed] at v
    obtain ⟨L, R⟩ := incentive i hi; exact ⟨by nlinarith, by nlinarith, fixed⟩

/-- **Attainment with bounded quadratic payments.** For reports $q$ and beliefs $p$ in the
unit interval the two payments $1-(1-q)^2$ and $1-q^2$ lie in $[0,1]$. A false report
reduces the expected score by $(p-q)^2$ exactly. Hence on the uniform grid every adjacent
false report costs $1/n^2$ and every distinct report costs at least that much.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §16.3.2, p. 294, gives the quadratic score in the
text following Remark 16.3.2. Attainment of the sharp grid margin is proved here. -/
theorem quadratic (p q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) : let f := fun x : ℝ => 1 - (1 - x) ^ 2
    let g := fun x : ℝ => 1 - x ^ 2
    f q ∈ Set.Icc (0 : ℝ) 1 ∧ g q ∈ Set.Icc (0 : ℝ) 1 ∧
      (p * f p + (1 - p) * g p) - (p * f q + (1 - p) * g q)=(p - q) ^ 2 := by
  intro f g; refine ⟨⟨?_, ?_⟩,⟨?_, ?_⟩, ?_⟩ <;> dsimp [f, g]
  · nlinarith [mul_nonneg hq.1 (sub_nonneg.mpr hq.2)]
  · linarith [sq_nonneg (1 - q)]
  · nlinarith [mul_nonneg hq.1 (sub_nonneg.mpr hq.2)]
  · linarith [sq_nonneg q]
  · ring

end MathlibExt.GameTheory.GridScoreSeparation
