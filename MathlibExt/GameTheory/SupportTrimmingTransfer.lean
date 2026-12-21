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

/-! # Transferring support incentives through mixed-strategy pruning -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SupportTrimmingTransfer

open Finset

/-- **Discarded mass under a regret budget.** For a finite action set let $u_i$ be payoffs
at the original opposing play, $M$ an upper bound, and $p_i$ nonnegative weights. If their
total weighted gap from $M$ is at most $e$, the weight of actions whose gap exceeds $t>0$
is at most $e/t$. In a mixed strategy of mass one, conditioning on the other actions is
therefore possible whenever $e<t$. A gap equal to the threshold is retained.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Lemma 4.3.7, p. 84, characterizes exact mixed
best responses by support payoffs. The bound follows from Markov's inequality for the weights
$p_i$ applied to the nonnegative gaps $M-u_i$. -/
theorem removed {I : Type*} [Fintype I] (p u : I → ℝ) (M e t : ℝ) (ht : 0 < t)
    (nn : ∀ i, 0 ≤ p i) (top : ∀ i, u i ≤ M) (err : (∑ i, p i * (M - u i)) ≤ e) :
    let D := univ.filter fun i => t < M - u i
    (∑ i ∈ D, p i) ≤ e / t := by
  intro D; apply (le_div_iff₀ ht).2; rw [sum_mul]; apply le_trans _ err
  calc
    _ ≤ ∑ i ∈ D, p i * (M - u i) := by
      apply sum_le_sum; intro i hi; exact mul_le_mul_of_nonneg_left (mem_filter.mp hi).2.le (nn i)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ D)
      (fun i _ _ => mul_nonneg (nn i) (sub_nonneg.mpr (top i)))

/-- **Sharp incentive bound after conditioning the opponent.** Suppose the payoff gain $g_j$
of switching from a retained own action to one alternative lies in $[-R,R]$ at every pure
opposing action. Under the original opposing distribution its expected value is at most $t$.
Condition on a subset of opposing actions, discarding total mass $b<1$. The new expected
gain is at most $\min(R,(t+bR)/(1-b))$. The statement applies to each retained own action
and each unilateral alternative, so either player may prune at the same time. No independence
between payoff comparisons at different alternatives is needed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Lemma 4.3.7, p. 84, treats exact support incentives.
The conditioning bound for approximate incentives is proved here. -/
theorem conditioned {J : Type*} [Fintype J] (q g : J → ℝ) (S : Finset J) (R t b : ℝ)
    (nn : ∀ j, 0 ≤ q j) (mass : (∑ j, q j) = 1) (box : ∀ j, g j ∈ Set.Icc (-R) R)
    (orig : (∑ j, q j * g j) ≤ t) (keep : (∑ j ∈ S, q j) = 1 - b) (pos : b < 1) :
    (∑ j ∈ S, q j * g j) / (1 - b) ≤ min R ((t + b * R) / (1 - b)) := by
  classical
  have den := sub_pos.mpr pos
  have massOut : (∑ j ∈ Sᶜ, q j) = b := by linarith [sum_add_sum_compl S q]
  have lo := sum_le_sum (s := Sᶜ) (fun j _ => mul_le_mul_of_nonneg_left (box j).1 (nn j))
  have hi := sum_le_sum (s := S) (fun j _ => mul_le_mul_of_nonneg_left (box j).2 (nn j))
  rw [← sum_mul, massOut] at lo; rw [← sum_mul, keep] at hi
  apply le_min
  · apply (div_le_iff₀ den).2; linarith
  · apply (div_le_div_iff_of_pos_right den).2; linarith [sum_add_sum_compl S (fun j => q j * g j)]

/-- **Attainment even with two opponent actions.** For $R,t≥0$ and dropped probability
$0≤b<1$, two own actions and two opposing actions suffice to realize the preceding cap.
All payoffs can lie in $[0,R]$. Before conditioning, the switch earns at most $t$ more;
after discarding the second opposing action it earns exactly the stated bound. At $b=0$
there is no change apart from the payoff-range cap.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Lemma 4.3.7, p. 84, uses pure-action comparisons.
The two-column equality example is proved here. -/
theorem sharp (R t b : ℝ) (hR : 0 ≤ R) (ht : 0 ≤ t) (hb : b ∈ Set.Ico (0 : ℝ) 1) :
    let m := min R ((t + b * R) / (1 - b))
    ∃ x y : Bool → ℝ, (∀ j, x j ∈ Set.Icc 0 R ∧ y j ∈ Set.Icc 0 R) ∧
      (1 - b) * (y false - x false) + b * (y true - x true) ≤ t ∧ y false - x false=m := by
  intro m; have den := sub_pos.mpr hb.2
  have pos : 0 ≤ m := le_min hR (div_nonneg (add_nonneg ht (mul_nonneg hb.1 hR)) den.le)
  have cap : m ≤ R := min_le_left ..
  have h := (le_div_iff₀ den).1 (show m ≤ (t + b * R) / (1 - b) from min_le_right ..)
  refine ⟨fun j => if j then R else 0, fun j => if j then 0 else m, ?_, ?_, ?_⟩
  · intro j; cases j <;> simp [Set.mem_Icc, pos, cap, hR]
  · dsimp; linarith
  · simp

end MathlibExt.GameTheory.SupportTrimmingTransfer
