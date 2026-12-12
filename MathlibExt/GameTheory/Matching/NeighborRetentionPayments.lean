/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # Capped stay bonuses against neighboring bilateral exchanges -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.NeighborRetentionPayments
open Finset

/-- **Retention against bilateral exit.** Participants $0,\ldots,n$ own seats along a
line. Only immediate neighbors can leave together. Pair $i,i+1$ can divide a total gain
$g_i$ from exchanging seats instead of staying. Pay participant $i$ a stay bonus $x_i$
between zero and its individual cap $u_i$. Protection requires $x_i+x_{i+1}≥g_i$ on every
edge; equality prevents a strict increase in their combined payoff. Gains may be negative.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §10.4, p. 186, describes exchanges of endowed
offices. The capped two-person retention constraints are defined here. -/
def Protects (n : ℕ) (g u x : ℕ → ℝ) := (∀ i ≤ n, x i ∈ Set.Icc 0 (u i)) ∧
  ∀ i < n, g i ≤ x i + x (i + 1)

/-- **One schedule minimizes every prefix bill.** Feasibility without a common budget is
exactly the condition $g_i≤u_i+u_{i+1}$ on every neighboring pair, with nonnegative caps.
Let $l_i=\max(0,g_i-u_{i+1})$ before the final participant, and $l_n=0$. Pay $x_0=l_0$
and $x_{i+1}=\max(l_{i+1},g_i-x_i)$. Every prefix sum of these bonuses is no larger than
the corresponding prefix sum of any feasible schedule. A total budget suffices exactly
when the edge-cap tests pass and it covers the sum of these bonuses. No matching of trading
pairs or simultaneous exit of more than two participants is part of the constraint.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §10.4, p. 186, supplies the endowed trading
setting. The simultaneous prefix minima for capped retention are proved here. -/
theorem prefixBills (n : ℕ) (g u : ℕ → ℝ) (un : ∀ i ≤ n, 0 ≤ u i) :
    let l := fun i => if i < n then max 0 (g i - u (i + 1)) else 0
    let x : ℕ → ℝ := fun i => Nat.rec (l 0) (fun k y => max (l (k + 1)) (g k - y)) i
    let cost := fun (z : ℕ → ℝ) k => ∑ i ∈ range k, z i
    let caps := ∀ i < n, g i ≤ u i + u (i + 1)
    (caps → Protects n g u x) ∧ (∀ y, Protects n g u y → ∀ k ≤ n + 1, cost x k ≤ cost y k) ∧
      ∀ B, (∃ y, Protects n g u y ∧ cost y (n + 1) ≤ B) ↔ caps ∧ cost x (n + 1) ≤ B := by
  intro l x cost caps
  have eq k : x (k + 1)=max (l (k + 1)) (g k - x k) := rfl
  have base : x 0=l 0 := rfl
  have floor i : l i ≤ x i := by cases i with
                             | zero => exact le_rfl
                             | succ i => exact le_max_left ..
  have ln i : 0 ≤ l i := by dsimp [l]; split_ifs <;> simp
  have attainable (h : caps) : Protects n g u x := by
    have cu i (hi : i ≤ n) : l i ≤ u i := by
      dsimp [l]; split_ifs with sm
      · exact max_le (un i hi) (by linarith [h i sm])
      · exact un i hi
    refine ⟨?_, ?_⟩
    · intro i hi; refine ⟨(ln i).trans (floor i), ?_⟩; cases i with
      | zero => exact cu 0 (by omega)
      | succ i =>
        rw [eq]; have need : g i - u (i + 1) ≤ l i := by
          dsimp [l]; simp only [show i < n by omega, ite_true]; exact le_max_right ..
        exact max_le (cu _ hi) (by linarith [floor i])
    · intro i _; rw [eq]; linarith [le_max_right (l (i + 1)) (g i - x i)]
  have add z i : cost z (i + 1)=cost z i + z i := sum_range_succ ..
  have optimal y (protect : Protects n g u y) : ∀ k ≤ n + 1, cost x k ≤ cost y k := by
    have lb i (hi : i ≤ n) : l i ≤ y i := by
      dsimp [l]; split_ifs with before
      · exact max_le (protect.1 i hi).1 (by
        linarith [protect.2 i before, (protect.1 (i + 1) (by omega)).2])
      · exact (protect.1 i hi).1
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro kn; cases k with
      | zero => exact le_rfl
      | succ i =>
        rw [add, add]; cases i with
        | zero => simpa only [base, cost, range_zero, sum_empty, zero_add] using lb 0 (by omega)
        | succ i =>
          have prev := ih (i + 1) (by omega) (by omega); have two := ih i (by omega) (by omega)
          have edge := protect.2 i (by omega); have lf := lb (i + 1) (by omega)
          rw [eq]; rw [add] at prev ⊢; rw [add y] at prev ⊢
          rcases le_total (l (i + 1)) (g i - x i) with use|use
          · rw [max_eq_right use]; linarith
          · rw [max_eq_left use]; linarith
  refine ⟨attainable, optimal, ?_⟩; intro B; constructor
  · rintro ⟨y, ok, bud⟩; refine ⟨?_, (optimal y ok _ le_rfl).trans bud⟩
    intro i hi; exact (ok.2 i hi).trans (add_le_add (ok.1 i hi.le).2 (ok.1 _ (by omega)).2)
  · rintro ⟨h, bud⟩; exact ⟨x, attainable h, bud⟩

end MathlibExt.GameTheory.NeighborRetentionPayments
