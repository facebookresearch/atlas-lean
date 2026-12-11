/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Externalities of two mutually exclusive public projects -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ExclusiveProjectPivot

open Finset

/-- **Pivot charge for a supporter of the selected project.** Let $S$ be the selected group's
total value, $C$ the common project cost, and $R$ the other group's total value. Removing a
supporter of value $x$ leaves the other agents the best of no construction, the competing
project, and the original project without that supporter. Subtract their welfare under the
original choice. The latter choice is assumed efficient when using this as a payment.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 15.4.2, p. 273, states the outcome and zero
payments for two specific competing bridge projects. This variable-group pivot is defined here. -/
def charge (S C R x : ℝ) := max 0 (max (R - C) (S - x - C)) - (S - x - C)

/-- **Payment threshold and aggregation.** For a finite group with nonnegative values $v_i$,
let $S$ be their sum. When $S≥\max(C,R)$, contributor $i$ pays only the positive part of its
value minus the selection margin $S-\max(C,R)$. All payments vanish exactly when each value lies
at or below that margin. Subtracting receipts from $S$ leaves the sum of the values capped at
the margin. These statements include ties between projects and ties with no construction.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.4.3 and Example 15.4.2, pp. 272–273, discuss
public projects and a numerical zero-payment outcome. The identities for arbitrary finite
groups and the exact zero-receipt condition are proved here. -/
theorem aggregate {I : Type*} [Fintype I] (v : I → ℝ) (C R : ℝ) (hv : ∀ i, 0 ≤ v i)
    (win : max C R ≤ ∑ i, v i) : let S := ∑ i, v i; let g := S - max C R
    (∀ i, charge S C R (v i) = max 0 (v i - g)) ∧
    (∀ i, 0 ≤ charge S C R (v i) ∧ charge S C R (v i) ≤ v i) ∧
    S - ∑ i, charge S C R (v i) = ∑ i, min (v i) g ∧
    ((∑ i, charge S C R (v i)) = 0 ↔ ∀ i, v i ≤ g) := by
  intro S g
  have eq (i : I) : charge S C R (v i) = max 0 (v i - g) := by
    unfold charge; dsimp [g]; simp only [max_def]; split_ifs <;> linarith
  have pos (i : I) : 0 ≤ charge S C R (v i) := eq i ▸ le_max_left ..
  have gc : 0 ≤ g := sub_nonneg.mpr win
  refine ⟨eq, fun i => ⟨pos i, (eq i).trans_le (max_le (hv i) (by linarith))⟩, ?_, ?_⟩
  · dsimp only [S]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _
    rw [eq]; simp only [min_def, max_def]; split_ifs <;> linarith
  · constructor
    · intro h i; have a := single_le_sum (f := fun j => charge S C R (v j))
          (fun j _ => pos j) (mem_univ i)
      rw [h, eq] at a; linarith [le_max_right 0 (v i - g)]
    · intro h; apply sum_eq_zero; intro i _; rw [eq, max_eq_left (sub_nonpos.mpr (h i))]

/-- **Total receipts never exceed the competing hurdle.** With nonnegative cost and individual
values, and real competitor value, for a finite winning group, the sum of its pivot charges is at
most $\max(C,R)$. If some supporter pays positively, the deficit from that upper bound
is exactly the sum of the other supporters' capped values. A zero selection margin instead
charges the entire winning valuation, so the bound can be attained.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 15.4.2, p. 273, gives zero payments in its
specified market. This general upper bound and the exact shortfall formula are proved here. -/
theorem receipt_bound {I : Type*} [Fintype I] [DecidableEq I] (v : I → ℝ) (C R : ℝ)
    (hv : ∀ i, 0 ≤ v i) (hC : 0 ≤ C) (hW : max C R ≤ ∑ i, v i) :
    let S := ∑ i, v i; let H := max C R; let g := S - H; let paid := ∑ i, charge S C R (v i)
    paid ≤ H ∧ (∀ i, 0 < charge S C R (v i) →
      H - paid = ∑ j ∈ univ.erase i, min (v j) g) ∧ (S=H → paid=H) := by
  intro S H g paid
  obtain ⟨eq, nn, idn, zero⟩ := aggregate v C R hv hW
  change S - paid = ∑ i, min (v i) g at idn
  have pos := sub_nonneg.mpr hW
  have gap (i : I) (hi : 0 < charge S C R (v i)) :
      H - paid = ∑ j ∈ univ.erase i, min (v j) g := by
    have h : g ≤ v i := by
      change 0 < charge (∑ j, v j) C R (v i) at hi
      rw [eq] at hi; change 0 < max 0 (v i - g) at hi
      rcases lt_max_iff.mp hi with a | a <;> linarith
    have k := sum_erase_add (s := (univ : Finset I)) (fun j => min (v j) g) (mem_univ i)
    rw [min_eq_right h] at k; dsimp only [g] at *; linarith
  refine ⟨?_, gap, ?_⟩
  · by_cases h : ∃ i, 0 < charge S C R (v i)
    · obtain ⟨i, hi⟩ := h; exact sub_nonneg.mp ((gap i hi).symm ▸
        sum_nonneg fun j _ => le_min (hv j) pos)
    · push Not at h
      have z : paid = 0 := sum_eq_zero fun i _ => le_antisymm (h i) (nn i).1
      exact z.trans_le (hC.trans (le_max_left ..))
  · intro tie; have zg : g = 0 := sub_eq_zero.mpr tie
    rw [zg] at idn; have nz : (∑ i, min (v i) 0) = 0 := sum_eq_zero fun i _ => min_eq_right (hv i)
    rw [nz] at idn; linarith

/-- **The two-island instance and its losing-side charges.** In millions, the competing totals
are $100$ and $150$ and the bridge costs $90$. Each of the five supporters of the winning
project values it at $30$. Even without any one of them it is still preferred, hence all
five pay zero. Removing any one losing supporter of nonnegative value at most $100$ cannot
make its own project win, so it too has zero externality.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 15.4.2, p. 273, states the populations,
valuations, selected bridge and zero payments. The explicit welfare comparisons are checked here. -/
theorem bridge_example : (150 : ℝ) - 90 > max 0 (100 - 90) ∧
    (∑ _ : Fin 5, charge 150 90 100 30) = 0 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 100,
      max 0 (max (100 - x - 90) (150 - 90)) - (150 - 90) = 0 := by
  refine ⟨by norm_num, by norm_num [charge], ?_⟩; intro x hx
  rw [max_eq_right (by linarith [hx.1] : 100 - x - 90 ≤ (150 : ℝ) - 90)]; norm_num

end MathlibExt.GameTheory.ExclusiveProjectPivot
